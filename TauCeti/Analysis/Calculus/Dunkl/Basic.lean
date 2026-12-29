/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.LinearAlgebra.Pi.Swap

/-!
# Type-A Dunkl operators on functions

For smooth `f` the reflection term `(f(x) - f(sᵢⱼ x)) / (xᵢ - xⱼ)` has a removable singularity:
on the reflecting hyperplane its value is the difference of two partial derivatives.
`TauCeti.swapDividedDiff` includes this value, so that `TauCeti.dunklFun` can be
iterated without deleting the hyperplanes from the domain.

* `ContDiffOn.dunklFun` gives the real `Cᵐ⁺¹ → Cᵐ` mapping property, including `m = ∞`.
* `AnalyticOnNhd.dunklFun` gives the analytic mapping property, in particular on complex
  domains. Neither result requires the segment between a point and its reflection to stay
  inside the domain.
* `TauCeti.dunklFun_mul_of_invariant` gives the product rule with a symmetric factor.
* `TauCeti.sum_dunklFun` identifies `∑ᵢ Dᵢ` with the derivative along the diagonal.
* `TauCeti.hasSum_dunklFun` applies a Dunkl operator to a series term by term.

For the operator and its normalization see M. Rösler, *Dunkl operators: theory and
applications*, §2. We use `ContDiff.contDiff_hadamardFactor_uncurry_of_succ` locally
in the smooth case and `AnalyticAt.exists_eventuallyEq_smul` in the analytic case.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {ι 𝕜 : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜]
  {i j : ι} {f g : (ι → 𝕜) → 𝕜} {x : ι → 𝕜}

open Classical in
/-- The divided difference for the transposition `(i j)`, with the directional derivative
along `eᵢ - eⱼ` on the reflecting hyperplane. -/
def swapDividedDiff (i j : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) : 𝕜 :=
  if x i = x j then fderiv 𝕜 f x (Pi.single i 1 - Pi.single j 1)
  else (f x - f (x ∘ Equiv.swap i j)) / (x i - x j)

/-- On the reflecting hyperplane the quotient is the difference of partial derivatives. -/
@[simp]
theorem swapDividedDiff_of_eq (h : x i = x j) :
    swapDividedDiff i j f x = fderiv 𝕜 f x (Pi.single i 1 - Pi.single j 1) := by
  simp [swapDividedDiff, h]

/-- Away from the reflecting hyperplane this is the ordinary quotient. -/
theorem swapDividedDiff_of_ne (h : x i ≠ x j) :
    swapDividedDiff i j f x = (f x - f (x ∘ Equiv.swap i j)) / (x i - x j) := by
  simp [swapDividedDiff, h]

/-- The identity transposition contributes zero. -/
@[simp]
theorem swapDividedDiff_self (i : ι) (f : (ι → 𝕜) → 𝕜) : swapDividedDiff i i f = 0 := by
  ext x
  simp [swapDividedDiff]

/-- Interchanging the indices negates the divided difference, even at a collision. -/
theorem swapDividedDiff_anticomm (i j : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    swapDividedDiff j i f x = -swapDividedDiff i j f x := by
  by_cases h : x i = x j
  · rw [swapDividedDiff_of_eq h.symm, swapDividedDiff_of_eq h, ← neg_sub, map_neg]
  · rw [swapDividedDiff_of_ne (Ne.symm h), swapDividedDiff_of_ne h, Equiv.swap_comm j i,
      ← neg_sub (x i), div_neg]

/-- The divided difference is additive at points of differentiability. -/
theorem swapDividedDiff_add (i j : ι) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    swapDividedDiff i j (f + g) x = swapDividedDiff i j f x + swapDividedDiff i j g x := by
  by_cases h : x i = x j
  · simp [swapDividedDiff_of_eq h, fderiv_add hf hg]
  · simp only [swapDividedDiff_of_ne h, Pi.add_apply, ← add_div, add_sub_add_comm]

/-- Scalar multiplication commutes with the divided difference without regularity assumptions. -/
@[simp]
theorem swapDividedDiff_smul (i j : ι) (c : 𝕜) (f : (ι → 𝕜) → 𝕜) :
    swapDividedDiff i j (c • f) = c • swapDividedDiff i j f := by
  funext y
  by_cases h : y i = y j
  · simp [swapDividedDiff_of_eq h, fderiv_const_smul_field]
  · simp [swapDividedDiff_of_ne h, ← mul_div_assoc, mul_sub]

/-- Negation commutes with the divided difference without regularity assumptions. -/
@[simp]
theorem swapDividedDiff_neg (i j : ι) (f : (ι → 𝕜) → 𝕜) :
    swapDividedDiff i j (-f) = -swapDividedDiff i j f := by
  simpa only [neg_one_smul] using swapDividedDiff_smul i j (-1) f

/-- The divided difference preserves subtraction at points of differentiability. -/
theorem swapDividedDiff_sub (i j : ι) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    swapDividedDiff i j (f - g) x = swapDividedDiff i j f x - swapDividedDiff i j g x := by
  rw [sub_eq_add_neg, swapDividedDiff_add i j hf hg.neg, swapDividedDiff_neg, Pi.neg_apply,
    sub_eq_add_neg]

/-- Multiplication by the coordinate difference recovers the reflection numerator everywhere. -/
theorem sub_mul_swapDividedDiff (i j : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    (x i - x j) * swapDividedDiff i j f x = f x - f (x ∘ Equiv.swap i j) := by
  by_cases h : x i = x j
  · simp [comp_swap_eq_self_iff.mpr h, h]
  · rw [swapDividedDiff_of_ne h, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

/-- For distinct indices a continuous local factor of the reflection numerator uniquely
determines the extended quotient, including on the reflecting hyperplane. -/
theorem swapDividedDiff_eq_of_eventuallyEq (hij : i ≠ j) (hf : DifferentiableAt 𝕜 f x)
    (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, f y - f (y ∘ Equiv.swap i j) = (y i - y j) * g y) :
    swapDividedDiff i j f x = g x := by
  by_cases hx : x i = x j
  · have hs := comp_swap_eq_self_iff.mpr hx
    -- Compare the two coordinate slices through the collision.
    have hf' (l : ι) : HasFDerivAt f (fderiv 𝕜 f x) (Function.update x l (x l)) := by
      rw [Function.update_eq_self]
      exact hf.hasFDerivAt
    have hd (l : ι) := (hf' l).comp (x l) (hasDerivAt_update x l (x l)).hasFDerivAt
    have hj := hd j
    rw [← hx] at hj
    have hn := (hd i).fun_sub hj
    have ht := (hasDerivAt_update x i (x i)).hasFDerivAt.continuousAt.tendsto
    rw [Function.update_eq_self] at ht
    have hg' : ContinuousAt (fun t ↦ g (Function.update x i t)) (x i) := by
      simpa only [ContinuousAt, Function.update_eq_self, Function.comp_def] using hg.tendsto.comp ht
    have hp := ((hasFDerivAt_id (𝕜 := 𝕜) (x i)).sub_const (x i)).smul_of_eq_zero hg'
      (sub_self _)
    have hu := hn.unique (hp.congr_of_eventuallyEq (by
      filter_upwards [ht.eventually he] with t ht'
      simpa [Function.update_comp_equiv, hs, hij.symm, ← hx] using ht'))
    rw [swapDividedDiff_of_eq hx, map_sub]
    simpa using DFunLike.congr_fun hu 1
  · rw [swapDividedDiff_of_ne hx, he.self_of_nhds, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]

/-- The divided difference of a locally swap-invariant function vanishes, even at a collision. -/
theorem swapDividedDiff_eq_zero_of_invariant
    (hs : (fun y ↦ f (y ∘ Equiv.swap i j)) =ᶠ[𝓝 x] f) :
    swapDividedDiff i j f x = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  by_cases hf : DifferentiableAt 𝕜 f x
  · refine swapDividedDiff_eq_of_eventuallyEq (g := fun _ ↦ 0) hij hf continuousAt_const ?_
    filter_upwards [hs] with y hy
    simp [hy]
  by_cases h : x i = x j
  · simp [swapDividedDiff_of_eq h, fderiv_zero_of_not_differentiableAt hf]
  · simp [swapDividedDiff_of_ne h, hs.eq_of_nhds]

/-- A factor invariant under the transposition near `x` pulls out of the divided difference. -/
theorem swapDividedDiff_mul_of_invariant (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) (hs : (fun y ↦ f (y ∘ Equiv.swap i j)) =ᶠ[𝓝 x] f) :
    swapDividedDiff i j (f * g) x = f x * swapDividedDiff i j g x := by
  by_cases h : x i = x j
  · have hz := swapDividedDiff_eq_zero_of_invariant hs
    rw [swapDividedDiff_of_eq h] at hz
    simp only [swapDividedDiff_of_eq h, (hf.hasFDerivAt.mul_of_tvs hg.hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_eq_mul, hz, mul_zero, add_zero]
  · simp only [swapDividedDiff_of_ne h, Pi.mul_apply, hs.eq_of_nhds, ← mul_div_assoc, mul_sub]

variable [Fintype ι]

/-- Divided differences of analytic functions are analytic, including at a collision.
Only analyticity at the two points in the transposition orbit is needed. -/
theorem _root_.AnalyticAt.swapDividedDiff {K : Type*} [RCLike K] {F : (ι → K) → K}
    {z : ι → K} (hf : AnalyticAt K F z) (hs : AnalyticAt K F (z ∘ Equiv.swap i j)) :
    AnalyticAt K (swapDividedDiff i j F) z := by
  by_cases hij : i = j
  · subst j
    simp only [swapDividedDiff_self]
    exact analyticAt_const
  have ha (l : ι) : AnalyticAt K (fun y : ι → K ↦ y l) z :=
    (ContinuousLinearMap.proj l : (ι → K) →L[K] K).analyticAt z
  have hσ : AnalyticAt K (fun y : ι → K ↦ y ∘ Equiv.swap i j) z :=
    analyticAt_pi_iff.mpr fun l ↦ ha (Equiv.swap i j l)
  have hδ := (ha i).fun_sub (ha j)
  have hδ' : fderiv K (fun y : ι → K ↦ y i - y j) z ≠ 0 := by
    rw [((hasFDerivAt_apply (𝕜 := K) i z).fun_sub (hasFDerivAt_apply j z)).fderiv]
    intro h
    simpa [Pi.single_eq_of_ne (Ne.symm hij)] using DFunLike.congr_fun h (Pi.single i 1)
  obtain ⟨G, hG, he⟩ := (hf.fun_sub (hs.comp_of_eq hσ rfl)).exists_eventuallyEq_smul hδ hδ' <|
    .of_forall fun y hy ↦ by
      rw [Function.comp_apply, ← sub_mul_swapDividedDiff, hy, zero_mul]
  apply hG.congr
  filter_upwards [hf.eventually_analyticAt, hG.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with y hy hGy hey
  exact (swapDividedDiff_eq_of_eventuallyEq hij hy.differentiableAt hGy.continuousAt hey).symm

/-- A real divided difference loses at most one derivative on an open set preserved
by the transposition. The order `m` may be infinite. -/
theorem _root_.ContDiffOn.swapDividedDiff {m : ℕ∞} {U : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (m + 1) F U) (hU : IsOpen U)
    (hs : MapsTo (fun y ↦ y ∘ Equiv.swap i j) U U) :
    ContDiffOn ℝ m (swapDividedDiff i j F) U := by
  rcases eq_or_ne i j with rfl | hij
  · rw [swapDividedDiff_self]
    exact contDiffOn_const
  have hσ : ContDiff ℝ m (fun y : ι → ℝ ↦ y ∘ Equiv.swap i j) :=
    contDiff_pi.mpr fun l ↦ contDiff_apply _ _ (Equiv.swap i j l)
  intro z hz
  have hδ : ContDiff ℝ m (fun y : ι → ℝ ↦ y i - y j) := by fun_prop
  by_cases h : z i = z j
  · -- Localize before integrating: the segment joining two arbitrary orbit points may exit U.
    obtain ⟨G, hG, -, he⟩ := hf.exists_contDiff_eventuallyEq_of_finiteDimensional (hU.mem_nhds hz)
    have ht := hσ.continuous.tendsto z
    rw [comp_swap_eq_self_iff.mpr h] at ht
    have H := (ContDiff.contDiff_hadamardFactor_uncurry_of_succ m G hG).comp
      (hσ.prodMk contDiff_id)
    have H' := H.clm_apply (contDiff_const (c := Pi.single i 1 - Pi.single j 1))
    refine (H'.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hG₁ : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_add_self)
    filter_upwards [he.eventuallyEq_nhds, eventually_eventually_nhds.mpr (ht.eventually he)]
      with y hy hsy
    have hFy := (hG₁.differentiable one_ne_zero y).congr_of_eventuallyEq hy.symm
    refine swapDividedDiff_eq_of_eventuallyEq hij hFy H'.continuous.continuousAt ?_
    filter_upwards [hy, hsy] with w hw hsw
    rw [← hw, ← hsw, ContDiff.sub_eq_hadamardFactor_apply G hG₁, sub_comp_swap]
    simp
  · have hF : ContDiffOn ℝ m F U := hf.of_le le_self_add
    have hn := (hF.sub (hF.comp hσ.contDiffOn hs)).contDiffAt (hU.mem_nhds hz)
    refine ((hn.div hδ.contDiffAt (sub_ne_zero.mpr h)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hδ.continuous.continuousAt.eventually_ne (sub_ne_zero.mpr h)] with y hy
    exact swapDividedDiff_of_ne (sub_ne_zero.mp hy)

/-- The type-A Dunkl operator with multiplicity `k`. The `j = i` summand vanishes. -/
def dunklFun (k : 𝕜) (i : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) : 𝕜 :=
  fderiv 𝕜 f x (Pi.single i 1) + k * ∑ j, swapDividedDiff i j f x

/-- The partial derivative and the regularized reflection sum defining `dunklFun`. -/
theorem dunklFun_apply (k : 𝕜) (i : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    dunklFun k i f x = fderiv 𝕜 f x (Pi.single i 1) + k * ∑ j, swapDividedDiff i j f x :=
  (rfl)

/-- At multiplicity zero the Dunkl operator is the ordinary partial derivative. -/
@[simp]
theorem dunklFun_zero (i : ι) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    dunklFun 0 i f x = fderiv 𝕜 f x (Pi.single i 1) := by
  simp [dunklFun_apply]

/-- On a function locally invariant under every transposition through `i`, the Dunkl operator
is the ordinary partial derivative in coordinate `i`. -/
theorem dunklFun_of_invariant (k : 𝕜) (i : ι)
    (hs : ∀ j, (fun y ↦ f (y ∘ Equiv.swap i j)) =ᶠ[𝓝 x] f) :
    dunklFun k i f x = fderiv 𝕜 f x (Pi.single i 1) := by
  simp [dunklFun_apply, fun j ↦ swapDividedDiff_eq_zero_of_invariant (hs j)]

/-- The Dunkl operator is additive at points of differentiability. -/
theorem dunklFun_add (k : 𝕜) (i : ι) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    dunklFun k i (f + g) x = dunklFun k i f x + dunklFun k i g x := by
  simp [dunklFun_apply, fderiv_add hf hg, swapDividedDiff_add _ _ hf hg,
    Finset.sum_add_distrib, mul_add, add_add_add_comm]

/-- Scalar multiplication commutes with the Dunkl operator, even for the totalized derivative. -/
@[simp]
theorem dunklFun_smul (k : 𝕜) (i : ι) (c : 𝕜) (f : (ι → 𝕜) → 𝕜) :
    dunklFun k i (c • f) = c • dunklFun k i f := by
  funext y
  simp [dunklFun_apply, fderiv_const_smul_field, ← Finset.mul_sum, mul_add, mul_left_comm]

/-- Negation commutes with the Dunkl operator without regularity assumptions. -/
@[simp]
theorem dunklFun_neg (k : 𝕜) (i : ι) (f : (ι → 𝕜) → 𝕜) :
    dunklFun k i (-f) = -dunklFun k i f := by
  simpa only [neg_one_smul] using dunklFun_smul k i (-1) f

/-- The Dunkl operator preserves subtraction at points of differentiability. -/
theorem dunklFun_sub (k : 𝕜) (i : ι) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x) :
    dunklFun k i (f - g) x = dunklFun k i f x - dunklFun k i g x := by
  rw [sub_eq_add_neg, dunklFun_add k i hf hg.neg, dunklFun_neg, Pi.neg_apply, sub_eq_add_neg]

/-- The real Dunkl operator takes `Cᵐ⁺¹` functions to `Cᵐ` functions on an invariant open set. -/
theorem _root_.ContDiffOn.dunklFun {m : ℕ∞} {U : Set (ι → ℝ)} {F : (ι → ℝ) → ℝ}
    (hf : ContDiffOn ℝ (m + 1) F U) (hU : IsOpen U) (k : ℝ) (i : ι)
    (hs : ∀ j, MapsTo (fun y ↦ y ∘ Equiv.swap i j) U U) :
    ContDiffOn ℝ m (dunklFun k i F) U := by
  have hd := hf.fderiv_of_isOpen hU (m := m) le_rfl
  rw [funext (dunklFun_apply k i F)]
  exact (hd.clm_apply contDiffOn_const).add (contDiffOn_const.mul
    (ContDiffOn.sum fun j _ ↦ hf.swapDividedDiff hU (hs j)))

/-- The Dunkl operator in coordinate `i` preserves analyticity on any set `U` mapped
into itself by every transposition `(i j)`. The set `U` need not be open. -/
theorem _root_.AnalyticOnNhd.dunklFun {K : Type*} [RCLike K] {U : Set (ι → K)}
    {F : (ι → K) → K} (hf : AnalyticOnNhd K F U) (k : K) (i : ι)
    (hs : ∀ j, MapsTo (fun y ↦ y ∘ Equiv.swap i j) U U) :
    AnalyticOnNhd K (dunklFun k i F) U := by
  intro z hz
  have hd := ((ContinuousLinearMap.apply K K (Pi.single i (1 : K))).analyticAt _).comp
    (hf z hz).fderiv
  have hr := Finset.univ.analyticAt_fun_sum (f := fun j ↦ swapDividedDiff i j F)
    fun j _ ↦ (hf z hz).swapDividedDiff (hf _ (hs j hz))
  rw [funext (dunklFun_apply k i F)]
  exact hd.fun_add (analyticAt_const.fun_mul hr)

/-- The product rule when the first factor is invariant under the transpositions through
`i` near `x`. The ordinary partial derivative acts on that factor. -/
theorem dunklFun_mul_of_invariant (k : 𝕜) (i : ι) (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g x)
    (hs : ∀ j, (fun y ↦ f (y ∘ Equiv.swap i j)) =ᶠ[𝓝 x] f) :
    dunklFun k i (f * g) x = f x * dunklFun k i g x + g x * fderiv 𝕜 f x (Pi.single i 1) := by
  simp [dunklFun_apply, (hf.hasFDerivAt.mul_of_tvs hg.hasFDerivAt).fderiv,
    fun j ↦ swapDividedDiff_mul_of_invariant hf hg (hs j), ← Finset.mul_sum, mul_add,
    mul_left_comm, add_right_comm]

/-- The reflection terms cancel in the sum of all Dunkl operators, which is therefore the
derivative along the diagonal direction. -/
theorem sum_dunklFun (k : 𝕜) (f : (ι → 𝕜) → 𝕜) (x : ι → 𝕜) :
    ∑ i, dunklFun k i f x = fderiv 𝕜 f x 1 := by
  have h : ∑ i, ∑ j, swapDividedDiff i j f x = 0 :=
    Finset.sum_sum_eq_zero_of_diag Finset.univ (fun i _ ↦ by simp) fun i _ j _ _ ↦ by
      rw [swapDividedDiff_anticomm j i, neg_add_cancel]
  simp_rw [dunklFun_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]
  rw [← map_sum]
  simpa only [Pi.one_apply] using
    congrArg (fderiv 𝕜 f x) (Finset.univ_sum_single (1 : ι → 𝕜))

omit [Fintype ι] in
/-- A divided difference may be applied to a series term by term at `x`, if the series converges to
`f` at `x` and at its image under the transposition `(i j)`, and the derivatives of its terms at `x`
sum to the derivative of `f` at `x`. -/
theorem hasSum_swapDividedDiff [Finite ι] {α : Type*} {F : α → (ι → 𝕜) → 𝕜} (i j : ι)
    (hx : HasSum (fun a ↦ F a x) (f x))
    (hs : HasSum (fun a ↦ F a (x ∘ Equiv.swap i j)) (f (x ∘ Equiv.swap i j)))
    (hd : HasSum (fun a ↦ fderiv 𝕜 (F a) x) (fderiv 𝕜 f x)) :
    HasSum (fun a ↦ swapDividedDiff i j (F a) x) (swapDividedDiff i j f x) := by
  have := Fintype.ofFinite ι
  by_cases h : x i = x j
  · simpa only [swapDividedDiff_of_eq h, ContinuousLinearMap.apply_apply] using
      hd.mapL (ContinuousLinearMap.apply 𝕜 𝕜 (Pi.single i 1 - Pi.single j 1))
  · simpa only [swapDividedDiff_of_ne h] using (hx.sub hs).div_const (x i - x j)

/-- The Dunkl operator in coordinate `i` may be applied to a series term by term at `x`, if the
series converges to `f` at the images of `x` under the transpositions `(i j)`, among them `x`
itself for `j = i`, and the derivatives of its terms at `x` sum to the derivative of `f` at `x`. -/
theorem hasSum_dunklFun {α : Type*} {F : α → (ι → 𝕜) → 𝕜} (k : 𝕜) (i : ι)
    (h : ∀ j, HasSum (fun a ↦ F a (x ∘ Equiv.swap i j)) (f (x ∘ Equiv.swap i j)))
    (hd : HasSum (fun a ↦ fderiv 𝕜 (F a) x) (fderiv 𝕜 f x)) :
    HasSum (fun a ↦ dunklFun k i (F a) x) (dunklFun k i f x) := by
  have hx : HasSum (fun a ↦ F a x) (f x) := by simpa using h i
  simpa only [dunklFun_apply, ContinuousLinearMap.apply_apply] using
    (hd.mapL (ContinuousLinearMap.apply 𝕜 𝕜 (Pi.single i 1))).add
      ((hasSum_sum fun j _ ↦ hasSum_swapDividedDiff i j hx (h j) hd).mul_left k)

end TauCeti
