/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Operator
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Algebra.Indicator
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.C2HolderBoundary.Extension
import TauCeti.Analysis.Holder.Coefficient
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.VanishingMeanOscillation.Regularity
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Topology.MetricSpace.Holder

/-!
# Regularity up to the boundary of classical solutions of the Dirichlet problem

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Let

`L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u`

have coefficients in the bounded `α`-Hölder functions on `Ω`, with `a` uniformly elliptic. No sign
is imposed on `c`. A function `u` that is merely `C²` in `Ω`, with no bound on it or on its
derivatives, and solves `L u = f` in `Ω` with `u = φ` on `∂Ω` for `f ∈ C^{0,α}(Ω)` and
`φ ∈ C^{2,α}(Ω)`, agrees on `Ω` with an element of `C^{2,α}(Ω)`
(`exists_apply_eq_of_sum_mul_fderiv_fderiv_add_sum_mul_fderiv_add_mul_eq`, in the
`TauCeti.CkHolderSpaceOn` namespace). This is Gilbarg–Trudinger's Theorem 6.19 for `k = 0`. It is
how a solution obtained by other means, for instance a weak solution shown to be `C²` in the
interior, acquires `C^{2,α}` regularity up to the boundary.

Without `c ≤ 0` the Dirichlet problem need not be uniquely solvable: if `μ` is a Dirichlet
eigenvalue of `-Δ`, its eigenfunctions solve `Δu + μ u = 0` with zero boundary values. So `u` cannot
be found by solving the problem for `L` and using uniqueness. The theorem applies to such
eigenfunctions.

## The argument

Subtracting `φ`, we may take `u = v` with `v → 0` at `∂Ω`. Let `L₀` be `L` without its zeroth-order
term, so that `L₀ v = f - c v`. For `L₀` the Dirichlet problem is uniquely solvable in `C^{2,α}(Ω)`
(`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL`), and the maximum
principle holds for functions that are only `C²` in `Ω`
(`TauCeti.CkHolderSpaceOn.abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_sum_mul_fderiv_add_mul_le`).

* **If `v` is `α`-Hölder**, then so is `f - c v`. The solution `w ∈ C^{2,α}(Ω)` of `L₀ w = f - c v`
  vanishing on `∂Ω` is `v`, by the maximum principle.
* **`v` is `α`-Hölder.** A priori `f - c v` is only bounded and continuous. Replace `v` on the right
  side by an `α`-Hölder function `g` uniformly close to `v`. The solution `w ∈ C^{2,α}(Ω)` of
  `L₀ w = f - c g` is uniformly close to `v`, by the maximum principle. It is `α`-Hölder with a
  constant that depends only on `sup |L₀ w|` and `sup |w|`, hence not on how close `g` is to `v`.
  So the uniform limit `v` is `α`-Hölder.
* **The Hölder bound by the suprema** is the global `W^{2,q}` estimate for `L₀`, with the Sobolev
  embedding `W^{2,q}(Ω) ⊆ C^{1,β}(Ω)`, `β = 1 - (n + 1) / q`
  (`TauCeti.PDE.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_memVMO`), at the exponent `q` for
  which `β = α`. The Schauder estimates do not give it, since they bound `w` by the Hölder norm of
  `L₀ w`.

Gilbarg–Trudinger prove the regularity locally at the boundary instead (Lemma 6.18).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.18 and Theorem 6.19 (regularity of classical solutions up to the boundary), Lemma 9.17
  (the global `W^{2,p}` estimate).
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Set Filter Topology TopologicalSpace InnerProductSpace
open _root_.MeasureTheory TauCeti.MeasureTheory
open scoped NNReal ENNReal

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- A continuous function on a compact set `K` with values in a finite-dimensional space agrees on
`K` with a continuous function of compact support on the whole space, by Tietze's extension theorem
and a cutoff. -/
private theorem exists_continuous_hasCompactSupport_eqOn {X F : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [NormalSpace X] [T2Space X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set X} (hK : IsCompact K) {g : X → F} (hg : ContinuousOn g K) :
    ∃ G : X → F, Continuous G ∧ HasCompactSupport G ∧ EqOn G g K := by
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq hK.isClosed ⟨_, hg.domRestrict⟩
  obtain ⟨χ, hχ, -, hχc, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty _)
  refine ⟨fun x ↦ χ x • g₀ x, χ.continuous.smul g₀.continuous, hχc.smul_right, fun x hx ↦ ?_⟩
  have h : g₀ x = g x := DFunLike.congr_fun hg₀ ⟨x, hx⟩
  simp only [hχ hx, Pi.one_apply, one_smul, h]

/-- The coefficient matrix of an operator with coefficients in `C^{0,α}(Ω)` is, on a bounded `Ω`,
the restriction of a bounded field of endomorphisms of vanishing mean oscillation on the whole
space: the entries extend continuously to the compact set `closure Ω`, hence to continuous functions
of compact support. -/
private theorem exists_memVMO_apply_eq_toEuclideanCLM (hα : 0 < α)
    (hb : Bornology.IsBounded (Ω : Set E)) (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ) :
    ∃ (A : E → E →L[ℝ] E) (Λ : ℝ≥0), MemVMO A volume ∧ (∀ x, ‖A x‖ ≤ Λ) ∧
      ∀ x : Ω, A x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ a i j x) := by
  choose g hg hgH using fun i j ↦ HolderSpace.exists_holderOnWith_closure hα (a i j)
  have hcont : ContinuousOn
      (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ g i j x))
      (closure (Ω : Set E)) :=
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℝ)).toAlgEquiv.toLinearMap).comp_continuousOn
      (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hgH i j).continuousOn hα)
  obtain ⟨A, hA, hAc, hAeq⟩ :=
    exists_continuous_hasCompactSupport_eqOn hb.isCompact_closure hcont
  obtain ⟨Λ, hΛ⟩ := hAc.exists_bound_of_continuous hA
  refine ⟨A, Λ.toNNReal, hA.memVMO_of_hasCompactSupport hAc,
    fun x ↦ (hΛ x).trans (Real.le_coe_toNNReal Λ), fun x ↦ ?_⟩
  simp only [hAeq (subset_closure x.property), hg]

-- The operators of `TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Operator` take the normed
-- structure of the Euclidean space from its inner product. Prefer that instance from here on, as
-- that file does, so that no statement mixes it with `PiLp.normedSpace`.
attribute [local instance high] InnerProductSpace.toNormedSpace

/-- A function `w` that is `C²` on the whole space and agrees on `Ω` with an element `u` of
`C^{2,α}(Ω)` represents a strong solution of the equation `L u = f`, read in trace form. -/
private theorem ae_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {A : E → E →L[ℝ] E} {B : Fin (n + 1) → E → ℝ} {c₀ f : E → ℝ}
    (hA : ∀ x : Ω, A x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ a i j x))
    (hB : ∀ i (x : Ω), B i x = b i x) (hc₀ : ∀ x : Ω, c₀ x = c x) {u : CkHolderSpaceOn 2 α Ω ℝ}
    (hf : ∀ x : Ω, f x = nonDivergenceOperatorL hΩ hb hα a b c u x) {w : E → ℝ}
    (hw : ContDiff ℝ 2 w) (hwu : ∀ x : Ω, w x = u x) {U : Wkp volume Ω q 2}
    (hU : Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set E)] w) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 U x) +
      ⟪∑ i, B i x • EuclideanSpace.single i (1 : ℝ),
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U) x⟫_ℝ + c₀ x * Wkp.value 2 U x = f x := by
  filter_upwards [hU, Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn U hw.contDiffOn hU,
    Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 U)
      (hw.of_le (by norm_num)).contDiffOn (by simpa only [Wkp.value_succ] using hU),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hH hG hxΩ
  lift x to Ω using hxΩ
  have hsymm : IsSymmSndFDerivAt ℝ w x := hw.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [hf, nonDivergenceOperatorL_apply hΩ hb hα u hwu, hx, hc₀, hG, hA,
    ← Matrix.contraction_apply_eq_traceCLM, Matrix.contraction_apply]
  simp only [iteratedGradientChain_zero, sum_inner, real_inner_smul_left, hB, Matrix.of_apply]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.inner_single_right, hH, hsymm]
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradient_left]

/-- For `0 < α < 1` the exponent `q = N / (1 - α)` is larger than `N`, and its Morrey exponent
`1 - N / q` is `α`. -/
private theorem exists_lt_and_one_sub_div_eq (hα₀ : 0 < α) (hα₁ : α < 1) {N : ℝ≥0} (hN : 0 < N) :
    ∃ q : ℝ≥0, N < q ∧ 1 - N / q = α := by
  have hα : 0 < 1 - α := tsub_pos_of_lt hα₁
  refine ⟨N / (1 - α), (lt_div_iff₀ hα).2
    (mul_lt_of_lt_one_right hN (tsub_lt_self one_pos hα₀)), ?_⟩
  rw [div_div_cancel₀ hN.ne', tsub_tsub_cancel_of_le hα₁.le]

/-- **Hölder bound by the `L^q` norm of the data.** On a bounded domain with `C^{2,α}` boundary,
let `q > n + 1` have Morrey exponent `1 - (n + 1) / q = α`. An element `u` of `C^{2,α}(Ω)` vanishing
on `∂Ω` represents an element `U` of `W^{2,q}(Ω)`, and `u` is `α`-Hölder on `Ω` with a constant
controlled by the `L^q` norms of `L u` and `U`: this is the `W^{2,q}` estimate for the Dirichlet
problem. -/
private theorem exists_holderWith_of_memLp_nonDivergenceOperatorL {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hnq : ((n + 1 : ℕ) : ℝ≥0) < q) (hqα : 1 - ((n + 1 : ℕ) : ℝ≥0) / q = α) :
    ∃ C : ℝ≥0, ∀ u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ, ∀ f : E → ℝ,
      (∀ x : Ω, f x = nonDivergenceOperatorL hΩ hb hα₁.le a b c u x) →
      ∀ hf : MemLp f q (volume.restrict (Ω : Set E)), ∃ U : Wkp volume Ω q 2,
        Wkp.value 2 U =ᵐ[volume.restrict (Ω : Set E)] u.extend ∧
          HolderWith (C * (‖hf.toLp‖₊ + ‖Wkp.value 2 U‖₊)) α u := by
  have hq1 : (1 : ℝ≥0) < q := lt_of_le_of_lt (by simp) hnq
  have hΩm := Ω.isOpen.measurableSet
  -- The coefficients on the whole space.
  obtain ⟨A, Λ, hA, hAΛ, hAeq⟩ := exists_memVMO_apply_eq_toEuclideanCLM hα₀ hb a
  have hext (f : HolderSpace α Ω ℝ) : ∃ g : E → ℝ, (∀ x : Ω, g x = f x) ∧ ContinuousOn g Ω :=
    (HolderSpace.exists_holderOnWith_closure hα₀ f).imp fun _ h ↦
      ⟨h.1, (h.2.mono subset_closure).continuousOn hα₀⟩
  choose B hBeq hB using fun i ↦ hext (b i)
  obtain ⟨c₀, hceq, hc₀⟩ := hext c
  have hell (x : E) (hx : x ∈ Ω) (ξ : E) : lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ := by
    rw [hAeq ⟨x, hx⟩, real_inner_comm, Matrix.inner_toEuclideanCLM, ← Matrix.toQuadraticForm'_apply]
    exact ha ⟨x, hx⟩ ξ
  obtain ⟨C, hC⟩ := PDE.exists_contDiffOn_holderOnWith_iteratedFDeriv_of_memVMO (p := (q : ℝ≥0∞))
    (by exact_mod_cast hq1) hnq hb hbdry.hasC11GraphBoundary hA (ae_of_all _ hAΛ) hlam
    (ae_restrict_of_forall_mem hΩm hell) (∑ i, ‖b i‖) ‖c‖
  refine ⟨C, fun u hu f hfeq hf ↦ ?_⟩
  -- `u` as a strong solution in `W^{2,q}(Ω) ∩ W^{1,q}_0(Ω)`.
  obtain ⟨w, hw, hwu, hw0, -⟩ :=
    exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule hbdry hb hα₀ hu
  obtain ⟨U, hU⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := volume) (p := (q : ℝ≥0∞))
    hb.isCompact_closure 2 hw.contDiffOn
  have hU0 : Wkp.firstOrder 1 U ∈ w1p0Submodule volume Ω q :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.coe_ne_top hb hw.continuous.continuousOn
      hw0 (by simpa only [Wkp.value_firstOrder] using hU)
  obtain ⟨g, hg, hUg, hgi⟩ := hC (b := fun x ↦ ∑ i, B i x • EuclideanSpace.single i (1 : ℝ))
    (c₀ := c₀) ((continuousOn_finsetSum _ fun i _ ↦
      (hB i).smul continuousOn_const).aestronglyMeasurable hΩm)
    (ae_restrict_of_forall_mem hΩm fun x hx ↦ by
      simpa only [hBeq _ ⟨x, hx⟩] using HolderSpace.norm_sum_apply_smul_single_le_sum_norm b _)
    (hc₀.aestronglyMeasurable hΩm) (ae_restrict_of_forall_mem hΩm fun x hx ↦ by
      simpa only [hceq ⟨x, hx⟩] using HolderSpace.abs_apply_le_norm c _) U hf.toLp hU0 (by
      filter_upwards [ae_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq hΩ hb hα₁.le hAeq
        hBeq hceq hfeq hw hwu hU, hf.coeFn_toLp] with x hx hx'
      rw [hx, hx'])
  -- The continuous representative of `U` is `u`.
  have hgw : EqOn g w Ω := Measure.eqOn_open_of_ae_eq (hUg.symm.trans hU) Ω.isOpen
    hg.continuousOn hw.continuous.continuousOn
  refine ⟨U, hU.trans (ae_restrict_of_forall_mem hΩm fun x hx ↦ ?_), fun x y ↦ ?_⟩
  · rw [hwu ⟨x, hx⟩, u.extend_apply_of_mem hx]
  · have h := (hgi 0 zero_le_one).2 x x.property y y.property
    rwa [hqα, edist_dist, dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ← edist_dist,
      hgw x.property, hgw y.property, hwu, hwu] at h

/-- **Hölder bound by the supremum of the data.** On a bounded domain with `C^{2,α}` boundary, an
element `u` of `C^{2,α}(Ω)` vanishing on `∂Ω` is `α`-Hölder on `Ω` with a constant controlled by
`sup |L u|` and `sup |u|` alone. This is the `W^{2,q}` estimate for the Dirichlet problem at the
exponent `q = (n + 1) / (1 - α)`, whose Morrey exponent `1 - (n + 1) / q` is `α`. -/
private theorem exists_holderWith_of_abs_nonDivergenceOperatorL_le {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ) :
    ∃ C : ℝ≥0, ∀ u ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ, ∀ F M : ℝ≥0,
      (∀ x, |nonDivergenceOperatorL hΩ hb hα₁.le a b c u x| ≤ F) → (∀ x, |u x| ≤ M) →
        HolderWith (C * (F + M)) α u := by
  obtain ⟨q, hnq, hqα⟩ :=
    exists_lt_and_one_sub_div_eq hα₀ hα₁ (N := ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast (lt_of_le_of_lt (by simp) hnq).le⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hΩm := Ω.isOpen.measurableSet
  obtain ⟨C, hC⟩ := exists_holderWith_of_memLp_nonDivergenceOperatorL hΩ hb hα₀ hα₁ hbdry (b := b)
    (c := c) hlam ha hnq hqα
  -- On a set of finite measure the `L^q` norms are controlled by the suprema.
  set V := measureUnivNNReal (volume.restrict (Ω : Set E)) ^ (q : ℝ≥0∞).toReal⁻¹
  refine ⟨C * V, fun u hu F M hF hM ↦ ?_⟩
  obtain ⟨f, hfeq, hfH⟩ :=
    HolderSpace.exists_holderOnWith_closure hα₀ (nonDivergenceOperatorL hΩ hb hα₁.le a b c u)
  have hfF : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖f x‖ ≤ F :=
    ae_restrict_of_forall_mem hΩm fun x hx ↦ by
      simpa only [hfeq ⟨x, hx⟩, Real.norm_eq_abs] using hF ⟨x, hx⟩
  have hf : MemLp f q (volume.restrict (Ω : Set E)) := MemLp.of_bound
    (((hfH.mono subset_closure).continuousOn hα₀).aestronglyMeasurable hΩm) F hfF
  obtain ⟨U, hU, hUH⟩ := hC u hu f hfeq hf
  have hn1 : ‖hf.toLp‖₊ ≤ V * F :=
    Lp.nnNorm_le_of_ae_bound (by filter_upwards [hf.coeFn_toLp, hfF] with x h h'; rwa [h])
  have hn2 : ‖Wkp.value 2 U‖₊ ≤ V * M := Lp.nnNorm_le_of_ae_bound (by
    filter_upwards [hU, ae_restrict_mem hΩm] with x hx hxΩ
    rw [hx, u.extend_apply_of_mem hxΩ, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hM ⟨x, hxΩ⟩)
  exact hUH.mono ((mul_le_mul_right (add_le_add hn1 hn2) C).trans_eq (by ring))

/-- **Comparison of a classical solution with an element of `C^{2,α}(Ω)`.** For an operator without
zeroth-order term, a function `v` that is `C²` in `Ω` and tends to `0` at `∂Ω` differs from an
element `w` of `C^{2,α}(Ω)` vanishing on `∂Ω` by at most a multiple of `sup |L v - L w|`, by the
maximum principle. -/
private theorem exists_forall_abs_sub_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : Bornology.IsBounded (Ω : Set E)) (hα : α ≤ 1)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ) :
    ∃ D : ℝ, ∀ {v : E → ℝ}, ContDiffOn ℝ 2 v Ω →
      (∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0)) →
      ∀ w ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ, ∀ F : ℝ,
        (∀ x : Ω, |∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + ∑ i, b i x * fderiv ℝ v x (EuclideanSpace.single i 1) -
            nonDivergenceOperatorL hΩ hb hα a b 0 w x| ≤ F) →
        ∀ x : Ω, |v x - w x| ≤ D * F := by
  refine ⟨(Real.exp (((∑ i, ‖b i‖) / lam + 1) * Metric.diam (closure (Ω : Set E))) - 1) / lam,
    fun {v} hv hv0 w hw F hF x ↦ ?_⟩
  have h := abs_le_mul_of_abs_sum_mul_fderiv_fderiv_add_sum_mul_fderiv_add_mul_le (b := b) (c := 0)
    (v := v - w.extend) (F := F) hb hΩ.interior_closure hlam ha (fun _ ↦ le_rfl)
    (hv.sub w.contDiffOn_extend) (fun z hz ↦ ?_) (fun y ↦ ?_) x
  · rwa [Pi.sub_apply, extend_apply] at h
  · have h := (hv0 z hz).sub (mem_vanishingOnFrontierSubmodule_iff.1 hw z hz)
    rwa [sub_zero] at h
  · have hy := Ω.isOpen.mem_nhds y.property
    refine (congrArg abs ?_).trans_le (hF y)
    rw [nonDivergenceOperatorL_apply hΩ hb hα w w.extend_apply y,
      fderiv_fderiv_sub (hv.contDiffAt hy) (w.contDiffOn_extend.contDiffAt hy),
      fderiv_sub ((hv.contDiffAt hy).differentiableAt (by norm_num))
        (w.differentiableAt_extend y.property)]
    simp only [_root_.sub_apply, mul_sub, Finset.sum_sub_distrib, HolderSpace.zero_apply, zero_mul,
      add_zero]
    ring

/-- A function continuous on the open set `Ω` that tends to `0` at `∂Ω` becomes continuous on the
whole space when it is replaced by `0` outside `Ω`. -/
private theorem continuous_indicator_of_tendsto {v : E → ℝ} (hv : ContinuousOn v Ω)
    (hv0 : ∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0)) :
    Continuous ((Ω : Set E).indicator v) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases hx : x ∈ frontier (Ω : Set E)
  · have hxΩ : x ∉ (Ω : Set E) := (Ω.isOpen.frontier_eq ▸ hx).2
    rw [ContinuousAt, indicator_of_notMem hxΩ, ← nhdsWithin_univ, ← union_compl_self (Ω : Set E),
      nhdsWithin_union]
    exact ((hv0 x hx).congr' <| eventually_nhdsWithin_of_forall
      fun y hy ↦ (indicator_of_mem hy v).symm).sup <| tendsto_const_nhds.congr' <|
        eventually_nhdsWithin_of_forall fun y hy ↦ (indicator_of_notMem hy v).symm
  · exact (hv.mono interior_subset).continuousAt_indicator hx

/-- **Uniform approximation by Hölder functions.** On a bounded open set `Ω`, a continuous function
that tends to `0` at `∂Ω` is a uniform limit of bounded `α`-Hölder functions, for `0 < α ≤ 1`: its
extension by zero is uniformly continuous, so it is a uniform limit of smooth functions. -/
private theorem exists_holderSpace_forall_abs_sub_le (hb : Bornology.IsBounded (Ω : Set E))
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {v : E → ℝ} (hv : ContinuousOn v Ω)
    (hv0 : ∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : HolderSpace α Ω ℝ, ∀ x : Ω, |g x - v x| ≤ ε := by
  have hds : HasCompactSupport ((Ω : Set E).indicator v) :=
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      (support_indicator_subset.trans subset_closure)
  obtain ⟨g, hg, hgd⟩ := (hds.uniformContinuous_of_continuous
    (continuous_indicator_of_tendsto hv hv0)).exists_contDiff_dist_le hε
  obtain ⟨K, hK⟩ := (hg.of_le (by simp)).locallyLipschitz.locallyLipschitzOn (s := univ)
    |>.exists_holderOnWith_of_isCompact hα₁ hb.isCompact_closure (subset_univ _)
  refine ⟨HolderSpace.ofHolderOnWith hα₀ hb (hK.mono subset_closure), fun x ↦ ?_⟩
  refine (congrArg (|· - v x|) (HolderSpace.ofHolderOnWith_apply hα₀ hb _ x)).trans_le ?_
  simpa only [indicator_of_mem x.property, Real.dist_eq] using (hgd x).le

/-- **Approximate solutions.** Let `v` be a classical solution of `L v = f` vanishing on `∂Ω`. The
equation reads `L₀ v = f - c v`, where `L₀` is the operator without its zeroth-order term. For a
Hölder function `g` within `ε ≤ 1` of `v`, the solution `w` of `L₀ w = f - c g` is within a multiple
of `ε` of `v`, and it is `α`-Hölder with a constant that does not depend on `ε`. -/
private theorem exists_forall_exists_holderWith_and_abs_sub_le {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    {f : HolderSpace α Ω ℝ} {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0))
    (hLv : ∀ x : Ω, ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i x * fderiv ℝ v x (EuclideanSpace.single i 1) +
          c x * v x = f x) :
    ∃ (K : ℝ≥0) (D : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ w : Ω → ℝ, HolderWith K α w ∧
      ∀ x : Ω, |v x - w x| ≤ D * ε := by
  -- `v` is bounded.
  obtain ⟨g₁, hg₁⟩ :=
    exists_holderSpace_forall_abs_sub_le hb hα₀ hα₁.le hv.continuousOn hv0 one_pos
  set N : ℝ≥0 := ‖g₁‖₊ + 1
  have hN (x : Ω) : |v x| ≤ N := by
    push_cast [N]
    linarith [abs_sub_abs_le_abs_sub (v x) (g₁ x), abs_sub_comm (v x) (g₁ x), hg₁ x,
      HolderSpace.abs_apply_le_norm g₁ x]
  obtain ⟨D, hD⟩ := exists_forall_abs_sub_le hΩ hb hα₁.le (b := b) hlam ha
  obtain ⟨C, hC⟩ :=
    exists_holderWith_of_abs_nonDivergenceOperatorL_le hΩ hb hα₀ hα₁ hbdry (b := b) (c := 0) hlam ha
  refine ⟨C * (‖f‖₊ + ‖c‖₊ * (N + 1) + (N + ‖D‖₊ * ‖c‖₊)), D * ‖c‖, fun ε hε hε1 ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_holderSpace_forall_abs_sub_le hb hα₀ hα₁.le hv.continuousOn hv0 hε
  obtain ⟨w, ⟨hw, hLw⟩, -⟩ :=
    existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq hΩ hb hα₁ hα₀
      hbdry (b := b) (c := 0) hlam ha (fun _ ↦ le_rfl)
      (f - (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c g) 0
  rw [sub_zero] at hw
  have hLw' (x : Ω) : nonDivergenceOperatorL hΩ hb hα₁.le a b 0 w x = f x - c x * g x := by
    rw [hLw, HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply']
  have hvw := hD hv hv0 w hw (‖c‖ * ε) fun x ↦ by
    have h : c x * (g x - v x) = ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ∑ i, b i x * fderiv ℝ v x (EuclideanSpace.single i 1) - (f x - c x * g x) := by
      rw [← hLv]
      ring
    rw [hLw', ← h, abs_mul]
    exact mul_le_mul (HolderSpace.abs_apply_le_norm c x) (hg x) (abs_nonneg _) (norm_nonneg c)
  refine ⟨w, hC w hw _ _ (fun x ↦ ?_) fun x ↦ ?_, fun x ↦ (hvw x).trans_eq (mul_assoc _ _ _).symm⟩
  · have hgN : |g x| ≤ N + 1 := by linarith [abs_sub_abs_le_abs_sub (g x) (v x), hg x, hN x]
    rw [hLw']
    push_cast
    refine (abs_sub _ _).trans (add_le_add (HolderSpace.abs_apply_le_norm f x) ?_)
    rw [abs_mul]
    exact mul_le_mul (HolderSpace.abs_apply_le_norm c x) hgN (abs_nonneg _) (norm_nonneg c)
  · have h1 : D * (‖c‖ * ε) ≤ ‖D‖ * ‖c‖ :=
      mul_le_mul (le_abs_self D) (mul_le_of_le_one_right (norm_nonneg c) hε1) (by positivity)
        (norm_nonneg D)
    push_cast
    linarith [abs_sub_abs_le_abs_sub (w x) (v x), abs_sub_comm (w x) (v x), hvw x, hN x]

/-- **Classical solutions vanishing on `∂Ω` are `α`-Hölder**, as uniform limits of functions that
are `α`-Hölder with a common constant. -/
private theorem exists_holderOnWith_of_classicalSolution {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : E), lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    {f : HolderSpace α Ω ℝ} {v : E → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    (hv0 : ∀ z ∈ frontier (Ω : Set E), Tendsto v (𝓝[Ω] z) (𝓝 0))
    (hLv : ∀ x : Ω, ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i x * fderiv ℝ v x (EuclideanSpace.single i 1) +
          c x * v x = f x) :
    ∃ K, HolderOnWith K α v Ω := by
  obtain ⟨K, D, h⟩ := exists_forall_exists_holderWith_and_abs_sub_le hΩ hb hα₀ hα₁ hbdry hlam ha
    hv hv0 hLv
  have hk (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  choose w hwK hwv using fun k : ℕ ↦ h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat (hk k)
  refine ⟨K, HolderWith.restrict_iff.1 <| holderOnWith_univ.1 <|
    HolderOnWith.of_tendsto (l := atTop) (u := w) (fun x _ ↦ ?_)
      (Eventually.of_forall fun k ↦ (hwK k).holderOnWith univ)⟩
  have hlim : Tendsto (fun k : ℕ ↦ D * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hlim)
  rw [dist_comm]
  exact hwv k x

/-- **Classical solutions of the Dirichlet problem lie in `C^{2,α}(Ω)`** (Gilbarg–Trudinger,
Theorem 6.19 for `k = 0`). Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}`
boundary, and let `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` have coefficients in `C^{0,α}(Ω)`, with
`a` uniformly elliptic and `c` of any sign. Let `f ∈ C^{0,α}(Ω)` and `φ ∈ C^{2,α}(Ω)`, and let `u`
be a function that is `C²` on `Ω`, solves `L u = f` in `Ω` and equals `φ` on `∂Ω`, in the sense that
`u - φ` tends to `0` at every frontier point from inside `Ω`. Nothing else is assumed of `u`: no
bound on it or on its derivatives. Then `u` agrees on `Ω` with an element of `C^{2,α}(Ω)`, so its
derivatives through order two are bounded on `Ω` and its second derivative is `α`-Hölder on `Ω`. -/
theorem exists_apply_eq_of_sum_mul_fderiv_fderiv_add_sum_mul_fderiv_add_mul_eq (hα₀ : 0 < α)
    (hα₁ : α < 1) (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    {f : HolderSpace α Ω ℝ} {φ : CkHolderSpaceOn 2 α Ω ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hLu : ∀ x : Ω, ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + ∑ i, b i x * fderiv ℝ u x (EuclideanSpace.single i 1) +
          c x * u x = f x)
    (huφ : ∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      Tendsto (u - φ.extend) (𝓝[Ω] z) (𝓝 0)) :
    ∃ w : CkHolderSpaceOn 2 α Ω ℝ, ∀ x : Ω, w x = u x := by
  have hΩ := hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (finrank_euclideanSpace_fin (𝕜 := ℝ))
  -- `v = u - φ` is a classical solution of `L v = f - L φ` vanishing on `∂Ω`.
  set v := u - φ.extend
  have hv : ContDiffOn ℝ 2 v Ω := hu.sub φ.contDiffOn_extend
  have hLv (x : Ω) : ∑ i, ∑ j, a i j x * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) + ∑ i, b i x * fderiv ℝ v x (EuclideanSpace.single i 1) +
        c x * v x = (f - nonDivergenceOperatorL hΩ hb hα₁.le a b c φ) x := by
    have hx := Ω.isOpen.mem_nhds x.property
    rw [HolderSpace.sub_apply, nonDivergenceOperatorL_apply hΩ hb hα₁.le φ φ.extend_apply, ← hLu,
      fderiv_fderiv_sub (hu.contDiffAt hx) (φ.contDiffOn_extend.contDiffAt hx),
      fderiv_sub ((hu.contDiffAt hx).differentiableAt (by norm_num))
        (φ.differentiableAt_extend x.property)]
    simp only [v, _root_.sub_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  -- So `c v` is `α`-Hölder, and the operator `L₀` without zeroth-order term has a solution `w` in
  -- `C^{2,α}(Ω)` of `L₀ w = f - L φ - c v`.
  obtain ⟨K, hK⟩ := exists_holderOnWith_of_classicalSolution hΩ hb hα₀ hα₁ hbdry hlam ha hv huφ hLv
  set V := HolderSpace.ofHolderOnWith hα₀ hb hK
  have hV (x : Ω) : V x = v x := HolderSpace.ofHolderOnWith_apply hα₀ hb _ x
  obtain ⟨w, ⟨hw, hLw⟩, -⟩ :=
    existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq hΩ hb hα₁ hα₀
      hbdry (b := b) (c := 0) hlam ha (fun _ ↦ le_rfl)
      (f - nonDivergenceOperatorL hΩ hb hα₁.le a b c φ -
        (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c V) 0
  rw [sub_zero] at hw
  -- The maximum principle identifies `v` with `w`.
  obtain ⟨D, hD⟩ := exists_forall_abs_sub_le hΩ hb hα₁.le (b := b) hlam ha
  have hvw := hD hv huφ w hw 0 fun x ↦ by
    rw [hLw, HolderSpace.sub_apply, ← hLv, ContinuousLinearMap.compHolder₂_apply, hV,
      ContinuousLinearMap.mul_apply', add_sub_cancel_right, sub_self, abs_zero]
  refine ⟨w + φ, fun x ↦ ?_⟩
  have h := hvw x
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  simp only [coe_add, Pi.add_apply, ← h, v, Pi.sub_apply, extend_apply, sub_add_cancel]

end TauCeti.CkHolderSpaceOn
