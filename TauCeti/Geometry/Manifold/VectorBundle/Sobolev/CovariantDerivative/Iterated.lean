/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.IteratedCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.HigherOrder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.OrderInclusion
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Holder.IteratedCovariantDerivative

/-!
# Iterated covariant derivatives of Sobolev sections and the iterated connection norm

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre and a finite bundle
atlas `A` over a manifold without boundary modelled on a finite-dimensional real inner product space
(so `M` is compact), and let `∇ᵀ` and `∇` be smooth connections on `TM` and `V`. The `j`-th
covariant derivative `∇ʲσ` of a section `σ` of `V`
(`CovariantDerivative.iteratedCovariantDerivative`) is a section of the bundle `Mult^j(TM, V)` of
`V`-valued covariant tensors of rank `j`. For `1 ≤ p ≤ ∞` and `k + j ≤ m` this file extends `∇ʲ` to
a bounded operator

`∇ʲ : W^{m,p}(V) → W^{k,p}(Mult^j(TM, V))`

(`CovariantDerivative.iteratedCovariantDerivativeSobolevL`), and shows that the finite-chart norm of
`W^{m,p}(V)` is equivalent to the iterated connection norm

`‖w‖_{W^{m,p}} ≃ ∑_{j ≤ m} ‖∇ʲw‖_{W^{0,p}}`

(`CovariantDerivative.exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL`,
`CovariantDerivative.exists_sum_norm_iteratedCovariantDerivativeSobolevL_le`). The norm of `W^{0,p}`
is an `Lᵖ` norm of chart readings; the version with fibre norms on `M` is in
`TauCeti/Geometry/Manifold/VectorBundle/Sobolev/CovariantDerivative/ConnectionNorm.lean`.

The step from `∇ʲ` to `∇ʲ⁺¹` is the total covariant derivative
(`CovariantDerivative.totalCovariantDerivativeSobolevL`): the realization
`IsCovariantDerivativeOn.sobolevSuccL` of the connection induced on `Mult^j(TM, V)`, followed by the
isomorphism `TauCeti.SobolevSection.tangentMultilinearSuccEquivL` which regards one-forms with
values in the tensors of rank `j` as tensors of rank `j + 1`. By the one-step estimate
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`, the norm of
`∇ʲw` in `W^{k+1,p}` is controlled by the norms of `∇ʲw` and `∇ʲ⁺¹w` in `W^{k,p}`. Induction on `k`,
for all `j` at once, reduces to `k = 0`.

## Main definitions

* `CovariantDerivative.totalCovariantDerivativeSobolevL`: the total covariant derivative
  `W^{k+1,p}(Mult^j(TM, V)) → W^{k,p}(Mult^(j+1)(TM, V))`.
* `CovariantDerivative.iteratedCovariantDerivativeSobolevL`: the `j`-th covariant derivative
  `W^{m,p}(V) → W^{k,p}(Mult^j(TM, V))` for `k + j ≤ m`.

## Main results

* `CovariantDerivative.represents_totalCovariantDerivativeSobolevL`,
  `CovariantDerivative.represents_iteratedCovariantDerivativeSobolevL`: agreement with the classical
  covariant derivatives on sections of class `C^{k+1}` and `C^{k+j}`.
* `CovariantDerivative.lowerOrderL_iteratedCovariantDerivativeSobolevL`,
  `CovariantDerivative.orderInclusionL_iteratedCovariantDerivativeSobolevL`,
  `CovariantDerivative.iteratedCovariantDerivativeSobolevL_orderInclusionL`: independence of the
  orders `k` and `m`.
* `CovariantDerivative.exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL`,
  `CovariantDerivative.exists_sum_norm_iteratedCovariantDerivativeSobolevL_le`: the finite-chart and
  iterated connection norms of `W^{m,p}(V)` are equivalent.

## References

* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their description in charts).
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Springer GTM 176 (2018),
  Chapter 4 (total covariant derivatives).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti TauCeti.FiniteBundleAtlas TauCeti.SobolevSection
open scoped Manifold ContDiff ENNReal

universe u

namespace CovariantDerivative

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (covT : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
  (cov : CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative covT ∞] [ContMDiffCovariantDerivative cov ∞]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### The total covariant derivative -/

/-- **The total covariant derivative of Sobolev tensor fields**, as a bounded operator
`W^{k+1,p}(Mult^j(TM, V)) → W^{k,p}(Mult^(j+1)(TM, V))`, for `1 ≤ p ≤ ∞`: the realization
`IsCovariantDerivativeOn.sobolevSuccL` of the connection induced on `Mult^j(TM, V)`, whose values
are one-forms with values in `Mult^j(TM, V)`, regarded as tensor fields of rank `j + 1`. -/
def totalCovariantDerivativeSobolevL (j k : ℕ) :
    SobolevSection (A.tangentMultilinear j) μ p (k + 1) →L[ℝ]
      SobolevSection (A.tangentMultilinear (j + 1)) μ p k :=
  (tangentMultilinearSuccEquivL A μ p j k).toContinuousLinearMap ∘L
    (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.sobolevSuccL
      ContMDiffCovariantDerivative.contMDiff (A.tangentMultilinear j) μ p k

/-- The total covariant derivative is the realization of the induced connection, regarded as a
tensor field. -/
theorem totalCovariantDerivativeSobolevL_apply (j k : ℕ)
    (w : SobolevSection (A.tangentMultilinear j) μ p (k + 1)) :
    totalCovariantDerivativeSobolevL covT cov A μ p j k w =
      tangentMultilinearSuccEquivL A μ p j k
        ((covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.sobolevSuccL
          ContMDiffCovariantDerivative.contMDiff (A.tangentMultilinear j) μ p k w) :=
  (rfl)

/-- The total covariant derivative commutes with forgetting the highest weak derivative. -/
@[simp]
theorem lowerOrderL_totalCovariantDerivativeSobolevL (j k : ℕ)
    (w : SobolevSection (A.tangentMultilinear j) μ p (k + 1 + 1)) :
    (A.tangentMultilinear (j + 1)).sectionChartData.lowerOrderL μ p k
        (totalCovariantDerivativeSobolevL covT cov A μ p j (k + 1) w) =
      totalCovariantDerivativeSobolevL covT cov A μ p j k
        ((A.tangentMultilinear j).sectionChartData.lowerOrderL μ p (k + 1) w) := by
  simp only [totalCovariantDerivativeSobolevL_apply, lowerOrderL_tangentMultilinearSuccEquivL,
    IsCovariantDerivativeOn.lowerOrderL_sobolevSuccL]

variable {A μ p}

/-- **Agreement with the classical total covariant derivative.** If a `C^{k+1}` tensor field `B`
represents `w ∈ W^{k+1,p}(Mult^j(TM, V))`, then its total covariant derivative `∇B` represents the
total covariant derivative of `w`. -/
theorem represents_totalCovariantDerivativeSobolevL {j k : ℕ}
    {w : SobolevSection (A.tangentMultilinear j) μ p (k + 1)}
    {B : ∀ x : M, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) x) (V x)}
    (hw : w.Represents B)
    (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F))
      (k + 1 : ℕ) fun x ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
        (E := fun y ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) y) (V y))
        x (B x)) :
    (totalCovariantDerivativeSobolevL covT cov A μ p j k w).Represents
      (totalCovariantDerivative covT cov j B) := by
  have hn : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) hn
  have := ContMDiffVectorBundle.of_le (F := ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) F)
    (E := fun y : M ↦ ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ TangentSpace 𝓘(ℝ, E) y) (V y))
    (IB := 𝓘(ℝ, E)) hn
  obtain rfl : w = ofContMDiffSection (A.tangentMultilinear j) μ p (k + 1) ⟨B, hB⟩ :=
    eq_of_ae_eq_coord hw (chartValueL_ofContMDiffSection_ae _ μ p (k + 1) ⟨B, hB⟩)
  rw [totalCovariantDerivativeSobolevL_apply,
    represents_tangentMultilinearSuccEquivL_iff (totalCovariantDerivative_apply covT cov j B)]
  exact fun i ↦ (ae_image_tangentHom_iff (A.tangentMultilinear j) μ i).2 <|
    (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
      |>.chartValueL_sobolevSuccL_ofContMDiffSection_ae ContMDiffCovariantDerivative.contMDiff
        (A.tangentMultilinear j) μ p k ⟨B, hB⟩ i

variable (A μ p) in
/-- **One total covariant derivative controls one weak derivative.** There is `C` with
`‖w‖_{W^{k+1,p}} ≤ C (‖w‖_{W^{k,p}} + ‖∇w‖_{W^{k,p}})` for every `w ∈ W^{k+1,p}(Mult^j(TM, V))`,
where `∇w` is the total covariant derivative. -/
theorem exists_norm_le_mul_norm_lowerOrderL_add_norm_totalCovariantDerivativeSobolevL (j k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ w : SobolevSection (A.tangentMultilinear j) μ p (k + 1),
      ‖w‖ ≤ C * (‖(A.tangentMultilinear j).sectionChartData.lowerOrderL μ p k w‖ +
        ‖totalCovariantDerivativeSobolevL covT cov A μ p j k w‖) := by
  obtain ⟨C, hC⟩ := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv
    |>.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL
      ContMDiffCovariantDerivative.contMDiff (A.tangentMultilinear j) μ p k
  set e := tangentMultilinearSuccEquivL A μ p j k
  refine ⟨max C 0 * (1 + ‖e.symm.toContinuousLinearMap‖), by positivity, fun w ↦ (hC w).trans ?_⟩
  set u := (covT.continuousMultilinearMap (Fin j) cov).isCovariantDerivativeOnUniv.sobolevSuccL
    ContMDiffCovariantDerivative.contMDiff (A.tangentMultilinear j) μ p k w
  have hu : ‖u‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
      ‖totalCovariantDerivativeSobolevL covT cov A μ p j k w‖ := by
    simpa [totalCovariantDerivativeSobolevL_apply, e, u] using
      e.symm.toContinuousLinearMap.le_opNorm (e u)
  rw [mul_assoc]
  refine mul_le_mul (le_max_left C 0) ?_ (by positivity) (le_max_right C 0)
  nlinarith [mul_nonneg (norm_nonneg e.symm.toContinuousLinearMap)
    (norm_nonneg ((A.tangentMultilinear j).sectionChartData.lowerOrderL μ p k w)),
    norm_nonneg (totalCovariantDerivativeSobolevL covT cov A μ p j k w)]

/-! ### The iterated covariant derivatives -/

variable (A μ p) in
/-- **The iterated covariant derivatives of Sobolev sections.** For `k + j ≤ m` and `1 ≤ p ≤ ∞`, the
`j`-th covariant derivative `∇ʲ` as a bounded operator `W^{m,p}(V) → W^{k,p}(Mult^j(TM, V))`. The
operator `∇⁰` is the inclusion `W^{m,p}(V) → W^{k,p}(V)`, with sections regarded as tensor fields of
rank `0`, and `∇ʲ⁺¹` is the total covariant derivative
`CovariantDerivative.totalCovariantDerivativeSobolevL` of `∇ʲ`. -/
def iteratedCovariantDerivativeSobolevL : (j : ℕ) → {k m : ℕ} → k + j ≤ m →
    (SobolevSection A μ p m →L[ℝ] SobolevSection (A.tangentMultilinear j) μ p k)
  | 0, k, _, h => (tangentMultilinearZeroEquivL A μ p k).toContinuousLinearMap ∘L
      A.sectionChartData.orderInclusionL μ p h
  | j + 1, k, _, h => totalCovariantDerivativeSobolevL covT cov A μ p j k ∘L
      iteratedCovariantDerivativeSobolevL j (k := k + 1) (by omega)

/-- The zeroth covariant derivative regards a section as a tensor field of rank `0`. -/
theorem iteratedCovariantDerivativeSobolevL_zero_apply {k m : ℕ} (h : k + 0 ≤ m)
    (w : SobolevSection A μ p m) :
    iteratedCovariantDerivativeSobolevL covT cov A μ p 0 h w =
      tangentMultilinearZeroEquivL A μ p k (A.sectionChartData.orderInclusionL μ p h w) :=
  (rfl)

/-- The recursion `∇ʲ⁺¹ = ∇ ∘ ∇ʲ` for the total covariant derivative `∇`. -/
theorem iteratedCovariantDerivativeSobolevL_succ_apply {j k m : ℕ} (h : k + (j + 1) ≤ m)
    (w : SobolevSection A μ p m) :
    iteratedCovariantDerivativeSobolevL covT cov A μ p (j + 1) h w =
      totalCovariantDerivativeSobolevL covT cov A μ p j k
        (iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := k + 1) (by omega) w) :=
  (rfl)

/-- The iterated covariant derivatives do not depend on the order of the target: forgetting the
highest weak derivative of `∇ʲw` in `W^{k+1,p}` gives `∇ʲw` in `W^{k,p}`. -/
@[simp]
theorem lowerOrderL_iteratedCovariantDerivativeSobolevL {j k m : ℕ} (h : k + 1 + j ≤ m)
    (w : SobolevSection A μ p m) :
    (A.tangentMultilinear j).sectionChartData.lowerOrderL μ p k
        (iteratedCovariantDerivativeSobolevL covT cov A μ p j h w) =
      iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := k) (by omega) w := by
  induction j generalizing k with
  | zero =>
    simp only [iteratedCovariantDerivativeSobolevL_zero_apply,
      lowerOrderL_tangentMultilinearZeroEquivL, SectionChartData.lowerOrderL_orderInclusionL]
  | succ j ih =>
    simp only [iteratedCovariantDerivativeSobolevL_succ_apply,
      lowerOrderL_totalCovariantDerivativeSobolevL, ih]

/-- The iterated covariant derivatives do not depend on the order of the target: for `k ≤ l`, the
inclusion into `W^{k,p}` of `∇ʲw` in `W^{l,p}` is `∇ʲw` in `W^{k,p}`. -/
@[simp]
theorem orderInclusionL_iteratedCovariantDerivativeSobolevL {j k l m : ℕ} (hk : k ≤ l)
    (h : l + j ≤ m) (w : SobolevSection A μ p m) :
    (A.tangentMultilinear j).sectionChartData.orderInclusionL μ p hk
        (iteratedCovariantDerivativeSobolevL covT cov A μ p j h w) =
      iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := k) (by omega) w := by
  induction l, hk using Nat.le_induction with
  | base => rw [SectionChartData.orderInclusionL_self]
  | succ l hk ih =>
    rw [← ih (by omega), ← lowerOrderL_iteratedCovariantDerivativeSobolevL covT cov h,
      SectionChartData.orderInclusionL_lowerOrderL]

/-- The iterated covariant derivatives do not depend on the order of the source: they commute with
the inclusions `W^{m,p}(V) → W^{l,p}(V)`. -/
@[simp]
theorem iteratedCovariantDerivativeSobolevL_orderInclusionL {j k l m : ℕ} (h : k + j ≤ l)
    (hl : l ≤ m) (w : SobolevSection A μ p m) :
    iteratedCovariantDerivativeSobolevL covT cov A μ p j h
        (A.sectionChartData.orderInclusionL μ p hl w) =
      iteratedCovariantDerivativeSobolevL covT cov A μ p j (h.trans hl) w := by
  induction j generalizing k with
  | zero => simp only [iteratedCovariantDerivativeSobolevL_zero_apply,
      SectionChartData.orderInclusionL_orderInclusionL]
  | succ j ih => simp only [iteratedCovariantDerivativeSobolevL_succ_apply, ih]

/-- **Agreement with the classical iterated covariant derivatives.** If a section `σ` of class
`C^{k+j}` represents `w ∈ W^{m,p}(V)`, where `k + j ≤ m`, then `∇ʲσ` represents `∇ʲw` in
`W^{k,p}(Mult^j(TM, V))`. -/
theorem represents_iteratedCovariantDerivativeSobolevL {j k m : ℕ} (h : k + j ≤ m)
    {w : SobolevSection A μ p m} {σ : ∀ x, V x} (hw : w.Represents σ)
    (hσ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (k + j : ℕ)
      fun x ↦ TotalSpace.mk' F x (σ x)) :
    (iteratedCovariantDerivativeSobolevL covT cov A μ p j h w).Represents
      (iteratedCovariantDerivative covT cov j σ) := by
  induction j generalizing k with
  | zero =>
    rw [iteratedCovariantDerivativeSobolevL_zero_apply, represents_tangentMultilinearZeroEquivL_iff
      (iteratedCovariantDerivative_zero_apply covT cov σ), represents_orderInclusionL_iff]
    exact hw
  | succ j ih =>
    have hn (l : ℕ) : (l : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := mod_cast le_top
    rw [iteratedCovariantDerivativeSobolevL_succ_apply, iteratedCovariantDerivative_succ]
    rw [show k + (j + 1) = k + 1 + j by omega] at hσ
    refine represents_totalCovariantDerivativeSobolevL covT cov (ih (by omega) hσ) ?_
    exact (memHolderSection_exponent_zero_iff_contMDiff (hn _)).1 <|
      memHolderSection_iteratedCovariantDerivative (A := A) covT cov zero_le_one <|
        (memHolderSection_exponent_zero_iff_contMDiff (hn _)).2 hσ

/-! ### The iterated connection norm -/

/-- A term of a family of nonnegative numbers indexed by the natural numbers up to `m` is at most
their sum. -/
private theorem le_sum_fin {m : ℕ} (g : ∀ i, i ≤ m → ℝ) (hg : ∀ i hi, 0 ≤ g i hi) {j : ℕ}
    (hj : j ≤ m) : g j hj ≤ ∑ i : Fin (m + 1), g i i.is_le :=
  Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ g i i.is_le)
    (fun _ _ ↦ hg _ _) (Finset.mem_univ (⟨j, Nat.lt_succ_iff.2 hj⟩ : Fin (m + 1)))

variable (A μ p) in
/-- For `k + j ≤ m`, the norm of `∇ʲw` in `W^{k,p}` is controlled by the norms of the covariant
derivatives of `w ∈ W^{m,p}(V)` up to order `m` in `W^{0,p}`. -/
private theorem exists_norm_iteratedCovariantDerivativeSobolevL_le_mul_sum (m k j : ℕ)
    (h : k + j ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ w : SobolevSection A μ p m,
      ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j h w‖ ≤
        C * ∑ i : Fin (m + 1), ‖iteratedCovariantDerivativeSobolevL covT cov A μ p i (k := 0)
          (by omega) w‖ := by
  induction k generalizing j with
  | zero =>
    refine ⟨1, zero_le_one, fun w ↦ ?_⟩
    rw [one_mul]
    exact le_sum_fin (fun i hi ↦
      ‖iteratedCovariantDerivativeSobolevL covT cov A μ p i (k := 0) (by omega) w‖)
      (fun _ _ ↦ norm_nonneg _) (by omega)
  | succ k ih =>
    obtain ⟨C, hC, h₀⟩ :=
      exists_norm_le_mul_norm_lowerOrderL_add_norm_totalCovariantDerivativeSobolevL covT cov A μ p
        j k
    obtain ⟨C₁, hC₁, h₁⟩ := ih j (by omega)
    obtain ⟨C₂, hC₂, h₂⟩ := ih (j + 1) (by omega)
    refine ⟨C * (C₁ + C₂), by positivity, fun w ↦ (h₀ _).trans ?_⟩
    rw [lowerOrderL_iteratedCovariantDerivativeSobolevL,
      ← iteratedCovariantDerivativeSobolevL_succ_apply covT cov (by omega), mul_assoc, add_mul]
    gcongr
    exacts [h₁ w, h₂ w]

variable (A μ p) in
/-- **The finite-chart norm is bounded by the iterated connection norm.** There is `C` with
`‖w‖_{W^{m,p}} ≤ C ∑_{j ≤ m} ‖∇ʲw‖_{Lᵖ}` for every `w ∈ W^{m,p}(V)`, where `‖·‖_{Lᵖ}` is the norm of
`W^{0,p}(Mult^j(TM, V))`. -/
theorem exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ w : SobolevSection A μ p m,
      ‖w‖ ≤ C * ∑ j : Fin (m + 1), ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0)
        (by omega) w‖ := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_iteratedCovariantDerivativeSobolevL_le_mul_sum covT cov A μ p m m 0 le_rfl
  set e := tangentMultilinearZeroEquivL A μ p m
  refine ⟨‖e.symm.toContinuousLinearMap‖ * C, by positivity, fun w ↦ ?_⟩
  have hw := e.symm.toContinuousLinearMap.le_opNorm (e w)
  have h' := h w
  rw [iteratedCovariantDerivativeSobolevL_zero_apply, SectionChartData.orderInclusionL_self] at h'
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at hw
  rw [mul_assoc]
  exact hw.trans (by gcongr)

variable (A μ p) in
/-- **The iterated connection norm is bounded by the finite-chart norm.** There is `C` with
`∑_{j ≤ m} ‖∇ʲw‖_{Lᵖ} ≤ C ‖w‖_{W^{m,p}}` for every `w ∈ W^{m,p}(V)`. Together with
`CovariantDerivative.exists_norm_le_mul_sum_norm_iteratedCovariantDerivativeSobolevL`, the
finite-chart and iterated connection norms of `W^{m,p}(V)` are equivalent. -/
theorem exists_sum_norm_iteratedCovariantDerivativeSobolevL_le (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ w : SobolevSection A μ p m,
      ∑ j : Fin (m + 1), ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0)
        (by omega) w‖ ≤ C * ‖w‖ :=
  ⟨∑ j : Fin (m + 1), ‖iteratedCovariantDerivativeSobolevL covT cov A μ p j (k := 0) (m := m)
      (by omega)‖, Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.opNorm_nonneg _, fun w ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ w⟩

end CovariantDerivative
