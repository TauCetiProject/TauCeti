/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.ForcedDisc.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.UnitDisc.TotallyRealBoundary.LocalEstimate
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Geometry.Manifold.SmoothEmbedding.Straightening
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Forced holomorphic discs of small energy

Let `E` be a finite-dimensional complex vector space, `N` a compact manifold and `ι : N → E` a
totally real embedding, for instance a compact Lagrangian submanifold of `ℂⁿ`. This file is about
the forced discs `u ∈ C^{1,α}(D, E)`, the solutions of

`u_s + i u_t = G (z, u)`, `u(∂D) ⊆ ι(N)`,

whose energy `∫_D |Du|²` and whose forcing `G` are both small. They are close to a constant disc in
the norm of `C^{1,α}(D, E)`, uniformly over all discs and all forcings with a given Lipschitz
constant (`TauCeti.IsTotallyRealEmbedding.exists_norm_sub_const_closureExtend_lt`). The energy only
controls `Du` in `L²`, the borderline case in which `u` need not even be continuous, so this uses
the equation and the boundary condition.

As a consequence, let `G` depend on a parameter `p` and vanish for `p = p₀`. The implicit function
theorem describes the forced discs with `u(1) = ι x₀` near the constant disc `ι x₀`: they form
the graph of a map `u = U(p)`
(`TauCeti.IsTotallyRealEmbedding.exists_contDiffAt_isForcedDisc_and_eq_iff`). For `p` close to `p₀`,
there are no others of small energy, near the constant disc or not
(`TauCeti.IsTotallyRealEmbedding.exists_eventually_isForcedDisc_and_forall_eq`). In Gromov's proof
that a compact Lagrangian submanifold of `ℂⁿ` bounds a nonconstant holomorphic disc, the energy of
the discs with contractible boundary loop is bounded by the square of the forcing. Hence near
`λ = 0` the space of solutions `(λ, u)`, `λ ≥ 0`, with `u(1) = ι x₀` is the curve `u = U(λ)`.

**Proof.** The localized `C^{1,α}` estimate of
`TauCeti.IsMaximalTotallyReal.exists_holderOnWith_fderiv_of_straightening` holds along `ι(N)` with
uniform constants, as `N` is compact. Let `c` be the supremum of `‖Du‖` and suppose that `c > η`.
Choose `z₀` with `‖Du(z₀)‖ ≥ c / 2` and rescale at `z₀` by the factor `d = κ / c`, for a small
constant `κ`. If the distance of `z₀` to the circle is at least `d`, then the rescaling is
`z ↦ z₀ + d z`; otherwise it is an automorphism of the disc, `z ↦ e (z + τ) / (1 + τ z)` with
`τ = 1 - d` and `|e| = 1`, so that the boundary condition stays on the unit circle. The rescaled map
`v` solves an equation with small forcing, `‖Dv‖` is bounded by a multiple of `κ`, and it is at
least `κ / 8` at a point. By the localized estimate, `Dv` has a bounded Hölder constant, so `‖Dv‖`
is at least `κ / 16` on a set of definite size. Hence the energy of `v`, and so that of `u`, is
bounded below by a constant depending only on `η` and the Lipschitz constant of `G`. Thus small
energy makes `‖Du‖` small, and the localized estimate on the whole disc then bounds the Hölder
constant of `Du`.

## Main results

* `TauCeti.IsTotallyRealEmbedding.exists_norm_sub_const_closureExtend_lt`: forced discs with small
  energy and small forcing are `C^{1,α}`-close to the constant disc at their value at `1`.
* `TauCeti.IsTotallyRealEmbedding.exists_eventually_isForcedDisc_and_forall_eq`: near a parameter
  with zero forcing, the forced discs of small energy with a fixed value at `1` form a graph.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Section 4.1 (the energy is bounded below by rescaling) and Section 9.2
  (Lagrangian submanifolds of `ℂⁿ` bound holomorphic discs).
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set MeasureTheory
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

open CkHolderSpaceOn

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ≥0}

/-! ### The localized estimate, uniformly along a compact submanifold -/

/-- The data of the localized estimate: a map `v` on `T ∩ D`, with finite `C^{1,α}` norm, that
solves `v_s + i v_t = g` with boundary values in `R`, stays within `m` of `v₀`, has derivative
bounded by `m`, and `g` and its Hölder constant are bounded by `M m`. -/
private structure IsLocalSolution (α : ℝ≥0) (R : Set E) (T : Set ℂ) (M m : ℝ≥0) (v₀ : E)
    (v g : ℂ → E) : Prop where
  contDiffOn : ContDiffOn ℝ 1 v (T ∩ ball 0 1)
  holder : ∃ K, HolderOnWith K α (fderiv ℝ v) (T ∩ ball 0 1)
  dist_le : ∀ z ∈ T ∩ ball 0 1, dist (v z) v₀ ≤ m
  norm_fderiv_le : ∀ z ∈ T ∩ ball 0 1, ‖fderiv ℝ v z‖ ≤ m
  norm_le : ∀ z ∈ T ∩ ball 0 1, ‖g z‖ ≤ M * m
  holderOnWith : HolderOnWith (M * m) α g (T ∩ ball 0 1)
  equation : ∀ z ∈ T ∩ ball 0 1, fderiv ℝ v z 1 + I • fderiv ℝ v z I = g z
  boundary : ∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ R, Tendsto v (𝓝[ball 0 1] w) (𝓝 l)

/-- The localized `C^{1,α}` estimate, for solutions with boundary values in `R` that are close to a
point of `A`: the derivative has Hölder constant at most `C m` on a smaller set. -/
private def HasLocalEstimate (α : ℝ≥0) (R A : Set E) : Prop :=
  ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ ⦃S T : Set ℂ⦄, IsCompact S → IsOpen T → Convex ℝ T → S ⊆ T →
    ∀ M : ℝ≥0, ∃ C : ℝ≥0, ∀ ⦃m : ℝ≥0⦄ ⦃v₀ : E⦄ ⦃v g : ℂ → E⦄, m ≤ ρ → v₀ ∈ A →
      IsLocalSolution α R T M m v₀ v g → HolderOnWith (C * m) α (fderiv ℝ v) (S ∩ ball 0 1)

private theorem HasLocalEstimate.mono {R A A' : Set E} (h : HasLocalEstimate α R A)
    (hA : A' ⊆ A) : HasLocalEstimate α R A' := by
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨ρ, hρ, fun S T hS hT hTc hST M ↦ ?_⟩
  obtain ⟨C, hC⟩ := h hS hT hTc hST M
  exact ⟨C, fun m v₀ v g hm hv₀ hv ↦ hC hm (hA hv₀) hv⟩

private theorem HasLocalEstimate.union {R A A' : Set E} (h : HasLocalEstimate α R A)
    (h' : HasLocalEstimate α R A') : HasLocalEstimate α R (A ∪ A') := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨ρ', hρ', h'⟩ := h'
  refine ⟨min ρ ρ', lt_min hρ hρ', fun S T hS hT hTc hST M ↦ ?_⟩
  obtain ⟨C, hC⟩ := h hS hT hTc hST M
  obtain ⟨C', hC'⟩ := h' hS hT hTc hST M
  refine ⟨max C C', fun m v₀ v g hm hv₀ hv ↦ ?_⟩
  rcases hv₀ with hv₀ | hv₀
  · exact (hC (hm.trans (min_le_left _ _)) hv₀ hv).mono_const (by gcongr; exact le_max_left _ _)
  · exact (hC' (hm.trans (min_le_right _ _)) hv₀ hv).mono_const (by gcongr; exact le_max_right _ _)

/-- The localized estimate holds near each point at which `R` is straightened. -/
private theorem exists_hasLocalEstimate_of_straightening [FiniteDimensional ℂ E] [CompleteSpace E]
    {Λ : Submodule ℝ E}
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) Λ)
    (hα0 : 0 < α) (hα1 : α < 1) {Φ : OpenPartialHomeomorph E E} {R : Set E} (h0 : 0 ∈ Φ.source)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦs : ContDiffAt ℝ 2 Φ.symm (Φ 0)) (hΦD : HasFDerivAt Φ (.id ℝ E) 0)
    (hΦΛ : ∀ᶠ y in 𝓝 0, Φ y ∈ R → y ∈ Λ) :
    ∃ r > 0, HasLocalEstimate α R (R ∩ ball (Φ 0) r) := by
  have hs : Φ.symm (Φ 0) = 0 := Φ.left_inv h0
  have ht := Φ.eventually_right_inverse (Φ.map_source h0)
  have hst : Tendsto Φ.symm (𝓝 (Φ 0)) (𝓝 0) := by simpa [hs] using hΦs.continuousAt.tendsto
  have hR : ∀ᶠ x in 𝓝 (Φ 0), x ∈ R → Φ.symm x ∈ Λ := by
    filter_upwards [ht, hst.eventually hΦΛ] with x hx hx' hxR
    exact hx' (by rwa [hx])
  obtain ⟨ρ, hρ, h⟩ := hΛ.exists_holderOnWith_fderiv_of_straightening hα0 hα1 hΦ hΦD hΦs hs ht hR
  refine ⟨ρ, hρ, ρ, hρ, fun S T hS hT hTc hST M ↦ ?_⟩
  obtain ⟨C, hC⟩ := h hS hT hTc hST M
  exact ⟨C, fun m v₀ v g hm hv₀ hv ↦ hC hm hv₀.1 (mem_ball.1 hv₀.2).le hv.contDiffOn hv.holder
    (fun z hz ↦ ⟨hv.dist_le z hz, hv.norm_fderiv_le z hz, hv.norm_le z hz⟩) hv.holderOnWith
    hv.equation hv.boundary⟩

section Uniform

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] {ι : N → E}

/-- The localized estimate holds uniformly along a compact totally real submanifold. -/
private theorem IsTotallyRealEmbedding.hasLocalEstimate [CompactSpace N]
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) 2
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) : HasLocalEstimate α (range ι) (range ι) := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc := h.isSmoothEmbedding.contMDiff.continuous
  refine (isCompact_range hc).induction_on (p := HasLocalEstimate α (range ι))
    ⟨1, one_pos, fun S T _ _ _ _ M ↦ ⟨0, fun m v₀ v g _ hv₀ ↦ hv₀.elim⟩⟩
    (fun s t hst ht ↦ ht.mono hst) (fun s t hs ht ↦ hs.union ht) ?_
  rintro _ ⟨x₀, rfl⟩
  have hιs := h.isSmoothEmbedding.contMDiff.contMDiffAt (x := x₀)
  let D : F →L[ℝ] E := mfderiv I' 𝓘(ℝ, E) ι x₀
  have hDΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) D.range := by
    rw [← AlmostComplexStructure.ofComplexModule_toLinearMap E]
    exact isMaximalTotallyRealMap_iff.1 h.isMaximalTotallyRealMap x₀
  obtain ⟨Φ, a, h0, hΦ0, hΦ, hΦs, hΦD, -, -, -, hΦΛ, -⟩ :=
    exists_openPartialHomeomorph_mem_range_iff (by simp) h.isSmoothEmbedding.isEmbedding.isInducing
      hιs (D := D) (hιs.mdifferentiableAt (by simp)).hasMFDerivAt
      (h.isMaximalTotallyRealMap.mfderiv_injective h.two_mul_finrank x₀)
  rw [← hΦ0] at hΦs ⊢
  obtain ⟨r, hr, hest⟩ := exists_hasLocalEstimate_of_straightening hDΛ hα0 hα1 h0 hΦ hΦs hΦD
    (hΦΛ.mono fun y hy ↦ hy.1)
  exact ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), hest⟩

omit [I'.Boundaryless] in
/-- The localized estimate in the interior, where there is no boundary condition: the constant `0`
is the only point, and the coordinates are linear. -/
private theorem hasLocalEstimate_singleton_zero [Nonempty N]
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) 2
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) : HasLocalEstimate α ({0} : Set E) {0} := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let x₀ : N := Classical.arbitrary N
  let D : F →L[ℝ] E := mfderiv I' 𝓘(ℝ, E) ι x₀
  have hDΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) D.range := by
    rw [← AlmostComplexStructure.ofComplexModule_toLinearMap E]
    exact isMaximalTotallyRealMap_iff.1 h.isMaximalTotallyRealMap x₀
  obtain ⟨r, hr, hest⟩ := exists_hasLocalEstimate_of_straightening (R := {0}) hDΛ hα0 hα1
    (Φ := .refl E) (mem_univ _) contDiffAt_id contDiffAt_id (hasFDerivAt_id _)
    (.of_forall fun y hy ↦ by
      rw [show y = 0 from hy]
      exact D.range.zero_mem)
  exact hest.mono (by simpa using hr)

end Uniform

/-! ### Rescaling -/

/-- A disc `u`, with finite `C^{1,α}` norm, that solves `u_s + i u_t = g` for a forcing `g` of norm
at most `δ`, which is Lipschitz in terms of a bound on the derivative of `u`, as for
`g (z) = G (z, u z)`. -/
private structure IsDiscSolution (α L : ℝ≥0) (δ : ℝ) (u g : ℂ → E) : Prop where
  contDiffOn : ContDiffOn ℝ 1 u (ball 0 1)
  holder : ∃ K, HolderOnWith K α (fderiv ℝ u) (ball 0 1)
  equation : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + I • fderiv ℝ u z I = g z
  norm_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ δ
  lipschitzOnWith : ∀ c : ℝ≥0, (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c) →
    LipschitzOnWith (L * (1 + c)) g (ball 0 1)

/-- A holomorphic injection `φ` of `T ∩ D` into `D`, with derivative `φ'`, that rescales by the
factor `d`, up to constants. -/
private structure IsRescaling (φ φ' : ℂ → ℂ) (T : Set ℂ) (d : ℝ≥0) : Prop where
  isOpen : IsOpen T
  convex : Convex ℝ T
  hasDerivAt : ∀ z ∈ T ∩ ball 0 1, HasDerivAt φ (φ' z) z
  mapsTo : MapsTo φ (T ∩ ball 0 1) (ball 0 1)
  injOn : InjOn φ (T ∩ ball 0 1)
  norm_le : ∀ z ∈ T ∩ ball 0 1, ‖φ' z‖ ≤ 8 * d
  lipschitzOnWith : LipschitzOnWith (32 * d) φ' (T ∩ ball 0 1)

namespace IsRescaling

variable {φ φ' : ℂ → ℂ} {T : Set ℂ} {d : ℝ≥0} {u g : ℂ → E}

/-- The derivative of `u ∘ φ` is that of `u` after multiplication by the derivative of `φ`. -/
private theorem hasFDerivAt_comp (h : IsRescaling φ φ' T d) (hu : ContDiffOn ℝ 1 u (ball 0 1))
    {z : ℂ} (hz : z ∈ T ∩ ball 0 1) :
    HasFDerivAt (u ∘ φ) (fderiv ℝ u (φ z) ∘L (φ' z • (1 : ℂ →L[ℝ] ℂ))) z :=
  ((hu.contDiffAt (isOpen_ball.mem_nhds (h.mapsTo hz))).differentiableAt
    one_ne_zero).hasFDerivAt.comp z (h.hasDerivAt z hz).complexToReal_fderiv

private theorem norm_smul_one (a : ℂ) : ‖a • (1 : ℂ →L[ℝ] ℂ)‖ = ‖a‖ := by
  rw [norm_smul, norm_one, mul_one]

private theorem norm_fderiv_comp (h : IsRescaling φ φ' T d) (hu : ContDiffOn ℝ 1 u (ball 0 1))
    {z : ℂ} (hz : z ∈ T ∩ ball 0 1) :
    ‖fderiv ℝ (u ∘ φ) z‖ = ‖φ' z‖ * ‖fderiv ℝ u (φ z)‖ := by
  have h1 : φ' z • (1 : ℂ →L[ℝ] ℂ) =
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (φ' z)).restrictScalars ℝ) := by
    ext w
    simp [mul_comm]
  rw [(h.hasFDerivAt_comp hu hz).fderiv, h1,
    ContinuousLinearMap.norm_comp_restrictScalars_smulRight_one, mul_comm]

/-- **The energy does not increase under rescaling.** -/
private theorem lintegral_enorm_fderiv_comp_le (h : IsRescaling φ φ' T d)
    (hu : ContDiffOn ℝ 1 u (ball 0 1)) :
    ∫⁻ z in T ∩ ball 0 1, ‖fderiv ℝ (u ∘ φ) z‖ₑ ^ 2 ≤
      ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  have hm : MeasurableSet (T ∩ ball (0 : ℂ) 1) := (h.isOpen.inter isOpen_ball).measurableSet
  have h1 := lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun z hz ↦ (h.hasDerivAt z hz).differentiableAt) hm h.injOn fun z ↦ ‖fderiv ℝ u z‖ₑ ^ 2
  calc ∫⁻ z in T ∩ ball 0 1, ‖fderiv ℝ (u ∘ φ) z‖ₑ ^ 2
      = ∫⁻ z in T ∩ ball 0 1, ‖deriv φ z‖ₑ ^ 2 * ‖fderiv ℝ u (φ z)‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun hm fun z hz ↦ ?_
        rw [(h.hasDerivAt z hz).deriv, ← mul_pow, ← ofReal_norm, h.norm_fderiv_comp hu hz,
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ = ∫⁻ w in φ '' (T ∩ ball 0 1), ‖fderiv ℝ u w‖ₑ ^ 2 := h1.symm
    _ ≤ _ := lintegral_mono_set h.mapsTo.image_subset

private theorem contDiffOn (h : IsRescaling φ φ' T d) : ContDiffOn ℝ 1 φ (T ∩ ball 0 1) :=
  (DifferentiableOn.contDiffOn (fun z hz ↦ (h.hasDerivAt z hz).differentiableAt
    |>.differentiableWithinAt) (h.isOpen.inter isOpen_ball)).restrict_scalars ℝ

private theorem lipschitzOnWith_self (h : IsRescaling φ φ' T d) :
    LipschitzOnWith (8 * d) φ (T ∩ ball 0 1) :=
  Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (h.convex.inter (convex_ball 0 1))
    (fun z hz ↦ (h.hasDerivAt z hz).hasDerivWithinAt) h.norm_le

/-- The derivative of the rescaled map is Hölder, with some constant. -/
private theorem exists_holderOnWith_fderiv_comp (h : IsRescaling φ φ' T d) (hα1 : α ≤ 1)
    (hu : ContDiffOn ℝ 1 u (ball 0 1)) {K c : ℝ≥0}
    (hK : HolderOnWith K α (fderiv ℝ u) (ball 0 1))
    (hc : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c) :
    ∃ K, HolderOnWith K α (fderiv ℝ (u ∘ φ)) (T ∩ ball 0 1) := by
  have h1 := hK.comp_lipschitzOnWith h.lipschitzOnWith_self h.mapsTo
  have h2 : HolderOnWith (32 * d + 2 * (8 * d)) α (fun z ↦ φ' z • (1 : ℂ →L[ℝ] ℂ))
      (T ∩ ball 0 1) := by
    refine LipschitzOnWith.holderOnWith_of_norm_le (LipschitzOnWith.of_dist_le_mul
      fun z hz w hw ↦ ?_) (fun z hz ↦ ?_) hα1
    · have h3 : φ' z • (1 : ℂ →L[ℝ] ℂ) - φ' w • 1 = (φ' z - φ' w) • 1 := by
        ext v
        simp [sub_mul]
      rw [dist_eq_norm, h3, norm_smul_one, ← dist_eq_norm]
      exact h.lipschitzOnWith.dist_le_mul z hz w hw
    · rw [norm_smul_one]
      exact_mod_cast h.norm_le z hz
  exact ⟨_, ((ContinuousLinearMap.compL ℝ ℂ ℂ E).holderOnWith_comp₂ h1 h2
    (fun z hz ↦ hc _ (h.mapsTo hz))
    (fun z hz ↦ (by rw [norm_smul_one]; exact_mod_cast h.norm_le z hz :
      _ ≤ ((8 * d : ℝ≥0) : ℝ)))).congr fun z hz ↦ ((h.hasFDerivAt_comp hu hz).fderiv).symm⟩

/-- The forcing `conj φ' • (g ∘ φ)` of the rescaled map: its bound and its Lipschitz constant are of
the order of `κ`, for `d c = κ` and `c ≥ η`. -/
private theorem forcing_bounds (h : IsRescaling φ φ' T d) {L c κ η : ℝ≥0} (hη : 0 < η)
    (hc : η ≤ c) (hdc : d * c = κ) (hκ : κ ≤ 1) (hκη : κ ≤ η)
    (hg : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ κ) (hgL : LipschitzOnWith (L * (1 + c)) g (ball 0 1)) :
    (∀ z ∈ T ∩ ball 0 1, ‖(starRingEnd ℂ) (φ' z) • g (φ z)‖ ≤ (8 * κ : ℝ≥0)) ∧
      LipschitzOnWith (32 * κ + 128 * L * η⁻¹ * κ)
        (fun z ↦ (starRingEnd ℂ) (φ' z) • g (φ z)) (T ∩ ball 0 1) := by
  have hdκ : (d : ℝ) ≤ η⁻¹ * κ := by
    rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ (NNReal.coe_pos.2 hη)]
    have h1 : (d : ℝ) * c = κ := by exact_mod_cast hdc
    have h2 : (d : ℝ) * η ≤ d * c := by gcongr
    linarith
  have hd1 : (d : ℝ) ≤ 1 := hdκ.trans (by
    rw [NNReal.coe_inv, inv_mul_le_one₀ (by exact_mod_cast hη)]
    exact_mod_cast hκη)
  have hκ1 : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  constructor
  · intro z hz
    rw [norm_smul, RCLike.norm_conj]
    push_cast
    exact mul_le_mul ((h.norm_le z hz).trans (by linarith)) (hg _ (h.mapsTo hz))
      (norm_nonneg _) (by norm_num)
  · refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
    have h1 : ‖φ' z - φ' w‖ ≤ 32 * d * dist z w := by
      rw [← dist_eq_norm]
      exact_mod_cast h.lipschitzOnWith.dist_le_mul z hz w hw
    have h2 : ‖g (φ z) - g (φ w)‖ ≤ L * (1 + c) * (8 * d * dist z w) := by
      rw [← dist_eq_norm]
      refine (hgL.dist_le_mul _ (h.mapsTo hz) _ (h.mapsTo hw)).trans ?_
      push_cast
      gcongr
      exact_mod_cast h.lipschitzOnWith_self.dist_le_mul z hz w hw
    have h3 : (starRingEnd ℂ) (φ' z) • g (φ z) - (starRingEnd ℂ) (φ' w) • g (φ w) =
        (starRingEnd ℂ) (φ' z - φ' w) • g (φ z) +
          (starRingEnd ℂ) (φ' w) • (g (φ z) - g (φ w)) := by
      rw [map_sub, sub_smul, smul_sub]
      abel
    have hdc' : (d : ℝ) * c = κ := by exact_mod_cast hdc
    rw [dist_eq_norm, h3]
    calc _ ≤ 32 * d * dist z w * κ + 8 * d * (L * (1 + c) * (8 * d * dist z w)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_smul, RCLike.norm_conj]
          · exact mul_le_mul h1 (hg _ (h.mapsTo hz)) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (h.norm_le w hw) h2 (norm_nonneg _) (by positivity)
      _ = d * (32 * κ) * dist z w + d * (64 * L * (d + d * c)) * dist z w := by ring
      _ ≤ 1 * (32 * κ) * dist z w + η⁻¹ * κ * (64 * L * (1 + 1)) * dist z w := by
          rw [hdc']
          gcongr
      _ = _ := by
          push_cast
          ring

/-- The rescaled map `u ∘ φ - b` is a solution on `T ∩ D` to which the localized estimate
applies. -/
private theorem isLocalSolution (h : IsRescaling φ φ' T d) (hα1 : α ≤ 1) {L c κ η δ : ℝ≥0}
    {R : Set E} {b v₀ : E} (hη : 0 < η) (hc : η ≤ c) (hdc : d * c = κ) (hκ : κ ≤ 1) (hκη : κ ≤ η)
    (hδ : δ ≤ κ) (hu : IsDiscSolution α L δ u g) (huc : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c)
    (hdist : ∀ z ∈ T ∩ ball 0 1, dist (u (φ z) - b) v₀ ≤ 16 * κ)
    (hbd : ∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ R,
      Tendsto (fun z ↦ u (φ z) - b) (𝓝[ball 0 1] w) (𝓝 l)) :
    IsLocalSolution α R T (3 + 8 * L * η⁻¹) (16 * κ) v₀ (fun z ↦ u (φ z) - b)
      fun z ↦ (starRingEnd ℂ) (φ' z) • g (φ z) := by
  have hfd : fderiv ℝ (fun z ↦ u (φ z) - b) = fderiv ℝ (u ∘ φ) := by
    funext z
    exact fderiv_sub_const b
  obtain ⟨hgb, hgL⟩ := h.forcing_bounds hη hc hdc hκ hκη
    (fun z hz ↦ (hu.norm_le z hz).trans (by exact_mod_cast hδ)) (hu.lipschitzOnWith c huc)
  obtain ⟨K, hK⟩ := hu.holder
  constructor
  · exact (hu.contDiffOn.comp h.contDiffOn h.mapsTo).sub contDiffOn_const
  · rw [hfd]
    exact h.exists_holderOnWith_fderiv_comp hα1 hu.contDiffOn hK huc
  · exact_mod_cast hdist
  · intro z hz
    have hdc' : (d : ℝ) * c = κ := by exact_mod_cast hdc
    rw [hfd, h.norm_fderiv_comp hu.contDiffOn hz]
    calc _ ≤ 8 * (d : ℝ) * c :=
          mul_le_mul (h.norm_le z hz) (huc _ (h.mapsTo hz)) (norm_nonneg _) (by positivity)
      _ = 8 * κ := by rw [mul_assoc, hdc']
      _ ≤ _ := by push_cast; linarith [κ.coe_nonneg]
  · intro z hz
    refine (hgb z hz).trans ?_
    rw [← NNReal.coe_mul, NNReal.coe_le_coe, add_mul]
    refine le_trans ?_ le_self_add
    rw [← mul_assoc]
    gcongr
    norm_num
  · refine (hgL.holderOnWith_of_norm_le hgb hα1).mono_const (le_of_eq ?_)
    ring
  · intro z hz
    have h1 := conjWirtingerDeriv_comp_eq_conj_smul
      ((hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (h.mapsTo hz))).differentiableAt
        one_ne_zero) (h.hasDerivAt z hz)
    rw [hfd, fderiv_apply_one_add_I_smul_fderiv_apply_I, h1, ← hu.equation _ (h.mapsTo hz),
      fderiv_apply_one_add_I_smul_fderiv_apply_I, smul_apply, smul_comm]
  · exact hbd

end IsRescaling

/-- A map whose derivative is Hölder, and at some point at least `2 a`, has energy at least
`a² |B|` on a ball `B` close to that point. -/
private theorem sq_mul_volume_le_lintegral {v : ℂ → E} {S : Set ℂ} {K a : ℝ≥0} {ζ c : ℂ}
    {r r' : ℝ} (hv : HolderOnWith K α (fderiv ℝ v) S) (hζ : ζ ∈ S)
    (ha : 2 * a ≤ ‖fderiv ℝ v ζ‖) (hr : K * r ^ (α : ℝ) ≤ a) (hc : ball c r' ⊆ ball ζ r ∩ S) :
    (a : ℝ≥0∞) ^ 2 * volume (ball c r') ≤ ∫⁻ z in S, ‖fderiv ℝ v z‖ₑ ^ 2 := by
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_).trans
    (lintegral_mono_set fun z hz ↦ (hc hz).2)
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hv.dist_le hζ (hc hz).2
  have h2 : (K : ℝ) * dist ζ z ^ (α : ℝ) ≤ K * r ^ (α : ℝ) := by
    have := (mem_ball'.1 (hc hz).1).le
    gcongr
  rw [dist_eq_norm] at h1
  linarith [norm_sub_norm_le (fderiv ℝ v ζ) (fderiv ℝ v z)]

/-- The conclusion of the rescaling argument at the scale `κ`. Let `u` be a solution on `D` with
derivative bounded by `c ≥ η`, and let `φ` rescale by `κ / c`, so that the derivative of `u ∘ φ` is
bounded by a multiple of `κ`. If `u ∘ φ - b` is close to a point of `A` and has boundary values in
`R`, and the derivative of `u ∘ φ` is at least `κ / 8` at some point `ζ` of `S`, then the energy of
`u` is more than `δ`. -/
private def HasEnergyBound (α : ℝ≥0) (R A : Set E) (S T : Set ℂ) (L η κ δ : ℝ≥0) : Prop :=
  ∀ ⦃φ φ' : ℂ → ℂ⦄ ⦃d c : ℝ≥0⦄ ⦃u g : ℂ → E⦄ ⦃b v₀ : E⦄ ⦃ζ : ℂ⦄,
    IsRescaling φ φ' T d → d * c = κ → η ≤ c → IsDiscSolution α L δ u g →
    (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c) → v₀ ∈ A →
    (∀ z ∈ T ∩ ball 0 1, dist (u (φ z) - b) v₀ ≤ 16 * κ) →
    (∀ w ∈ T ∩ sphere 0 1, ∃ l ∈ R, Tendsto (fun z ↦ u (φ z) - b) (𝓝[ball 0 1] w) (𝓝 l)) →
    ζ ∈ S ∩ ball 0 1 → κ / 8 ≤ ‖φ' ζ‖ * ‖fderiv ℝ u (φ ζ)‖ →
    (∀ r ∈ Ioc (0 : ℝ) (1 / 2), ∃ c₀, ball c₀ (r / 4) ⊆ ball ζ r ∩ (S ∩ ball 0 1)) →
    (δ : ℝ≥0∞) < ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ₑ ^ 2

/-- **A disc with large derivative has energy bounded below.** The energy bound holds at every small
scale `κ`, for a `δ` that depends only on `κ`, on `η` and on the Lipschitz constant `L`. -/
private theorem HasLocalEstimate.exists_hasEnergyBound {R A : Set E} (h : HasLocalEstimate α R A)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {S T : Set ℂ} (hS : IsCompact S) (hT : IsOpen T)
    (hTc : Convex ℝ T) (hST : S ⊆ T) (L : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ κ₀ : ℝ≥0, 0 < κ₀ ∧ κ₀ ≤ η ∧ ∀ κ : ℝ≥0, 0 < κ → κ ≤ κ₀ → ∃ δ : ℝ≥0, 0 < δ ∧
      HasEnergyBound α R A S T L η κ δ := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨C, hC⟩ := h hS hT hTc hST (3 + 8 * L * η⁻¹)
  refine ⟨min 1 (min η (ρ / 16)), by positivity, (min_le_right _ _).trans (min_le_left _ _),
    fun κ hκ hκ₀ ↦ ?_⟩
  have hκ1 : κ ≤ 1 := hκ₀.trans (min_le_left _ _)
  have hκη : κ ≤ η := hκ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκρ : 16 * κ ≤ ρ := by
    have : κ ≤ ρ / 16 := hκ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num)).1 this
  -- A radius at which the Hölder bound costs at most half of the derivative.
  obtain ⟨r, hr, hr2⟩ : ∃ r ∈ Ioc (0 : ℝ) (1 / 2),
      ((C * (16 * κ) : ℝ≥0) : ℝ) * r ^ (α : ℝ) ≤ (κ / 16 : ℝ≥0) := by
    have hlim : Tendsto (fun r : ℝ ↦ ((C * (16 * κ) : ℝ≥0) : ℝ) * r ^ (α : ℝ)) (𝓝[>] 0)
        (𝓝 0) := by
      have := ((Real.continuous_rpow_const (q := α) α.coe_nonneg).const_mul
        ((C * (16 * κ) : ℝ≥0) : ℝ)).tendsto 0
      rw [Real.zero_rpow (by exact_mod_cast hα0.ne'), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := hlim.eventually_le_const (show (0 : ℝ) < (κ / 16 : ℝ≥0) by positivity)
    have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) (1 / 2) := Ioc_mem_nhdsGT (by norm_num)
    exact (h2.and h1).exists
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (show (0 : ℝ≥0∞) < ((κ / 16 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (ball (0 : ℂ) (r / 4)) from
      ENNReal.mul_pos (by positivity) (measure_ball_pos _ _ (by linarith [hr.1])).ne')
  refine ⟨min κ δ, lt_min hκ (by exact_mod_cast hδ0), ?_⟩
  intro φ φ' d c u g b v₀ ζ hφ hdc hc hu huc hv₀ hdist hbd hζ hbig hfat
  have hsol := hC hκρ hv₀ (hφ.isLocalSolution hα1 hη hc hdc hκ1 hκη (min_le_left _ _) hu huc
    hdist hbd)
  have hfd : fderiv ℝ (fun z ↦ u (φ z) - b) = fderiv ℝ (u ∘ φ) := by
    funext z
    exact fderiv_sub_const b
  rw [hfd] at hsol
  obtain ⟨c₀, hc₀⟩ := hfat r hr
  have hsub : S ∩ ball 0 1 ⊆ T ∩ ball 0 1 := inter_subset_inter_left _ hST
  calc ((min κ δ : ℝ≥0) : ℝ≥0∞) ≤ δ := by exact_mod_cast min_le_right κ δ
    _ < ((κ / 16 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (ball (0 : ℂ) (r / 4)) := hδ
    _ = ((κ / 16 : ℝ≥0) : ℝ≥0∞) ^ 2 * volume (ball c₀ (r / 4)) := by
        rw [Measure.addHaar_ball_center _ c₀]
    _ ≤ ∫⁻ z in S ∩ ball 0 1, ‖fderiv ℝ (u ∘ φ) z‖ₑ ^ 2 := by
        refine sq_mul_volume_le_lintegral hsol hζ ?_ hr2 hc₀
        rw [hφ.norm_fderiv_comp hu.contDiffOn (hsub hζ)]
        refine le_trans (le_of_eq ?_) hbig
        push_cast
        ring
    _ ≤ ∫⁻ z in T ∩ ball 0 1, ‖fderiv ℝ (u ∘ φ) z‖ₑ ^ 2 := lintegral_mono_set hsub
    _ ≤ _ := hφ.lintegral_enorm_fderiv_comp_le hu.contDiffOn

/-! ### The two rescalings -/

/-- Rescaling at a point `z₀` whose distance to the circle is more than `d`: an affine map. -/
private theorem isRescaling_affine {z₀ : ℂ} {d : ℝ≥0} (hd : 0 < d) (hz₀ : ‖z₀‖ + d ≤ 1) :
    IsRescaling (fun z ↦ z₀ + d * z) (fun _ ↦ d) (ball 0 (3 / 4)) d where
  isOpen := isOpen_ball
  convex := convex_ball _ _
  hasDerivAt z _ := by simpa using ((hasDerivAt_id z).const_mul (d : ℂ)).const_add z₀
  mapsTo z hz := by
    rw [mem_ball_zero_iff]
    have h1 : ‖(d : ℂ) * z‖ < d := by
      rw [norm_mul, Complex.norm_of_nonneg d.coe_nonneg]
      exact mul_lt_of_lt_one_right (by exact_mod_cast hd) (mem_ball_zero_iff.1 hz.2)
    linarith [norm_add_le z₀ (d * z)]
  injOn z _ w _ h := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simpa [hd'] using h
  norm_le z _ := by
    rw [Complex.norm_of_nonneg d.coe_nonneg]
    linarith [d.coe_nonneg]
  lipschitzOnWith := (LipschitzWith.const _).lipschitzOnWith.weaken zero_le

/-- The disc automorphism `z ↦ (z + τ) / (1 + τ z)`, `0 ≤ τ < 1`, which moves the points of `D` far
from `-1` towards `1`: the Blaschke factor with zero `-τ`. -/
private def moveToOne (τ : ℝ) (z : ℂ) : ℂ := (z + τ) / (1 + τ * z)

/-- The part of the plane in which the rescaling `moveToOne` is controlled. -/
private def rightPart : Set ℂ := {z | -(1 / 2) < z.re}

section MoveToOne

variable {τ : ℝ} {z w : ℂ}

private theorem half_le_norm_one_add (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart) :
    1 / 2 ≤ ‖1 + τ * z‖ := by
  refine le_trans ?_ (re_le_norm _)
  have h1 : -(1 / 2) < z.re := hz
  simp only [add_re, one_re, re_ofReal_mul]
  nlinarith

private theorem one_add_ne_zero (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart) :
    1 + τ * z ≠ 0 :=
  norm_pos_iff.1 (by linarith [half_le_norm_one_add hτ0 hτ1 hz])

private theorem moveToOne_eq_blaschkeFactor (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    moveToOne τ z = blaschkeFactor (-τ) z := by
  rw [blaschkeFactor_of_norm_lt_one (by simpa [abs_of_nonneg hτ0] using hτ1)]
  simp [moveToOne]

private theorem hasDerivAt_moveToOne (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart) :
    HasDerivAt (moveToOne τ) ((1 - τ ^ 2) / (1 + τ * z) ^ 2) z := by
  have h := hasDerivAt_unitDiscMoebiusFormula (-τ) z (by simpa using one_add_ne_zero hτ0 hτ1 hz)
  have hf : moveToOne τ = fun z : ℂ ↦ (z + τ) / (1 + τ * z) := funext fun _ ↦ rfl
  rw [hf]
  simpa [sq] using h

private theorem norm_deriv_moveToOne (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖((1 - τ ^ 2) / (1 + τ * z) ^ 2 : ℂ)‖ = (1 - τ ^ 2) / ‖1 + τ * z‖ ^ 2 := by
  rw [norm_div, norm_pow]
  congr 1
  rw [show (1 - τ ^ 2 : ℂ) = ((1 - τ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith)]

private theorem norm_deriv_moveToOne_le (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart) :
    ‖((1 - τ ^ 2) / (1 + τ * z) ^ 2 : ℂ)‖ ≤ 8 * (1 - τ) := by
  have h1 := half_le_norm_one_add hτ0 hτ1 hz
  rw [norm_deriv_moveToOne hτ0 hτ1, div_le_iff₀ (by positivity)]
  have h2 : 1 / 4 ≤ ‖1 + τ * z‖ ^ 2 := by nlinarith
  nlinarith

private theorem le_norm_deriv_moveToOne (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart)
    (hz1 : ‖z‖ ≤ 1) : (1 - τ) / 4 ≤ ‖((1 - τ ^ 2) / (1 + τ * z) ^ 2 : ℂ)‖ := by
  have h1 := half_le_norm_one_add hτ0 hτ1 hz
  have h2 : ‖1 + τ * z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hτ0]
    nlinarith [norm_nonneg z]
  rw [norm_deriv_moveToOne hτ0 hτ1, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : ‖1 + τ * z‖ ^ 2 ≤ 4 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hτ1) hτ0]

private theorem hasDerivAt_deriv_moveToOne (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hz : z ∈ rightPart) :
    HasDerivAt (fun z : ℂ ↦ ((1 - τ ^ 2) / (1 + τ * z) ^ 2 : ℂ))
      (-(2 * τ) * ((1 - τ ^ 2) / (1 + τ * z) ^ 2) / (1 + τ * z)) z := by
  have h0 := one_add_ne_zero hτ0 hτ1 hz
  have h2 : HasDerivAt (fun z : ℂ ↦ 1 + τ * z) τ z := by
    simpa using ((hasDerivAt_id z).const_mul (τ : ℂ)).const_add 1
  refine ((hasDerivAt_const z (1 - τ ^ 2 : ℂ)).div (h2.pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem convex_rightPart : Convex ℝ rightPart :=
  convex_halfSpace_re_gt _

private theorem isOpen_rightPart : IsOpen rightPart :=
  isOpen_lt continuous_const continuous_re

/-- Rescaling at a point close to the circle, by a disc automorphism that moves the point `e` of
the circle to `1`. -/
private theorem isRescaling_moveToOne {e : ℂ} (he : ‖e‖ = 1) {d : ℝ≥0} (hd : 0 < d) (hτ0 : 0 ≤ τ)
    (hτ : τ + d = 1) :
    IsRescaling (fun z ↦ e * moveToOne τ z)
      (fun z ↦ e * ((1 - τ ^ 2) / (1 + τ * z) ^ 2)) rightPart d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hτ1 : τ < 1 := by linarith
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
  refine ⟨isOpen_rightPart, convex_rightPart,
    fun z hz ↦ (hasDerivAt_moveToOne hτ0 hτ1.le hz.1).const_mul e, fun z hz ↦ ?_, ?_,
    fun z hz ↦ ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, he, one_mul, moveToOne_eq_blaschkeFactor hτ0 hτ1]
    exact norm_blaschkeFactor_lt_one (by simpa [abs_of_nonneg hτ0] using hτ1)
      (mem_ball_zero_iff.1 hz.2)
  · intro z hz w hw h
    have h1 := mul_left_cancel₀ he0 h
    rw [moveToOne, moveToOne, div_eq_div_iff (one_add_ne_zero hτ0 hτ1.le hz.1)
      (one_add_ne_zero hτ0 hτ1.le hw.1)] at h1
    have h2 : ((1 - τ ^ 2 : ℝ) : ℂ) * (z - w) = 0 := by
      push_cast
      linear_combination h1
    refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ?_)
    exact_mod_cast (by nlinarith : (1 - τ ^ 2 : ℝ) ≠ 0)
  · rw [norm_mul, he, one_mul]
    exact (norm_deriv_moveToOne_le hτ0 hτ1.le hz.1).trans_eq (by rw [← hτ]; ring)
  · refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (convex_rightPart.inter (convex_ball 0 1))
      (fun z hz ↦ ((hasDerivAt_deriv_moveToOne hτ0 hτ1.le hz.1).const_mul e).hasDerivWithinAt)
      fun z hz ↦ ?_
    have h1 := half_le_norm_one_add hτ0 hτ1.le hz.1
    have h2 := norm_deriv_moveToOne_le hτ0 hτ1.le hz.1
    rw [← NNReal.coe_le_coe, coe_nnNorm, norm_mul, he, one_mul, norm_div, norm_mul, norm_neg,
      norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hτ0, div_le_iff₀ (by linarith)]
    push_cast
    calc 2 * τ * _ ≤ 2 * 1 * (8 * (1 - τ)) := by gcongr
      _ = 32 * d * (1 / 2) := by rw [← hτ]; ring
      _ ≤ _ := by gcongr

/-- The rescaling is continuous up to the part of the circle that it controls, and maps it to the
circle. -/
private theorem tendsto_moveToOne {e w : ℂ} (he : ‖e‖ = 1) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hw : w ∈ rightPart ∩ sphere 0 1) :
    Tendsto (fun z ↦ e * moveToOne τ z) (𝓝[ball 0 1] w) (𝓝[ball 0 1] (e * moveToOne τ w)) ∧
      e * moveToOne τ w ∈ sphere (0 : ℂ) 1 := by
  have hn : ‖(-τ : ℂ)‖ < 1 := by simpa [abs_of_nonneg hτ0] using hτ1
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((hasDerivAt_moveToOne hτ0 hτ1.le hw.1).const_mul e).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mem_ball_zero_iff, norm_mul, he, one_mul, moveToOne_eq_blaschkeFactor hτ0 hτ1]
      exact norm_blaschkeFactor_lt_one hn (mem_ball_zero_iff.1 hz)
  · rw [mem_sphere_zero_iff_norm, norm_mul, he, one_mul, moveToOne_eq_blaschkeFactor hτ0 hτ1]
    exact norm_blaschkeFactor_eq_one hn.le (mem_sphere_zero_iff_norm.1 hw.2)

private theorem norm_moveToOne_sub_one_le (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hz : z ∈ rightPart ∩ ball 0 1) : ‖moveToOne τ z - 1‖ ≤ 4 * (1 - τ) := by
  have h0 := one_add_ne_zero hτ0 hτ1 hz.1
  have h1 := half_le_norm_one_add hτ0 hτ1 hz.1
  have h2 : moveToOne τ z - 1 = ((1 - τ : ℝ) : ℂ) * (z - 1) / (1 + τ * z) := by
    rw [moveToOne, div_sub_one h0]
    push_cast
    ring
  have h3 : ‖z - 1‖ ≤ 2 := by
    have := mem_ball_zero_iff.1 hz.2
    linarith [norm_sub_le z 1, norm_one (α := ℂ)]
  rw [h2, norm_div, norm_mul, Complex.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
  calc (1 - τ) * ‖z - 1‖ ≤ (1 - τ) * 2 := by gcongr
    _ = 4 * (1 - τ) * (1 / 2) := by ring
    _ ≤ _ := by gcongr

/-- The preimage under `moveToOne τ` of a point `s ≥ τ` of `[0, 1)` is a point of `[0, 1)`. -/
private theorem exists_moveToOne_eq {s : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hs : τ ≤ s)
    (hs1 : s < 1) : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ moveToOne τ t = s := by
  have h1 : 0 < 1 - τ * s := by nlinarith
  refine ⟨(s - τ) / (1 - τ * s), div_nonneg (by linarith) h1.le,
    (div_lt_one h1).2 (by nlinarith), ?_⟩
  have h2 : (1 - τ * s : ℝ) ≠ 0 := h1.ne'
  have h4 : (1 - s * τ : ℝ) ≠ 0 := by rwa [mul_comm]
  have h3 : (1 + τ * ((s - τ) / (1 - τ * s)) : ℝ) ≠ 0 := by
    have : 0 ≤ (s - τ) / (1 - τ * s) := div_nonneg (by linarith) h1.le
    positivity
  rw [moveToOne]
  norm_cast
  rw [div_eq_iff h3]
  field_simp
  ring

/-- Near a point of `[0, 1)`, the right half of the disc contains balls of comparable size. -/
private theorem exists_ball_subset_right {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) : ∃ c₀ : ℂ, ball c₀ (r / 4) ⊆
      ball (t : ℂ) r ∩ ((closedBall 0 1 ∩ {z | 0 ≤ z.re}) ∩ ball 0 1) := by
  refine ⟨((1 - r / 2) * t + r / 4 : ℝ), fun z hz ↦ ?_⟩
  set c : ℝ := (1 - r / 2) * t + r / 4 with hc
  have hz' := mem_ball_iff_norm.1 hz
  have h1 : ‖z‖ < 1 := by
    have h2 := norm_add_le (z - c) c
    rw [sub_add_cancel, Complex.norm_of_nonneg (by nlinarith)] at h2
    nlinarith
  refine ⟨mem_ball_iff_norm.2 ?_, ⟨mem_closedBall_zero_iff.2 h1.le, ?_⟩,
    mem_ball_zero_iff.2 h1⟩
  · have h2 := norm_sub_le_norm_sub_add_norm_sub z (c : ℂ) t
    have h3 : ‖(c : ℂ) - t‖ ≤ r / 4 := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le, hc]
      constructor <;> nlinarith
    linarith
  · have h2 := (abs_le.1 (abs_re_le_norm (z - c))).1
    rw [sub_re, ofReal_re] at h2
    rw [mem_ofPred_eq]
    nlinarith

end MoveToOne

/-! ### Small energy excludes concentration -/

private theorem IsDiscSolution.mono {L : ℝ≥0} {δ δ' : ℝ} {u g : ℂ → E}
    (hu : IsDiscSolution α L δ u g) (hδ : δ ≤ δ') : IsDiscSolution α L δ' u g :=
  { hu with norm_le := fun z hz ↦ (hu.norm_le z hz).trans hδ }

private theorem IsDiscSolution.lipschitzOnWith_self {L c : ℝ≥0} {δ : ℝ} {u g : ℂ → E}
    (hu : IsDiscSolution α L δ u g) (huc : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c) :
    LipschitzOnWith c u (ball 0 1) :=
  Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun _ hz ↦ (hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero)
    huc (convex_ball _ _)

/-- Rescaling where the derivative is almost maximal, at a point away from the circle. -/
private theorem HasEnergyBound.lt_lintegral_of_norm_add_le {L η κ δ c d : ℝ≥0}
    (h : HasEnergyBound α ({0} : Set E) {0} (closedBall 0 (1 / 2)) (ball 0 (3 / 4)) L η κ δ)
    {u g : ℂ → E} (hd : 0 < d) (hdc : d * c = κ) (hc : η ≤ c) (hu : IsDiscSolution α L δ u g)
    (huc : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c) {z₀ : ℂ} (hz₀ : ‖z₀‖ + d ≤ 1)
    (hbig : c / 2 ≤ ‖fderiv ℝ u z₀‖) :
    (δ : ℝ≥0∞) < ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  have hφ := isRescaling_affine hd hz₀
  have hdc' : (d : ℝ) * c = κ := by exact_mod_cast hdc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine h (b := u z₀) (ζ := 0) hφ hdc hc hu huc rfl (fun z hz ↦ ?_) (fun w hw ↦ ?_)
    ⟨by simp, by simp⟩ ?_ fun r hr ↦ ⟨0, fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · have h1 := (hu.lipschitzOnWith_self huc).dist_le_mul _ (hφ.mapsTo hz) z₀
      (mem_ball_zero_iff.2 (by linarith))
    have h2 : dist (z₀ + d * z) z₀ ≤ d := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg d.coe_nonneg]
      exact mul_le_of_le_one_right d.coe_nonneg (mem_ball_zero_iff.1 hz.2).le
    rw [dist_zero_right, ← dist_eq_norm]
    calc _ ≤ c * dist (z₀ + d * z) z₀ := h1
      _ ≤ c * d := by gcongr
      _ = κ := by rw [mul_comm, hdc']
      _ ≤ _ := by linarith [κ.coe_nonneg]
  · have h1 := mem_ball_zero_iff.1 hw.1
    rw [mem_sphere_zero_iff_norm.1 hw.2] at h1
    norm_num at h1
  · rw [mul_zero, add_zero, Complex.norm_of_nonneg d.coe_nonneg, ← hdc']
    calc (d : ℝ) * c / 8 ≤ d * (c / 2) := by linarith [mul_nonneg d.coe_nonneg c.coe_nonneg]
      _ ≤ _ := by gcongr
  · exact ball_subset_ball (by linarith [hr.1]) hz
  · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr.2])) hz
  · exact ball_subset_ball (by linarith [hr.2]) hz

/-- Rescaling where the derivative is almost maximal, at a point close to the circle. -/
private theorem HasEnergyBound.lt_lintegral_of_lt_norm_add {R : Set E} {L η κ δ c d : ℝ≥0}
    (h : HasEnergyBound α R R (closedBall 0 1 ∩ {z | 0 ≤ z.re}) rightPart L η κ δ)
    {u g : ℂ → E} (hd : 0 < d) (hd1 : d ≤ 1) (hdc : d * c = κ) (hc : η ≤ c)
    (hu : IsDiscSolution α L δ u g) (huc : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ c)
    (hbd : ∀ w ∈ sphere (0 : ℂ) 1, ∃ l ∈ R, Tendsto u (𝓝[ball 0 1] w) (𝓝 l)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball 0 1) (hz₀d : 1 < ‖z₀‖ + d) (hbig : c / 2 ≤ ‖fderiv ℝ u z₀‖) :
    (δ : ℝ≥0∞) < ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ₑ ^ 2 := by
  have hdc' : (d : ℝ) * c = κ := by exact_mod_cast hdc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1' : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
  have hτ0 : (0 : ℝ) ≤ 1 - d := by linarith
  have hτ1 : (1 - d : ℝ) < 1 := by linarith
  have hn : ‖z₀‖ ≠ 0 := by linarith
  have hnc : (‖z₀‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  -- Rotate `z₀` to the positive real axis.
  set e : ℂ := z₀ / ‖z₀‖ with hedef
  have he : ‖e‖ = 1 := by rw [hedef, norm_div, norm_real, norm_norm, div_self hn]
  obtain ⟨t, ht0, ht1, ht⟩ := exists_moveToOne_eq hτ0 hτ1 (by linarith : (1 - d : ℝ) ≤ ‖z₀‖)
    (mem_ball_zero_iff.1 hz₀)
  have hφt : e * moveToOne (1 - d) t = z₀ := by rw [ht, hedef, div_mul_cancel₀ _ hnc]
  have hφ := isRescaling_moveToOne he hd hτ0 (by ring)
  have htS : (t : ℂ) ∈ (closedBall 0 1 ∩ {z | 0 ≤ z.re}) ∩ ball 0 1 := by
    have : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ht0]
    exact ⟨⟨mem_closedBall_zero_iff.2 this.le, by simpa using ht0⟩, mem_ball_zero_iff.2 this⟩
  have htr : (t : ℂ) ∈ rightPart := by
    simp only [rightPart, mem_ofPred_eq, ofReal_re]
    linarith
  obtain ⟨v₀, hv₀, hlim⟩ := hbd e (mem_sphere_zero_iff_norm.2 he)
  refine h (b := 0) hφ hdc hc hu huc hv₀ (fun z hz ↦ ?_) (fun w hw ↦ ?_) htS ?_
    fun r hr ↦ exists_ball_subset_right ht0 ht1 hr.1 hr.2
  · have : (𝓝[ball (0 : ℂ) 1] e).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (closure_ball (0 : ℂ) one_ne_zero ▸ mem_closedBall_zero_iff.2 he.le)
    set x : ℂ := e * moveToOne (1 - d) z
    have h1 : dist (u x) v₀ ≤ c * dist x e := by
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlim)
        ((tendsto_const_nhds.dist (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul _) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hu.lipschitzOnWith_self huc).dist_le_mul _ (hφ.mapsTo hz) w hw
    have h2 : dist x e ≤ 4 * d := by
      rw [dist_eq_norm, show x - e = e * (moveToOne (1 - d) z - 1) by ring, norm_mul, he, one_mul]
      exact (norm_moveToOne_sub_one_le hτ0 hτ1.le hz).trans_eq (by ring)
    rw [sub_zero]
    calc _ ≤ (c : ℝ) * (4 * d) := h1.trans (by gcongr)
      _ = 4 * κ := by rw [← hdc']; ring
      _ ≤ _ := by linarith [κ.coe_nonneg]
  · obtain ⟨h1, h2⟩ := tendsto_moveToOne he hτ0 hτ1 hw
    obtain ⟨l, hl, hul⟩ := hbd _ h2
    exact ⟨l, hl, by simpa [Function.comp_def] using hul.comp h1⟩
  · rw [hφt, norm_mul, he, one_mul, ← hdc']
    have h1 := le_norm_deriv_moveToOne hτ0 hτ1.le htr (mem_closedBall_zero_iff.1 htS.1.1)
    calc (d : ℝ) * c / 8 = (1 - (1 - d)) / 4 * (c / 2) := by ring
      _ ≤ _ := by gcongr

/-- **No concentration.** For a disc of small energy with small forcing, whose boundary values lie
in a set `R` along which the localized estimate holds, the derivative is uniformly small. -/
private theorem exists_forall_norm_fderiv_le {R : Set E} (hb : HasLocalEstimate α R R)
    (hi : HasLocalEstimate α ({0} : Set E) {0}) (hα0 : 0 < α) (hα1 : α ≤ 1) (L : ℝ≥0) {η : ℝ≥0}
    (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃u g : ℂ → E⦄, IsDiscSolution α L δ u g →
      (∀ w ∈ sphere (0 : ℂ) 1, ∃ l ∈ R, Tendsto u (𝓝[ball 0 1] w) (𝓝 l)) →
      ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ₑ ^ 2 ≤ δ →
      ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ η := by
  obtain ⟨κ₁, hκ₁, hκη, h₁⟩ := hb.exists_hasEnergyBound hα0 hα1
    ((isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const continuous_re))
    isOpen_rightPart convex_rightPart
    (fun z hz ↦ (by norm_num : -(1 / 2 : ℝ) < 0).trans_le hz.2) L hη
  obtain ⟨κ₂, hκ₂, -, h₂⟩ := hi.exists_hasEnergyBound hα0 hα1 (isCompact_closedBall (0 : ℂ) (1 / 2))
    (isOpen_ball (x := 0) (ε := 3 / 4)) (convex_ball _ _)
    (closedBall_subset_ball (by norm_num)) L hη
  have hκ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ _ hκ (min_le_left _ _)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ _ hκ (min_le_right _ _)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u g hu hbd hE z hz ↦ ?_⟩
  by_contra! hcon
  -- The supremum `c > η` of the derivative, and a point at which more than half of it is attained.
  obtain ⟨K, hK⟩ := hu.holder
  obtain ⟨B, hB⟩ := (hK.isBounded_image isBounded_ball).exists_norm_le
  set s : Set ℝ := (fun z ↦ ‖fderiv ℝ u z‖) '' ball 0 1
  have hs : BddAbove s := ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact hB _ (mem_image_of_mem _ hw)⟩
  have hηs : (η : ℝ) < sSup s := hcon.trans_le (le_csSup hs (mem_image_of_mem _ hz))
  obtain ⟨c, hcs⟩ : ∃ c : ℝ≥0, (c : ℝ) = sSup s := ⟨⟨sSup s, η.coe_nonneg.trans hηs.le⟩, rfl⟩
  have hc : η ≤ c := by
    rw [← NNReal.coe_le_coe, hcs]
    exact hηs.le
  have hc0 : 0 < c := hη.trans_le hc
  have huc (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ‖fderiv ℝ u w‖ ≤ c := by
    rw [hcs]
    exact le_csSup hs (mem_image_of_mem _ hw)
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hbig⟩ := exists_lt_of_lt_csSup ⟨_, mem_image_of_mem _ hz⟩
    (show (c / 2 : ℝ) < sSup s by rw [← hcs]; exact half_lt_self (by exact_mod_cast hc0))
  set d : ℝ≥0 := min κ₁ κ₂ / c
  have hd : 0 < d := by positivity
  have hdc : d * c = min κ₁ κ₂ := div_mul_cancel₀ _ hc0.ne'
  have hd1 : d ≤ 1 := div_le_one_of_le₀ ((min_le_left _ _).trans (hκη.trans hc)) zero_le
  rcases le_or_gt (‖z₀‖ + d) 1 with h | h
  · exact (h₂.lt_lintegral_of_norm_add_le hd hdc hc
      (hu.mono (by exact_mod_cast min_le_right δ₁ δ₂)) huc h hbig.le).not_ge
      (hE.trans (by exact_mod_cast min_le_right δ₁ δ₂))
  · exact (h₁.lt_lintegral_of_lt_norm_add hd hd1 hdc hc
      (hu.mono (by exact_mod_cast min_le_left δ₁ δ₂)) huc hbd hz₀ h hbig.le).not_ge
      (hE.trans (by exact_mod_cast min_le_left δ₁ δ₂))

/-! ### Forced discs of small energy -/

omit [NormedSpace ℂ E] in
/-- A small bound makes the Hölder constant of a Lipschitz function small. -/
private theorem exists_holderOnWith_of_lipschitzOnWith (hα1 : α < 1) (L : ℝ≥0) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃g : ℂ → E⦄ ⦃s : Set ℂ⦄, LipschitzOnWith L g s → (∀ z ∈ s, ‖g z‖ ≤ δ) →
      HolderOnWith ε α g s := by
  have h1 : Tendsto (fun r : ℝ≥0 ↦ L * r ^ (1 - α : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hpos : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα1)
    have h := ((NNReal.continuous_rpow_const hpos.le).const_mul L).tendsto 0
    rw [NNReal.zero_rpow hpos.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr0⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  refine ⟨ε / 4 * r ^ (α : ℝ), by positivity, fun g s hg hb ↦ ?_⟩
  refine (hg.holderOnWith.of_le_of_norm_le hb hα1.le hr0).mono_const ?_
  have h2 : 2 * (ε / 4 * r ^ (α : ℝ)) * r ^ (-(α : ℝ)) = ε / 2 := by
    rw [mul_assoc, mul_assoc, ← NNReal.rpow_add hr0.ne', add_neg_cancel, NNReal.rpow_zero]
    ring
  rw [h2]
  calc _ ≤ ε / 2 + ε / 2 := by gcongr; exact_mod_cast hr.le
    _ = ε := add_halves ε

private theorem tendsto_extend_of_mem_sphere [CompleteSpace E]
    (u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    Tendsto u.extend (𝓝[ball 0 1] w) (𝓝 (u.closureExtend w)) := by
  rw [← coe_unitBallOpens]
  exact tendsto_closureExtend (k := 0) (convex_unitBallOpens ℂ) u
    (closure_unitBallOpens ℂ ▸ sphere_subset_closedBall hw)

private theorem IsForcedDisc.isDiscSolution {ι : N → E} {G : ℂ × E → E} {L : ℝ≥0} {δ : ℝ}
    {K : Set E} {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} (hu : IsForcedDisc ι G u)
    (hG : LipschitzOnWith L G (ball 0 1 ×ˢ K)) (hGb : ∀ x ∈ ball (0 : ℂ) 1 ×ˢ K, ‖G x‖ ≤ δ)
    (huK : ∀ z, u z ∈ K) : IsDiscSolution α L δ u.extend fun z ↦ G (z, u.extend z) := by
  have hmem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : u.extend z ∈ K := by
    rw [extend_apply_of_mem _ (mem_unitBallOpens_iff_mem_ball.2 hz)]
    exact huK _
  have hC : ContDiffOn ℝ 1 u.extend (ball 0 1) := by
    rw [← coe_unitBallOpens]
    exact_mod_cast u.contDiffOn_extend
  have hH := holderOnWith_iteratedFDeriv_one_iff.1 u.holderOnWith_iteratedFDeriv_extend
  rw [coe_unitBallOpens] at hH
  refine ⟨hC, ⟨_, hH⟩, fun z hz ↦ ?_, fun z hz ↦ hGb _ ⟨hz, hmem hz⟩, fun c hc ↦ ?_⟩
  · have h := hu.equation ⟨z, mem_unitBallOpens_iff_mem_ball.2 hz⟩
    rwa [← u.extend_apply] at h
  · have h1 : LipschitzOnWith c u.extend (ball 0 1) :=
      Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z hz ↦
        (hC.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero) hc
        (convex_ball _ _)
    refine (hG.comp (LipschitzWith.id.lipschitzOnWith.prodMk h1) fun z hz ↦
      ⟨hz, hmem hz⟩).weaken ?_
    gcongr
    exact max_le le_self_add le_add_self

/-- A disc with small derivative is a solution on all of `D` to which the localized estimate
applies. -/
private theorem IsDiscSolution.isLocalSolution {R : Set E} {L η : ℝ≥0} {δ : ℝ} {u g : ℂ → E}
    {v₀ : E} (hu : IsDiscSolution α L δ u g) (hδ : δ ≤ 2 * η)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ η)
    (hg : HolderOnWith (2 * η) α g (ball 0 1)) (hv₀ : Tendsto u (𝓝[ball 0 1] 1) (𝓝 v₀))
    (hbd : ∀ w ∈ sphere (0 : ℂ) 1, ∃ l ∈ R, Tendsto u (𝓝[ball 0 1] w) (𝓝 l)) :
    IsLocalSolution α R univ 1 (2 * η) v₀ u g := by
  constructor <;> simp only [univ_inter, one_mul, NNReal.coe_one]
  · exact hu.contDiffOn
  · exact hu.holder
  · intro z hz
    have : (𝓝[ball (0 : ℂ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (closure_ball (0 : ℂ) one_ne_zero ▸ mem_closedBall_zero_iff.2 norm_one.le)
    refine le_of_tendsto (tendsto_const_nhds.dist hv₀) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    refine ((hu.lipschitzOnWith_self hd).dist_le_mul z hz w hw).trans ?_
    have h1 : dist z w ≤ 2 := by
      linarith [dist_triangle_right z w 0, mem_ball.1 hz, mem_ball.1 hw]
    push_cast
    nlinarith [η.coe_nonneg]
  · intro z hz
    push_cast
    linarith [hd z hz, η.coe_nonneg]
  · intro z hz
    push_cast
    exact (hu.norm_le z hz).trans hδ
  · exact hg
  · exact hu.equation
  · exact hbd

/-- The `C^{1,α}` distance of a disc to a constant, in terms of its derivative. -/
private theorem norm_sub_const_le {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} {v₀ : E} {A : ℝ≥0}
    (h₀ : ∀ z ∈ ball (0 : ℂ) 1, dist (u.extend z) v₀ ≤ A)
    (h₁ : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u.extend z‖ ≤ A)
    (hH : HolderOnWith A α (fderiv ℝ u.extend) (ball 0 1)) :
    ‖u - const 1 α (unitBallOpens ℂ) v₀‖ ≤ 3 * A := by
  have hfd : fderiv ℝ (fun z ↦ u.extend z - v₀) = fderiv ℝ u.extend := by
    funext z
    exact fderiv_sub_const v₀
  have h := norm_le_of_forall_norm_iteratedFDeriv_le
    (f := u - const 1 α (unitBallOpens ℂ) v₀) (g := fun z ↦ u.extend z - v₀) (N := A)
    (fun z ↦ by simp [coe_sub, u.extend_apply]) (fun i hi z ↦ ?_) ?_
  · exact h.trans_eq (by norm_num)
  · have hz := mem_unitBallOpens_iff_mem_ball.1 z.property
    interval_cases i
    · rw [_root_.norm_iteratedFDeriv_zero, ← dist_eq_norm]
      exact h₀ z hz
    · rw [_root_.norm_iteratedFDeriv_one, hfd]
      exact h₁ z hz
  · rw [holderOnWith_iteratedFDeriv_one_iff, hfd, coe_unitBallOpens]
    exact hH

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [CompactSpace N] {ι : N → E}

/-- **Forced discs of small energy are close to constant discs.** Let `N` be compact, `ι : N → E` a
totally real embedding and `0 < α < 1`. For every `L` and `ε > 0` there is `δ > 0` with the
following property. Let `u ∈ C^{1,α}(D, E)` solve `u_s + i u_t = G (z, u)` with boundary on `ι(N)`
and values in a set `K`, such that on `D × K` the forcing `G` is Lipschitz with constant `L` and
bounded by `δ`. If `∫_D |Du|² ≤ δ`, then `u` is within `ε` of the constant disc `u(1)` in the norm
of `C^{1,α}(D, E)`. -/
theorem IsTotallyRealEmbedding.exists_norm_sub_const_closureExtend_lt
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) 2
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃K : Set E⦄ ⦃G : ℂ × E → E⦄ ⦃u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E⦄,
      LipschitzOnWith L G (ball 0 1 ×ˢ K) → (∀ x ∈ ball (0 : ℂ) 1 ×ˢ K, ‖G x‖ ≤ δ) →
      IsForcedDisc ι G u → (∀ z, u z ∈ K) →
      ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u.extend z‖ₑ ^ 2 ≤ δ →
      ‖u - const 1 α (unitBallOpens ℂ) (u.closureExtend 1)‖ < ε := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨1, one_pos, fun K G u _ _ hu ↦ by
      obtain ⟨x, -⟩ := hu.boundary 1 (by simp)
      exact hN.elim x⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hest := h.hasLocalEstimate hα0 hα1
  obtain ⟨ρ, hρ, hest'⟩ := id hest
  obtain ⟨C, hC⟩ := hest' (isCompact_closedBall (0 : ℂ) 1) isOpen_univ convex_univ
    (subset_univ _) 1
  -- The bound `η` on the derivative that gives the claim.
  obtain ⟨η, hη, hηρ, hηε⟩ : ∃ η : ℝ≥0, 0 < η ∧ 2 * η ≤ ρ ∧ 3 * ((1 + C) * (2 * η)) < ε := by
    have h1 : Tendsto (fun η : ℝ≥0 ↦ 2 * η) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun η : ℝ≥0 ↦ 2 * η).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ≥0 ↦ 3 * ((1 + C) * (2 * (η : ℝ)))) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun η : ℝ≥0 ↦ 3 * ((1 + C) * (2 * (η : ℝ)))).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨η, h3, h4, h5⟩ := ((h1.eventually_le_const hρ).and
      ((h2.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin)).exists
    exact ⟨η, h5, h3, h4⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_norm_fderiv_le hest
    (hasLocalEstimate_singleton_zero h hα0 hα1) hα0 hα1.le L hη
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_holderOnWith_of_lipschitzOnWith (E := E) hα1 (L * (1 + η))
    (show 0 < 2 * η by positivity)
  refine ⟨min (min δ₁ δ₂) η, by positivity, fun K G u hG hGb hu huK hE ↦ ?_⟩
  have hsol := hu.isDiscSolution hG hGb huK
  have hbd (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) :
      ∃ l ∈ range ι, Tendsto u.extend (𝓝[ball 0 1] w) (𝓝 l) :=
    ⟨_, hu.boundary w hw, tendsto_extend_of_mem_sphere u hw⟩
  have hd := h₁ (hsol.mono (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _))) hbd
    (hE.trans (by exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)))
  have hg := h₂ (hsol.lipschitzOnWith η hd) fun z hz ↦ (hsol.norm_le z hz).trans
    (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _))
  have hloc := hsol.isLocalSolution (R := range ι) (hδ := by
    have : (min (min δ₁ δ₂) η : ℝ≥0) ≤ 2 * η := (min_le_right _ _).trans (by
      rw [two_mul]; exact le_self_add)
    exact_mod_cast this) hd hg (tendsto_extend_of_mem_sphere u (by simp)) hbd
  have hH := hC hηρ (hu.boundary 1 (by simp)) hloc
  rw [inter_eq_right.2 ball_subset_closedBall] at hH
  have hA : 2 * η ≤ (1 + C) * (2 * η) := le_mul_of_one_le_left zero_le le_self_add
  refine (norm_sub_const_le (A := (1 + C) * (2 * η)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (hH.mono_const (by gcongr; exact le_add_self))).trans_lt (by exact_mod_cast hηε)
  · exact (hloc.dist_le z ⟨mem_univ _, hz⟩).trans (by exact_mod_cast hA)
  · exact (hloc.norm_fderiv_le z ⟨mem_univ _, hz⟩).trans (by exact_mod_cast hA)

omit [FiniteDimensional ℝ E] in
/-- A forcing that is `C¹` near the points `(p₀, z, w)`, `|z| ≤ 1`, `w ∈ K`, and vanishes at them is
Lipschitz on `D × K` with one constant, and arbitrarily small, for all `p` near `p₀`. -/
private theorem exists_eventually_lipschitzOnWith_and_norm_le {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : P × ℂ × E → E} {p₀ : P} {K : Set E} (hK : IsCompact K)
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, ContDiffAt ℝ 1 G (p₀, z, w))
    (hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, G (p₀, z, w) = 0) :
    ∃ L : ℝ≥0, ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ p in 𝓝 p₀,
      LipschitzOnWith L (fun y ↦ G (p, y)) (ball 0 1 ×ˢ K) ∧
        ∀ y ∈ ball (0 : ℂ) 1 ×ˢ K, ‖G (p, y)‖ ≤ δ := by
  have hc : IsCompact (closedBall (0 : ℂ) 1 ×ˢ K) := (isCompact_closedBall 0 1).prod hK
  have hsub : ball (0 : ℂ) 1 ×ˢ K ⊆ closedBall 0 1 ×ˢ K := prod_mono_left ball_subset_closedBall
  obtain ⟨L, U, hU, hL⟩ := (isCompact_singleton (x := p₀)).prod hc
    |>.exists_mem_nhdsSet_lipschitzOnWith (f := G) (by
      rintro ⟨p, y⟩ ⟨rfl, hy⟩
      exact (hG _ hy.1 _ hy.2).exists_lipschitzOnWith)
  refine ⟨L, fun δ hδ ↦ ?_⟩
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ closedBall (0 : ℂ) 1 ×ˢ K, (p, y) ∈ U :=
    hc.eventually_forall_of_forall_eventually fun y hy ↦
      mem_nhdsSet_iff_forall.1 hU (p₀, y) ⟨rfl, hy⟩
  have h2 : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ closedBall (0 : ℂ) 1 ×ˢ K, ‖G (p, y)‖ < δ :=
    hc.eventually_forall_of_forall_eventually fun y hy ↦
      (hG _ hy.1 _ hy.2).continuousAt.norm.eventually_lt_const (by
        simpa [hG0 _ hy.1 _ hy.2] using hδ)
  filter_upwards [h1, h2] with p hp hp'
  refine ⟨fun y hy y' hy' ↦ ?_, fun y hy ↦ (hp' y (hsub hy)).le⟩
  exact (hL (hp y (hsub hy)) (hp y' (hsub hy'))).trans_eq (by simp [Prod.edist_eq])

/-- **Confinement of forced discs of small energy.** Let `N` be compact and let `ι : N → E` be a
totally real embedding. Let the forcing `G (p, z, w)` be of class `C^{n+2}` at the points
`(p₀, z, w)`, `|z| ≤ 1`, `w ∈ K`, and vanish there, for a compact neighbourhood `K` of `ι x₀`. Then
the map `U : P → C^{1,α}(D, E)` that parametrizes the forced discs with `u(1) = ι x₀` near the
constant disc `ι x₀` parametrizes *all* those of small energy: there is `δ > 0` such that for every
`p` near `p₀` the disc `U p` is a forced disc with value `ι x₀` at `1`, and it is equal to every
such forced disc `u` with values in `K` and `∫_D |Du|² ≤ δ`.

In contrast to `TauCeti.IsTotallyRealEmbedding.exists_contDiffAt_isForcedDisc_and_eq_iff`, the
uniqueness does not require `u` to be close to the constant disc in `C^{1,α}`. -/
theorem IsTotallyRealEmbedding.exists_eventually_isForcedDisc_and_forall_eq {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {n : ℕ} (hn : n ≠ 0)
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) (n + 3 : ℕ)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) {G : P × ℂ × E → E} {p₀ : P} {x₀ : N} {K : Set E}
    (hK : IsCompact K) (hx₀ : K ∈ 𝓝 (ι x₀))
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, ContDiffAt ℝ (n + 2 : ℕ) G (p₀, z, w))
    (hG0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ K, G (p₀, z, w) = 0) :
    ∃ U : P → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      U p₀ = const 1 α (unitBallOpens ℂ) (ι x₀) ∧ ContDiffAt ℝ n U p₀ ∧
      ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀,
        (IsForcedDisc ι (fun y ↦ G (p, y)) (U p) ∧ (U p).closureExtend 1 = ι x₀) ∧
        ∀ u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
          IsForcedDisc ι (fun y ↦ G (p, y)) u → u.closureExtend 1 = ι x₀ → (∀ z, u z ∈ K) →
          ∫⁻ z in ball (0 : ℂ) 1, ‖fderiv ℝ u.extend z‖ₑ ^ 2 ≤ δ → u = U p := by
  obtain ⟨U, hU0, hU, hUiff⟩ := h.exists_contDiffAt_isForcedDisc_and_eq_iff hn hα0 hα1
    (fun z hz ↦ hG z hz _ (mem_of_mem_nhds hx₀)) fun z hz ↦
      have h0 : (fun w ↦ G (p₀, z, w)) =ᶠ[𝓝 (ι x₀)] fun _ ↦ 0 :=
        mem_of_superset hx₀ (hG0 z (ball_subset_closedBall hz))
      ⟨h0.eq_of_nhds, by simp [h0.fderiv_eq]⟩
  refine ⟨U, hU0, hU, ?_⟩
  -- The chart describes all forced discs in an `ε`-ball around the constant disc.
  rw [nhds_prod_eq] at hUiff
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hUiff
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hpb
  obtain ⟨L, hL⟩ := exists_eventually_lipschitzOnWith_and_norm_le hK
    (fun z hz w hw ↦ (hG z hz w hw).of_le (by norm_cast; omega)) hG0
  obtain ⟨δ, hδ, hδu⟩ := (h.of_le (by norm_cast; omega)).exists_norm_sub_const_closureExtend_lt
    hα0 hα1 L hε
  refine ⟨δ, hδ, ?_⟩
  have hUp : ∀ᶠ p in 𝓝 p₀, pb (U p) := hU.continuousAt.eventually (hU0 ▸ hpb)
  filter_upwards [hL δ hδ, hpa, hUp] with p hp hpp hpU
  refine ⟨(hab hpp hpU).2 rfl, fun u hu hu1 huK hE ↦ (hab hpp (hεb ?_)).1 ⟨hu, hu1⟩⟩
  rw [dist_eq_norm, ← hu1]
  exact hδu hp.1 hp.2 hu huK hE

end TauCeti
