/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.FDeriv
public import TauCeti.Analysis.Holder.Product
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Inclusion
import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LowerRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas

/-!
# Covariant derivatives on Hölder sections and the connection norm

Let `M` be a smooth manifold without boundary modelled on a finite-dimensional real normed space
`E`, and `V → M` a smooth real vector bundle with finite-dimensional model fibre `F` and a finite
bundle atlas `A` (so `M` is compact). For `α ≤ 1` and an atlas whose chart images are convex, for
instance balls (`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`), a `C^{k+1}` covariant derivative
`∇` on `V` is a bounded operator

`∇ : C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`

from the Hölder space `TauCeti.HolderSection A (k + 1) α` of sections to the Hölder space
`TauCeti.HolderSection A.tangentHom k α` of `V`-valued one-forms, for every `k`
(`IsCovariantDerivativeOn.holderL`). It sends an element to the covariant derivative of its
underlying section (`IsCovariantDerivativeOn.toSection_holderL`): in chart `i` a section with
reading `sᵢ` is sent to `d sᵢ + Zᵢ sᵢ`, where `Zᵢ` is the connection form of `∇` in the frame of
chart `i` (`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`). The derivative
loses one order, `TauCeti.CkHolderSpaceOn.fderivL`, and the connection form is `C^{k+1}` on a
neighbourhood of the compact closure of the chart image, so it is a bounded coefficient in
`C^{k,α}` of the convex chart image (`ContinuousLinearMap.compCkHolderOn₂`).

**Regularity.** For an arbitrary finite bundle atlas, with no convexity assumption, a section is of
class `C^{k+1,α}` exactly when it is differentiable and its covariant derivative is of class
`C^{k,α}` (`IsCovariantDerivativeOn.memHolderSection_succ_iff`). Both conditions are invariant under
a change of atlas (`TauCeti.FiniteBundleAtlas.memHolderSection_iff_of_atlas`), so it suffices to
prove this for an atlas with convex chart images.

**The connection norm.** For an atlas with convex chart images, measuring the top derivative
through `∇` instead of the charts gives an equivalent norm: there is `C` with

`‖u‖_{C^{k+1,α}} ≤ C (‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}})`

for every `u ∈ C^{k+1,α}(V)`
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`), where
`‖u‖_{C^{k,α}}` is the norm of `u` in `C^{k,α}(V)` (`TauCeti.HolderSection.inclusionSuccL`), while
the reverse bound holds because both maps are bounded
(`IsCovariantDerivativeOn.exists_norm_inclusionSuccL_add_norm_holderL_le`). Indeed, in chart `i`
the `C^{k+1,α}` norm of `uᵢ` is its supremum norm plus the `C^{k,α}` norm of `d uᵢ`
(`TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`), and
`d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`. This is the Hölder counterpart of the connection norm on Sobolev sections
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL`).

## Main definitions

* `IsCovariantDerivativeOn.holderL`: a `C^{k+1}` covariant derivative as a bounded operator from
  `C^{k+1,α}` sections to `C^{k,α}` one-forms.

## Main results

* `IsCovariantDerivativeOn.toSection_holderL`: the operator is `∇` on the underlying sections.
* `IsCovariantDerivativeOn.memHolderSection_tangentHom`: `∇` maps `C^{k+1,α}` sections to
  `C^{k,α}` one-forms.
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`: the
  finite-chart norm of `C^{k+1,α}(V)` is bounded by the connection norm
  `‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}}`.
* `IsCovariantDerivativeOn.exists_norm_inclusionSuccL_add_norm_holderL_le`: the connection norm
  is bounded by the finite-chart norm, so the two norms are equivalent.
* `IsCovariantDerivativeOn.memHolderSection_tangentHom_iff`: a differentiable section is of class
  `C^{k+1,α}` exactly when its covariant derivative is of class `C^{k,α}`, and
  `IsCovariantDerivativeOn.memHolderSection_succ_iff`: a section is of class `C^{k+1,α}` exactly
  when it is differentiable and its covariant derivative is of class `C^{k,α}`.
* `IsCovariantDerivativeOn.exists_norm_le_mul_add_norm_holderL`: in the bound of the finite-chart
  norm by the connection norm, the lower-order term may be replaced by the supremum of the readings.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1, for the Hölder norms of derivatives and products on a domain.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff NNReal

namespace IsCovariantDerivativeOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x} {k : ℕ}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F (k + 1) cov univ)
  (A : FiniteBundleAtlas E M F V) (hconv : ∀ i, Convex ℝ (A.image i : Set E))
  {α : ℝ≥0} (hα : α ≤ 1)

/-! ### The connection forms as Hölder coefficients -/

include hcov hs hα in
/-- The connection form `Zᵢ` of `∇` in chart `i` is `C^{k+1}` on a neighbourhood of the compact
closure of the chart image, so it agrees there with an element of `C^{k,α}` of the chart image. -/
private theorem exists_chartZeroOrder_eq (i : Fin A.n) :
    ∃ Z : CkHolderSpaceOn k α (A.image i) (F →L[ℝ] E →L[ℝ] F),
      ∀ y : A.image i, Z y = A.chartZeroOrder cov i y :=
  -- `contDiffOn_chartZeroOrder` asks for the order `k + 1` to be at most `∞` as an instance.
  have : ENat.LEInfty ((k : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
  CkHolderSpaceOn.exists_apply_eq_of_contDiffOn_of_isCompact
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs)
    (A.isCompact_closure_image i) (A.closure_image_subset_target_inter_preimage_baseSet i)
    subset_closure hα

/-- The connection form `Zᵢ` of `∇` in chart `i`, as a coefficient in `C^{k,α}` of the chart
image. -/
private def chartZeroOrderHolder (i : Fin A.n) :
    CkHolderSpaceOn k α (A.image i) (F →L[ℝ] E →L[ℝ] F) :=
  (exists_chartZeroOrder_eq hcov hs A hα i).choose

private theorem chartZeroOrderHolder_apply (i : Fin A.n) (y : A.image i) :
    chartZeroOrderHolder (k := k) hcov hs A hα i y = A.chartZeroOrder cov i y := by
  rw [chartZeroOrderHolder]
  exact (exists_chartZeroOrder_eq hcov hs A hα i).choose_spec y

/-! ### The realization -/

/-- In chart `i`, the operator `uᵢ ↦ d uᵢ + Zᵢ uᵢ` from `C^{k+1,α}` to `C^{k,α}` of the chart
image, read on the chart image of the atlas of one-forms. -/
private def componentL (i : Fin A.n) :
    CkHolderSpaceOn (k + 1) α (A.image i) F →L[ℝ]
      CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F) :=
  (CkHolderSpaceOn.restrictL (A.image_tangentHom i).le).comp
    (CkHolderSpaceOn.fderivL k α (A.image i) F +
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
        (chartZeroOrderHolder hcov hs A hα i)).comp
        (CkHolderSpaceOn.inclusionSuccL (hconv i) hα))

private theorem componentL_apply (i : Fin A.n) (u : CkHolderSpaceOn (k + 1) α (A.image i) F)
    (y : A.tangentHom.image i) :
    componentL hcov hs A hconv hα i u y =
      CkHolderSpaceOn.fderivL k α (A.image i) F u ⟨y, (A.image_tangentHom i).le y.property⟩ +
        A.chartZeroOrder cov i y (u ⟨y, (A.image_tangentHom i).le y.property⟩) := by
  simp only [componentL, CkHolderSpaceOn.restrictL_apply, add_apply,
    ContinuousLinearMap.comp_apply, CkHolderSpaceOn.coe_add, Pi.add_apply,
    ContinuousLinearMap.compCkHolderOn₂_apply,
    ContinuousLinearMap.id_apply, CkHolderSpaceOn.inclusionSuccL_apply,
    chartZeroOrderHolder_apply]

include hcov in
/-- In chart `i`, the operator `componentL` sends the reading of an element of `C^{k+1,α}(V)` to
the reading of the covariant derivative of its underlying section. -/
private theorem componentL_apply_coe (w : HolderSection A (k + 1) α) (i : Fin A.n)
    (y : A.tangentHom.image i) :
    componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) y =
      A.tangentHom.coord i (cov (HolderSection.toSection w)) y := by
  have hy : (y : E) ∈ A.image i := (A.image_tangentHom i).le y.property
  rw [componentL_apply,
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy
      (HolderSection.mdifferentiableAt_toSection w _),
    CkHolderSpaceOn.fderivL_apply_eq_fderiv _ (HolderSection.coord_toSection w i),
    ← HolderSection.coord_toSection w i ⟨y, hy⟩]

-- The components are stated one chart at a time: a statement about the whole tuple would carry
-- the module structure of the finite product of the spaces `C^{k,α}` of one-forms, whose
-- consistency check unfolds the Hölder spaces and exceeds the default heartbeat budget.
include hcov in
/-- The chart components of the realization of an element of `C^{k+1,α}(V)` are those of a
`C^{k,α}` one-form. -/
private theorem componentL_mem (w : HolderSection A (k + 1) α) :
    (fun i : Fin A.tangentHom.n ↦ componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)) ∈
      A.tangentHom.holderSections k α :=
  mem_holderSections_iff.2
    ⟨cov (HolderSection.toSection w), componentL_apply_coe hcov hs A hconv hα w⟩

/-- **The realization of a `C^{k+1}` covariant derivative** `∇` as a bounded operator
`C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`, for an atlas with convex chart images and `α ≤ 1`. It sends an
element to the covariant derivative of its underlying section
(`IsCovariantDerivativeOn.toSection_holderL`); in chart `i` a section with reading `sᵢ` is sent to
`d sᵢ + Zᵢ sᵢ`, for the connection form `Zᵢ` of `∇` in chart `i`. -/
def holderL : HolderSection A (k + 1) α →L[ℝ] HolderSection A.tangentHom k α :=
  -- The charts of the atlas of one-forms are those of `A`, so `Fin A.tangentHom.n` is `Fin A.n`.
  ((ContinuousLinearMap.pi
      (φ := fun i : Fin A.tangentHom.n ↦
        CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) fun i ↦
      (componentL hcov hs A hconv hα i).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : Fin A.n ↦ CkHolderSpaceOn (k + 1) α (A.image i) F) i)).comp
    (A.holderSections (k + 1) α).subtypeL).codRestrict
    (A.tangentHom.holderSections k α) (componentL_mem hcov hs A hconv hα)

/-- The chart components of the realization are the operators `componentL` of the charts. -/
private theorem coe_holderL_apply (w : HolderSection A (k + 1) α) (i : Fin A.tangentHom.n) :
    (hcov.holderL hs A hconv hα w :
        ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i =
      componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) :=
  (rfl)

/-- **The realization is the covariant derivative.** The underlying one-form of the realization
of an element of `C^{k+1,α}(V)` is the covariant derivative of its underlying section. -/
@[simp]
theorem toSection_holderL (w : HolderSection A (k + 1) α) :
    HolderSection.toSection (hcov.holderL hs A hconv hα w) = cov (HolderSection.toSection w) :=
  HolderSection.toSection_eq_iff.2 fun i y ↦ by
    rw [coe_holderL_apply, componentL_apply_coe hcov hs A hconv hα w i y]

/-- **The chart formula.** In chart `i`, the covariant derivative of the underlying section of an
element of `C^{k+1,α}(V)` reads as `d sᵢ + Zᵢ sᵢ`, for the reading `sᵢ` of the section and the
connection form `Zᵢ` of `∇` in chart `i`. -/
theorem coord_toSection_holderL (w : HolderSection A (k + 1) α) {i : Fin A.n} {y : E}
    (hy : y ∈ A.image i) :
    A.tangentHom.coord i (HolderSection.toSection (hcov.holderL hs A hconv hα w)) y =
      fderiv ℝ (A.coord i (HolderSection.toSection w)) y +
        A.chartZeroOrder cov i y (A.coord i (HolderSection.toSection w) y) := by
  rw [toSection_holderL]
  exact (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy
    (HolderSection.mdifferentiableAt_toSection w _)

include hcov hs hconv hα in
/-- The case of an atlas with convex chart images of
`IsCovariantDerivativeOn.memHolderSection_tangentHom`. -/
private theorem memHolderSection_tangentHom_of_convex {s : ∀ x, V x}
    (hsec : A.MemHolderSection (k + 1) α s) :
    A.tangentHom.MemHolderSection k α (cov s) :=
  memHolderSection_iff_exists_toSection_eq.2
    ⟨hcov.holderL hs A hconv hα (HolderSection.ofSection s hsec), by
      rw [toSection_holderL, HolderSection.toSection_ofSection]⟩

/-! ### Regularity from the covariant derivative -/

include hcov hs hα in
/-- A differentiable section with `C^{k,α}` covariant derivative is of class `C^{0,α}`: on a ball
inside a chart image, its reading is bounded, and so is its derivative `d sᵢ = (∇s)ᵢ - Zᵢ sᵢ`. -/
private theorem memHolderSection_zero_of_tangentHom {s : ∀ x, V x}
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    (h : A.tangentHom.MemHolderSection k α (cov s)) : A.MemHolderSection 0 α s := by
  have := FiniteDimensional.proper_real E
  refine memHolderSection_of_forall_exists_opens (A := A) A hα (n := ∞) (mod_cast le_top) fun x ↦ ?_
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨r, hr, hri⟩ := Metric.isOpen_iff.1 (A.image i).isOpen _ (A.mem_image.2 ⟨x, hi, rfl⟩)
  have hK : Metric.closedBall (A.chart i x) (r / 2) ⊆ A.image i :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hri
  have hdiff := A.differentiableOn_coord_image hd i
  obtain ⟨N, hN⟩ := (isCompact_closedBall (A.chart i x) (r / 2)).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono hK)
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN _ (Metric.mem_closedBall_self (by positivity)))
  obtain ⟨g, hg⟩ := memHolderSection_iff.1 h i
  set Z := chartZeroOrderHolder hcov hs A hα i
  let U : TopologicalSpace.Opens E := ⟨Metric.ball (A.chart i x) (r / 2), Metric.isOpen_ball⟩
  have hUK : (U : Set E) ⊆ Metric.closedBall (A.chart i x) (r / 2) := Metric.ball_subset_closedBall
  -- `d sᵢ = (∇s)ᵢ - Zᵢ sᵢ`
  have hderiv (y : U) : ‖fderiv ℝ (A.coord i s) y‖ ≤ ‖g‖ + ‖Z‖ * N := by
    have hy : (y : E) ∈ A.image i := hK (hUK y.property)
    refine ((hcov.mono (subset_univ _)).norm_fderiv_coord_le hy (hd _)).trans ?_
    rw [← hg ⟨y, (A.image_tangentHom i).symm.le hy⟩,
      ← chartZeroOrderHolder_apply hcov hs A hα i ⟨y, hy⟩]
    gcongr
    · exact CkHolderSpaceOn.norm_apply_le _ _
    · exact CkHolderSpaceOn.norm_apply_le _ _
    · exact hN _ (hUK y.property)
  obtain ⟨f, hf, -⟩ := CkHolderSpaceOn.exists_apply_eq_and_norm_le_of_norm_fderiv_le (Ω := U)
    (convex_ball _ _) hα (hdiff.mono (hUK.trans hK)) hN₀ (by positivity)
    (fun y ↦ hN _ (hUK y.property)) hderiv
  exact ⟨i, hi, U, Metric.mem_ball_self (half_pos hr), f, hf⟩

include hcov hs hconv hα in
/-- A differentiable section of class `C^{k,α}` with `C^{k,α}` covariant derivative is of class
`C^{k+1,α}`: in chart `i`, `d sᵢ = (∇s)ᵢ - Zᵢ sᵢ`. -/
private theorem memHolderSection_succ_of_tangentHom {s : ∀ x, V x}
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    (hsec : A.MemHolderSection k α s) (h : A.tangentHom.MemHolderSection k α (cov s)) :
    A.MemHolderSection (k + 1) α s := memHolderSection_iff.2 fun i ↦ by
  obtain ⟨f, hf⟩ := memHolderSection_iff.1 hsec i
  obtain ⟨g, hg⟩ := memHolderSection_iff.1 h i
  refine CkHolderSpaceOn.exists_apply_eq_of_forall_fderiv_eq (A.differentiableOn_coord_image hd i)
    ⟨‖f‖, fun y ↦ by rw [← hf]; exact f.norm_apply_le y⟩
    (g' := CkHolderSpaceOn.restrictL (A.image_tangentHom i).ge g -
      (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
        (chartZeroOrderHolder hcov hs A hα i) f) fun y ↦ ?_
  rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, CkHolderSpaceOn.restrictL_apply,
    ContinuousLinearMap.compCkHolderOn₂_apply, ContinuousLinearMap.id_apply,
    chartZeroOrderHolder_apply, hf, hg,
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder y.property
      (hd _), add_sub_cancel_right]

include hcov hs hconv hα in
/-- The case of an atlas with convex chart images of
`IsCovariantDerivativeOn.memHolderSection_tangentHom_iff`. -/
private theorem memHolderSection_tangentHom_iff_of_convex {s : ∀ x, V x}
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x)) :
    A.tangentHom.MemHolderSection k α (cov s) ↔ A.MemHolderSection (k + 1) α s := by
  refine ⟨fun h ↦ ?_, hcov.memHolderSection_tangentHom_of_convex hs A hconv hα⟩
  induction k with
  | zero =>
    exact hcov.memHolderSection_succ_of_tangentHom hs A hconv hα hd
      (hcov.memHolderSection_zero_of_tangentHom hs A hα hd h) h
  | succ k ih =>
    have hconv' : ∀ i, Convex ℝ (A.tangentHom.image i : Set E) :=
      fun i : Fin A.n ↦ by simpa only [image_tangentHom] using hconv i
    -- The connection is also of class `C^{k+1}`.
    have : ENat.LEInfty (((k + 1 : ℕ) : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
    have : ENat.LEInfty (((k + 1 : ℕ) : ℕ∞ω) + 1 + 1) := ⟨mod_cast le_top⟩
    have hs' : ContMDiffCovariantDerivativeOn F (k + 1) cov univ :=
      hs.of_le hcov (mod_cast (k + 1).le_succ)
    obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1 h
    refine hcov.memHolderSection_succ_of_tangentHom hs A hconv hα hd
      (ih hs'
        (memHolderSection_iff_exists_toSection_eq.2
          ⟨HolderSection.inclusionSuccL A.tangentHom hconv' hα v, ?_⟩)) h
    rw [HolderSection.toSection_inclusionSuccL, hv]

include hcov hs hα in
/-- **The covariant derivative detects Hölder regularity.** For `α ≤ 1` and a `C^{k+1}` covariant
derivative `∇`, a differentiable section `s` is of class `C^{k+1,α}` if and only if `∇s` is of class
`C^{k,α}`. -/
theorem memHolderSection_tangentHom_iff {s : ∀ x, V x}
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x)) :
    A.tangentHom.MemHolderSection k α (cov s) ↔ A.MemHolderSection (k + 1) α s := by
  -- Neither side depends on the atlas, so pass to an atlas with convex chart images.
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨A', hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  rw [memHolderSection_iff_of_atlas A A' (n := ∞) hα (mod_cast le_top),
    memHolderSection_iff_of_atlas A.tangentHom A'.tangentHom (n := ∞) hα (mod_cast le_top)]
  exact hcov.memHolderSection_tangentHom_iff_of_convex hs A' hconv hα hd

include hcov hs hα in
/-- **Hölder regularity is detected by the covariant derivative.** Let `∇` be a `C^{k+1}` covariant
derivative and `α ≤ 1`. A section `s` is of class `C^{k+1,α}` if and only if it is differentiable
and `∇s` is of class `C^{k,α}`. The chart images of the atlas need not be convex. -/
theorem memHolderSection_succ_iff {s : ∀ x, V x} :
    A.MemHolderSection (k + 1) α s ↔
      MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        A.tangentHom.MemHolderSection k α (cov s) := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, h⟩ ↦ (hcov.memHolderSection_tangentHom_iff hs A hα hd).1 h⟩
  have hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x) := by
    obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 h
    exact HolderSection.mdifferentiableAt_toSection w
  exact ⟨hd, (hcov.memHolderSection_tangentHom_iff hs A hα hd).2 h⟩

include hcov hs hα in
/-- **Hölder regularity of covariant derivatives.** For `α ≤ 1`, a `C^{k+1}` covariant derivative
maps sections with `C^{k+1,α}` readings to one-forms with `C^{k,α}` readings. -/
theorem memHolderSection_tangentHom {s : ∀ x, V x} (hsec : A.MemHolderSection (k + 1) α s) :
    A.tangentHom.MemHolderSection k α (cov s) :=
  ((hcov.memHolderSection_succ_iff hs A hα).1 hsec).2

/-! ### The connection norm -/

/-- In chart `i`, the derivative of the chart component of an element of `C^{k+1,α}(V)` is the
chart component of its covariant derivative minus the connection form applied to the chart
component: `d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`. -/
private theorem fderivL_component_eq (w : HolderSection A (k + 1) α) (i : Fin A.n) :
    CkHolderSpaceOn.fderivL k α (A.image i) F
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) =
      CkHolderSpaceOn.restrictL (A.image_tangentHom i).ge
          ((hcov.holderL hs A hconv hα w :
            ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i) -
        (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
          (chartZeroOrderHolder hcov hs A hα i)
          ((HolderSection.inclusionSuccL A hconv hα w :
            ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i) :=
  CkHolderSpaceOn.ext fun y ↦ by
    rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, CkHolderSpaceOn.restrictL_apply,
      coe_holderL_apply hcov hs A hconv hα w i,
      componentL_apply,
      ContinuousLinearMap.compCkHolderOn₂_apply, ContinuousLinearMap.id_apply,
      HolderSection.coe_inclusionSuccL, CkHolderSpaceOn.inclusionSuccL_apply,
      chartZeroOrderHolder_apply, add_sub_cancel_right]

include hcov hs hconv hα in
/-- **The finite-chart norm is bounded by the connection norm.** For a `C^{k+1}` covariant
derivative `∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and
`α ≤ 1`, there is `C` with `‖u‖_{C^{k+1,α}} ≤ C (‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}})` for every
`u ∈ C^{k+1,α}(V)`, where `‖u‖_{C^{k,α}}` is the norm of `u` in `C^{k,α}(V)` and
`‖∇u‖_{C^{k,α}}` that of its covariant derivative in `C^{k,α}(T*M ⊗ V)`. -/
theorem exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL :
    ∃ C, ∀ w : HolderSection A (k + 1) α,
      ‖w‖ ≤ C * (‖HolderSection.inclusionSuccL A hconv hα w‖ +
        ‖hcov.holderL hs A hconv hα w‖) := by
  -- In chart `i` the constant is `1 + cᵢ`, for the norm `cᵢ` of multiplication by `Zᵢ`.
  set c : Fin A.n → ℝ := fun i ↦
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
      (chartZeroOrderHolder hcov hs A hα i)‖
  have hc0 (i : Fin A.n) : 0 ≤ c i := norm_nonneg _
  have hS : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ hc0 i
  refine ⟨1 + ∑ i, c i, fun w ↦ HolderSection.norm_le_of_forall_norm_component_le w
    (mul_nonneg (add_nonneg zero_le_one hS) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    fun i ↦ ?_⟩
  have ha := HolderSection.norm_component_le (HolderSection.inclusionSuccL A hconv hα w) i
  have hb := HolderSection.norm_component_le (hcov.holderL hs A hconv hα w) i
  rw [HolderSection.coe_inclusionSuccL] at ha
  -- the supremum norm of `uᵢ` is that of its inclusion into `C^{k,α}`
  have hsup : ‖((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)
      |>.toBoundedContinuousFunction‖ ≤ ‖HolderSection.inclusionSuccL A hconv hα w‖ := by
    refine le_trans (le_of_eq ?_)
      (CkHolderSpaceOn.norm_toBoundedContinuousFunction_le _ |>.trans ha)
    congr 1
    ext y
    simp only [CkHolderSpaceOn.coe_toBoundedContinuousFunction,
      CkHolderSpaceOn.inclusionSuccL_apply]
  -- `d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`
  have hderiv : ‖CkHolderSpaceOn.fderivL k α (A.image i) F
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)‖ ≤
        ‖hcov.holderL hs A hconv hα w‖ + c i * ‖HolderSection.inclusionSuccL A hconv hα w‖ := by
    rw [fderivL_component_eq hcov hs A hconv hα w i, HolderSection.coe_inclusionSuccL]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((CkHolderSpaceOn.restrictL _).le_of_opNorm_le
        (CkHolderSpaceOn.norm_restrictL_le_one _) _).trans ((one_mul _).trans_le hb)
    · exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ha (hc0 i)))
  have hsum : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ i)
  rw [CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL]
  nlinarith [mul_le_mul_of_nonneg_right hsum
      (norm_nonneg (HolderSection.inclusionSuccL A hconv hα w)),
    mul_nonneg hS (norm_nonneg (hcov.holderL hs A hconv hα w))]

include hcov hs hconv hα in
/-- **The connection norm is bounded by the finite-chart norm.** For a `C^{k+1}` covariant
derivative `∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and
`α ≤ 1`, there is `C` with `‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}} ≤ C ‖u‖_{C^{k+1,α}}` for every
`u ∈ C^{k+1,α}(V)`.
Together with `IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`,
the finite-chart and connection norms of `C^{k+1,α}(V)` are equivalent. -/
theorem exists_norm_inclusionSuccL_add_norm_holderL_le :
    ∃ C, ∀ w : HolderSection A (k + 1) α,
      ‖HolderSection.inclusionSuccL A hconv hα w‖ + ‖hcov.holderL hs A hconv hα w‖ ≤ C * ‖w‖ :=
  ⟨‖HolderSection.inclusionSuccL A hconv hα‖ + ‖hcov.holderL hs A hconv hα‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((HolderSection.inclusionSuccL A hconv hα).le_opNorm w)
      ((hcov.holderL hs A hconv hα).le_opNorm w)⟩

include hcov hs hconv hα in
/-- A bound on the norm of `w` in `C^{k,α}(V)` by a bound `B` on its readings and the norm of `∇w`
gives such a bound on its norm in `C^{k+1,α}(V)`. -/
private theorem exists_norm_le_of_norm_inclusionSuccL_le {C : ℝ≥0}
    (hC : ∀ (w : HolderSection A (k + 1) α) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
      ‖HolderSection.inclusionSuccL A hconv hα w‖ ≤
        C * (B + ‖hcov.holderL hs A hconv hα w‖)) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A (k + 1) α) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
      ‖w‖ ≤ C * (B + ‖hcov.holderL hs A hconv hα w‖) := by
  obtain ⟨C₁, hC₁⟩ := hcov.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL hs A hconv hα
  refine ⟨C₁.toNNReal * (C + 1), fun w B hB hw ↦ (hC₁ w).trans ?_⟩
  have h := hC w B hB hw
  push_cast
  rw [mul_assoc]
  gcongr
  · exact Real.le_coe_toNNReal C₁
  · linarith

include hcov hconv hα in
/-- The `C^{0,α}` norm of `w ∈ C^{1,α}(V)` is bounded by a bound `B` on its readings and the norm of
`∇w`, by the mean value inequality on the convex chart images. -/
private theorem exists_norm_inclusionSuccL_zero_le
    (hs : ContMDiffCovariantDerivativeOn F ((0 : ℕ) + 1) cov univ) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A (0 + 1) α) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
      ‖HolderSection.inclusionSuccL A hconv hα w‖ ≤
        C * (B + ‖hcov.holderL hs A hconv hα w‖) := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun i ↦ ‖chartZeroOrderHolder hcov hs A hα i‖₊
  refine ⟨3 + c, fun w B hB hw ↦ HolderSection.norm_le_of_forall_norm_component_le _
    (by positivity) fun i ↦ ?_⟩
  set N := ‖hcov.holderL hs A hconv hα w‖
  have hdiff : DifferentiableOn ℝ (A.coord i (HolderSection.toSection w)) (A.image i) :=
    ContDiffOn.differentiableOn
      (((w : ∀ i : Fin A.n, CkHolderSpaceOn (0 + 1) α (A.image i) F) i).contDiffOn
        (HolderSection.coord_toSection w i)) (by norm_num)
  -- `d wᵢ = (∇w)ᵢ - Zᵢ wᵢ`
  have hderiv (y : A.image i) :
      ‖fderiv ℝ (A.coord i (HolderSection.toSection w)) y‖ ≤ N + c * B := by
    refine ((hcov.mono (subset_univ _)).norm_fderiv_coord_le y.property
      (HolderSection.mdifferentiableAt_toSection w _)).trans ?_
    rw [← toSection_holderL hcov hs A hconv hα w]
    gcongr
    · exact HolderSection.norm_coord_toSection_le (hcov.holderL hs A hconv hα w) i
        ⟨y, (A.image_tangentHom i).symm.le y.property⟩
    · rw [← chartZeroOrderHolder_apply hcov hs A hα i y]
      exact (CkHolderSpaceOn.norm_apply_le _ y).trans (hc i)
    · exact hw i y y.property
  obtain ⟨f, hf, hfn⟩ := CkHolderSpaceOn.exists_apply_eq_and_norm_le_of_norm_fderiv_le (hconv i) hα
    hdiff hB (by positivity) (fun y ↦ hw i y y.property) hderiv
  have he : (HolderSection.inclusionSuccL A hconv hα w :
      ∀ i : Fin A.n, CkHolderSpaceOn 0 α (A.image i) F) i = f := CkHolderSpaceOn.ext fun y ↦ by
    rw [hf, ← HolderSection.coord_toSection, HolderSection.toSection_inclusionSuccL]
  rw [he]
  push_cast
  have hN : 0 ≤ N := norm_nonneg _
  nlinarith [mul_nonneg c.coe_nonneg hN]

include hcov hs hconv hα in
/-- **The norm through the supremum and the covariant derivative.** For a `C^{k+1}` covariant
derivative `∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and
`α ≤ 1`, there is `C` with `‖w‖_{C^{k+1,α}} ≤ C (B + ‖∇w‖_{C^{k,α}})` for every `w ∈ C^{k+1,α}(V)`
whose readings are bounded by `B`. Compared with
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`, the lower-order
term only involves the values of `w`. -/
theorem exists_norm_le_mul_add_norm_holderL :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A (k + 1) α) (B : ℝ), 0 ≤ B →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
      ‖w‖ ≤ C * (B + ‖hcov.holderL hs A hconv hα w‖) := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := hcov.exists_norm_inclusionSuccL_zero_le A hconv hα hs
    exact hcov.exists_norm_le_of_norm_inclusionSuccL_le hs A hconv hα hC
  | succ k ih =>
    have hconv' : ∀ i, Convex ℝ (A.tangentHom.image i : Set E) :=
      fun i : Fin A.n ↦ by simpa only [image_tangentHom] using hconv i
    -- The connection is also of class `C^{k+1}`.
    have : ENat.LEInfty (((k + 1 : ℕ) : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
    have : ENat.LEInfty (((k + 1 : ℕ) : ℕ∞ω) + 1 + 1) := ⟨mod_cast le_top⟩
    have hs' : ContMDiffCovariantDerivativeOn F (k + 1) cov univ :=
      hs.of_le hcov (mod_cast (k + 1).le_succ)
    obtain ⟨C, hC⟩ := ih hs'
    set J := HolderSection.inclusionSuccL (k := k) A.tangentHom hconv' hα
    refine hcov.exists_norm_le_of_norm_inclusionSuccL_le hs A hconv hα (C := C * (1 + ‖J‖₊))
      fun w B hB hw ↦ (hC _ B hB fun i y hy ↦ ?_).trans ?_
    · rw [HolderSection.toSection_inclusionSuccL]
      exact hw i y hy
    · -- The covariant derivative of the inclusion of `w` is the inclusion of that of `w`.
      have hJ : hcov.holderL hs' A hconv hα (HolderSection.inclusionSuccL A hconv hα w) =
          J (hcov.holderL hs A hconv hα w) := HolderSection.ext <| by
        simp only [J, toSection_holderL, HolderSection.toSection_inclusionSuccL]
      rw [hJ]
      push_cast
      rw [mul_assoc]
      gcongr
      nlinarith [J.le_opNorm (hcov.holderL hs A hconv hα w), mul_nonneg (norm_nonneg J) hB,
        norm_nonneg (hcov.holderL hs A hconv hα w)]

end IsCovariantDerivativeOn
