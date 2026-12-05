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

/-!
# Covariant derivatives on Hölder sections and the connection norm

Let `M` be a smooth manifold without boundary modelled on a finite-dimensional real normed space
`E`, and `V → M` a smooth real vector bundle with finite-dimensional model fibre `F` and a finite
bundle atlas `A` (so `M` is compact) whose chart images are convex, for instance balls
(`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`). For `α ≤ 1`, a smooth covariant derivative `∇`
on `V` is a bounded operator

`∇ : C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`

from the Hölder space `TauCeti.HolderSection A (k + 1) α` of sections to the Hölder space
`TauCeti.HolderSection A.tangentHom k α` of `V`-valued one-forms, for every `k`
(`IsCovariantDerivativeOn.holderL`). It sends an element to the covariant derivative of its
underlying section (`IsCovariantDerivativeOn.toSection_holderL`): in chart `i` a section with
reading `sᵢ` is sent to `d sᵢ + Zᵢ sᵢ`, where `Zᵢ` is the connection form of `∇` in the frame of
chart `i` (`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`). The derivative
loses one order, `TauCeti.CkHolderSpaceOn.fderivL`, and the connection form is smooth on a
neighbourhood of the compact closure of the chart image, so it is a bounded coefficient in
`C^{k,α}` of the convex chart image (`ContinuousLinearMap.compCkHolderOn₂`). In particular `∇`
maps sections with `C^{k+1,α}` readings to one-forms with `C^{k,α}` readings
(`IsCovariantDerivativeOn.memHolderSection_tangentHom`).

**The connection norm.** Measuring the top derivative through `∇` instead of the charts gives an
equivalent norm: there is `C` with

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

* `IsCovariantDerivativeOn.holderL`: a smooth covariant derivative as a bounded operator from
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
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F ∞ cov univ)
  (A : FiniteBundleAtlas E M F V) (hconv : ∀ i, Convex ℝ (A.image i : Set E))
  {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)

/-! ### The connection forms as Hölder coefficients -/

include hcov hs hα in
/-- The connection form `Zᵢ` of `∇` in chart `i` is smooth on a neighbourhood of the compact
closure of the chart image, so it agrees there with an element of `C^{k,α}` of the chart image. -/
private theorem exists_chartZeroOrder_eq (i : Fin A.n) :
    ∃ Z : CkHolderSpaceOn k α (A.image i) (F →L[ℝ] E →L[ℝ] F),
      ∀ y : A.image i, Z y = A.chartZeroOrder cov i y :=
  CkHolderSpaceOn.exists_apply_eq_of_contDiffOn_of_isCompact
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    (((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs).of_le (by exact_mod_cast le_top))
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

/-- The chart components of the realization, before restricting to Hölder sections. -/
private def dataL :
    (∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) →L[ℝ]
      ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F) :=
  -- The charts of the atlas of one-forms are those of `A`, so `Fin A.tangentHom.n` is `Fin A.n`.
  ContinuousLinearMap.pi fun i ↦ (componentL hcov hs A hconv hα i).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun i : Fin A.n ↦ CkHolderSpaceOn (k + 1) α (A.image i) F) i)

/-- The chart components of `dataL` are the operators `componentL` of the charts. -/
private theorem dataL_apply_eq_componentL
    (u : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) (i : Fin A.n) :
    dataL hcov hs A hconv hα u i = componentL hcov hs A hconv hα i (u i) :=
  (rfl)

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The underlying section of an element of `C^{k+1,α}(V)` is differentiable. -/
private theorem mdifferentiableAt_toSection (w : HolderSection A (k + 1) α) (x : M) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (HolderSection.toSection w x)) x :=
  (contMDiff_of_forall_contDiffOn_coord (n := 1) (A := A) (fun i ↦
    ((((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i).contDiffOn
      fun y ↦ HolderSection.coord_toSection w i y).of_le (by norm_cast; omega))) x)
    |>.mdifferentiableAt one_ne_zero

include hcov in
/-- In chart `i`, the chart components of the realization of an element of `C^{k+1,α}(V)` are the
readings of the covariant derivative of its underlying section. -/
private theorem dataL_apply (w : HolderSection A (k + 1) α) (i : Fin A.n)
    (y : A.tangentHom.image i) :
    dataL hcov hs A hconv hα (w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i y =
      A.tangentHom.coord i (cov (HolderSection.toSection w)) y := by
  have hy : (y : E) ∈ A.image i := (A.image_tangentHom i).le y.property
  rw [dataL_apply_eq_componentL, componentL_apply,
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy
      (mdifferentiableAt_toSection A w _),
    CkHolderSpaceOn.fderivL_apply_eq_fderiv _ (HolderSection.coord_toSection w i),
    ← HolderSection.coord_toSection w i ⟨y, hy⟩]

include hcov in
/-- The chart components of the realization of an element of `C^{k+1,α}(V)` are those of a
`C^{k,α}` one-form. -/
private theorem dataL_mem (w : HolderSection A (k + 1) α) :
    dataL hcov hs A hconv hα (w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) ∈
      A.tangentHom.holderSections k α :=
  mem_holderSections_iff.2 ⟨cov (HolderSection.toSection w), dataL_apply hcov hs A hconv hα w⟩

/-- **The realization of a smooth covariant derivative** `∇` as a bounded operator
`C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`, for an atlas with convex chart images and `α ≤ 1`. It sends an
element to the covariant derivative of its underlying section
(`IsCovariantDerivativeOn.toSection_holderL`); in chart `i` a section with reading `sᵢ` is sent to
`d sᵢ + Zᵢ sᵢ`, for the connection form `Zᵢ` of `∇` in chart `i`. -/
def holderL : HolderSection A (k + 1) α →L[ℝ] HolderSection A.tangentHom k α :=
  ((dataL hcov hs A hconv hα).comp (A.holderSections (k + 1) α).subtypeL).codRestrict
    (A.tangentHom.holderSections k α) (dataL_mem hcov hs A hconv hα)

/-- The chart components of the realization are those of `dataL`. -/
private theorem coe_holderL (w : HolderSection A (k + 1) α) :
    (hcov.holderL hs A hconv hα w :
        ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) =
      dataL hcov hs A hconv hα (w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) :=
  (rfl)

/-- **The realization is the covariant derivative.** The underlying one-form of the realization
of an element of `C^{k+1,α}(V)` is the covariant derivative of its underlying section. -/
@[simp]
theorem toSection_holderL (w : HolderSection A (k + 1) α) :
    HolderSection.toSection (hcov.holderL hs A hconv hα w) = cov (HolderSection.toSection w) :=
  HolderSection.toSection_eq_iff.2 fun i y ↦ by
    rw [coe_holderL, dataL_apply hcov hs A hconv hα w i y]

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
    (mdifferentiableAt_toSection A w _)

include hcov hs hconv hα in
/-- **Hölder regularity of covariant derivatives.** For an atlas with convex chart images and
`α ≤ 1`, a smooth covariant derivative maps sections with `C^{k+1,α}` readings to one-forms with
`C^{k,α}` readings. -/
theorem memHolderSection_tangentHom {s : ∀ x, V x} (hsec : A.MemHolderSection (k + 1) α s) :
    A.tangentHom.MemHolderSection k α (cov s) :=
  memHolderSection_iff_exists_toSection_eq.2
    ⟨hcov.holderL hs A hconv hα (HolderSection.ofSection s hsec), by
      rw [toSection_holderL, HolderSection.toSection_ofSection]⟩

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
    rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, CkHolderSpaceOn.restrictL_apply, coe_holderL,
      dataL_apply_eq_componentL, componentL_apply,
      ContinuousLinearMap.compCkHolderOn₂_apply, ContinuousLinearMap.id_apply,
      HolderSection.coe_inclusionSuccL, CkHolderSpaceOn.inclusionSuccL_apply,
      chartZeroOrderHolder_apply, add_sub_cancel_right]

include hcov hs hconv hα in
/-- **The finite-chart norm is bounded by the connection norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and `α ≤ 1`, there
is `C` with `‖u‖_{C^{k+1,α}} ≤ C (‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}})` for every `u ∈ C^{k+1,α}(V)`,
where `‖u‖_{C^{k,α}}` is the norm of `u` in `C^{k,α}(V)` and `‖∇u‖_{C^{k,α}}` that of its
covariant derivative in `C^{k,α}(T*M ⊗ V)`. -/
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
/-- **The connection norm is bounded by the finite-chart norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and `α ≤ 1`, there
is `C` with `‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}} ≤ C ‖u‖_{C^{k+1,α}}` for every `u ∈ C^{k+1,α}(V)`.
Together with `IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`,
the finite-chart and connection norms of `C^{k+1,α}(V)` are equivalent. -/
theorem exists_norm_inclusionSuccL_add_norm_holderL_le :
    ∃ C, ∀ w : HolderSection A (k + 1) α,
      ‖HolderSection.inclusionSuccL A hconv hα w‖ + ‖hcov.holderL hs A hconv hα w‖ ≤ C * ‖w‖ :=
  ⟨‖HolderSection.inclusionSuccL A hconv hα‖ + ‖hcov.holderL hs A hconv hα‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((HolderSection.inclusionSuccL A hconv hα).le_opNorm w)
      ((hcov.holderL hs A hconv hα).le_opNorm w)⟩

end IsCovariantDerivativeOn
