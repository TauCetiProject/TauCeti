/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault.Hodge
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.DelBarLaplacian
public import TauCeti.LinearAlgebra.End.GroupInverse

/-!
# The harmonic projection and the Green operator of the Dolbeault Laplacian

Let `M` be a compact oriented Riemannian manifold of real dimension `2d`, modelled on `ℝⁿ`, with a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point. The
Dolbeault Laplacian `Δ = ∂bar* ∂bar + ∂bar ∂bar*` of complex-valued smooth `k`-forms
(`TauCeti.SmoothAlmostComplexStructure.delBarLaplacian`) is elliptic, so its range and its kernel
are complementary (`TauCeti.SmoothAlmostComplexStructure.isCompl_range_ker_delBarLaplacian`), in
every degree `k ≤ 2d`, the functions and the top degree included. Its kernel consists of the
harmonic forms, killed by `∂bar` and `∂bar*`
(`TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_eq_zero_iff`). This defines

* the **harmonic projection** `H` (`TauCeti.SmoothAlmostComplexStructure.delBarHarmonicProjection`),
  onto the harmonic forms along the range of `Δ`, and
* the **Green operator** `G = Δ^#` (`TauCeti.SmoothAlmostComplexStructure.delBarGreenOperator`),
  the group inverse of `Δ` for this splitting: `G α` is the only form with `H (G α) = 0` and
  `Δ (G α) = α - H α` (`TauCeti.SmoothAlmostComplexStructure.delBarGreenOperator_eq_iff`).

So every smooth form of intermediate degree is `α = H α + ∂bar (∂bar* (G α)) + ∂bar* (∂bar (G α))`,
the Hodge decomposition with explicit components. Since `∂bar` raises and `∂bar*` lowers the
antiholomorphic degree by one, `Δ` preserves the type of forms
(`TauCeti.SmoothAlmostComplexStructure.typeProjection_delBarLaplacian`), hence so do `H` and `G`.
None of this needs integrability of `J`.

If `J` is integrable, that is, if its Nijenhuis tensor vanishes, then `Δ` commutes with `∂bar` and
`∂bar*`, hence so do `G` and `H`, and `H` kills the `∂bar`-exact and the `∂bar*`-exact forms. So
for a `∂bar`-closed form `α`, `∂bar* (G α)` is a `∂bar`-primitive of `α - H α`: the harmonic form
`H α` represents the Dolbeault class of `α`.

## Main definitions

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `delBarHarmonicProjection`: the projection onto the kernel of the Dolbeault Laplacian along its
  range.
* `delBarGreenOperator`: the Green operator, the group inverse of the Dolbeault Laplacian.

## Main results

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `isCompl_range_ker_delBarLaplacian`: the range and the kernel of `Δ` are complementary.
* `delBarLaplacian_eq_zero_iff`, `delBarLaplacian_eq_zero_iff_delBar_eq_zero`: the kernel of `Δ`.
* `delBar_delBarHarmonicProjection`, `delBarCodifferential_delBarHarmonicProjection`: harmonic
  forms are killed by `∂bar` and `∂bar*`.
* `delBarLaplacian_delBarGreenOperator`, `delBarGreenOperator_delBarLaplacian`:
  `Δ G = G Δ = 1 - H`; `delBarGreenOperator_eq_iff` characterizes `G`.
* `delBarHarmonicProjection_eq_iff`: `H α` is the harmonic form `β` with `α - β` in the range
  of `Δ`.
* `delBarHarmonicProjection_add_delBar_add_delBarCodifferential`: the Hodge decomposition
  `α = H α + ∂bar ∂bar* G α + ∂bar* ∂bar G α`.
* `typeProjection_delBarHarmonicProjection`, `typeProjection_delBarGreenOperator`: `H` and `G`
  preserve the type of forms; so do `TauCeti.SmoothForm.IsOfType.delBarHarmonicProjection` and
  `TauCeti.SmoothForm.IsOfType.delBarGreenOperator`.
* `delBarGreenOperator_delBar`, `delBarGreenOperator_delBarCodifferential`,
  `delBarHarmonicProjection_delBar`, `delBarHarmonicProjection_delBarCodifferential`: for
  integrable `J`, `G` commutes with `∂bar` and `∂bar*`, and `H` kills their images.
* `delBar_delBarCodifferential_delBarGreenOperator_of_delBar_eq_zero`: for integrable `J`,
  `∂bar (∂bar* (G α)) = α - H α` for every `∂bar`-closed form `α`.

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (the harmonic projection and the Green operator of an elliptic complex).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §7.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 4.1.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification RealInnerProductSpace

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {k l d : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 * d)))
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪J x u, v⟫ = -⟪u, J x v⟫)

/-! ### The Laplacian on forms and on sections -/

omit [T2Space M] [CompactSpace M] in
/-- On functions, the Dolbeault Laplacian is `∂bar* ∂bar` on the sections of `ℂ ⊗ Λ⁰ T*M`. -/
private theorem delBarLaplacian_comp_zero (hkl : 0 + (l + 1) = 2 * d) (hkl' : 0 + 1 + l = 2 * d) :
    J.delBarLaplacian o hkl ∘ₗ (complexifiedFormSectionEquiv I₀ M 0).toLinearMap =
      (complexifiedFormSectionEquiv I₀ M 0).toLinearMap ∘ₗ
        (J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection 0) := by
  ext1 σ
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    J.delBarLaplacianSection_zero_add_one_eq_comp o hkl hkl'] using
    (J.complexifiedFormSectionEquiv_delBarLaplacianSection o hkl σ).symm

omit [T2Space M] [CompactSpace M] in
/-- In the top degree, the Dolbeault Laplacian is `∂bar ∂bar*` on the sections of
`ℂ ⊗ Λᵏ⁺¹ T*M`. -/
private theorem delBarLaplacian_comp_top (hkl : k + 1 + 0 = 2 * d) :
    J.delBarLaplacian o hkl ∘ₗ (complexifiedFormSectionEquiv I₀ M (k + 1)).toLinearMap =
      (complexifiedFormSectionEquiv I₀ M (k + 1)).toLinearMap ∘ₗ
        (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl) := by
  ext1 σ
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    J.delBarLaplacianSection_add_one_zero_eq_comp o hkl] using
    (J.complexifiedFormSectionEquiv_delBarLaplacianSection o hkl σ).symm

omit [T2Space M] [CompactSpace M] in
/-- In an intermediate degree, the Dolbeault Laplacian is `∂bar ∂bar* + ∂bar* ∂bar` on the sections
of `ℂ ⊗ Λᵏ⁺¹ T*M`. -/
private theorem delBarLaplacian_comp_add_one_add_one (hkl : k + 1 + (l + 1) = 2 * d)
    (hkl' : k + 1 + 1 + l = 2 * d) :
    J.delBarLaplacian o hkl ∘ₗ (complexifiedFormSectionEquiv I₀ M (k + 1)).toLinearMap =
      (complexifiedFormSectionEquiv I₀ M (k + 1)).toLinearMap ∘ₗ
        (J.delBarSection k ∘ₗ J.delBarCodifferentialSection o hkl +
          J.delBarCodifferentialSection o hkl' ∘ₗ J.delBarSection (k + 1)) := by
  ext1 σ
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    J.delBarLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl'] using
    (J.complexifiedFormSectionEquiv_delBarLaplacianSection o hkl σ).symm

/-! ### The range and the kernel of the Laplacian -/

include hJ in
/-- **The range and the kernel of the Dolbeault Laplacian are complementary.** On a compact oriented
Riemannian manifold of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint
for the metric at every point, the smooth complex-valued `k`-forms, `k ≤ 2d`, are the direct sum of
the range and the kernel of `Δ_∂bar`. No integrability of `J` is needed. -/
theorem isCompl_range_ker_delBarLaplacian (hkl : k + l = 2 * d) :
    IsCompl (LinearMap.range (J.delBarLaplacian o hkl))
      (LinearMap.ker (J.delBarLaplacian o hkl)) := by
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a point `Δ_∂bar` vanishes.
    rw [show J.delBarLaplacian o hkl = 0 from LinearMap.ext (J.delBarLaplacian_zero_zero o hkl),
      LinearMap.range_zero, LinearMap.ker_zero]
    exact isCompl_bot_top
  · exact LinearMap.isCompl_range_ker_of_comp_eq
      (J.isCompl_range_ker_delBarCodifferentialSection_comp_delBarSection_zero o hJ (by omega)) _
      (J.delBarLaplacian_comp_zero o hkl (by omega))
  · exact LinearMap.isCompl_range_ker_of_comp_eq
      (J.isCompl_range_ker_delBarSection_comp_delBarCodifferentialSection_top o hJ hkl) _
      (J.delBarLaplacian_comp_top o hkl)
  · exact LinearMap.isCompl_range_ker_of_comp_eq
      (J.isCompl_range_ker_delBarSection_comp_add_comp o hJ hkl (by omega)) _
      (J.delBarLaplacian_comp_add_one_add_one o hkl (by omega))

include hJ in
/-- **The kernel of the Dolbeault Laplacian in positive degree.** On a compact oriented Riemannian
manifold of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the
metric at every point, a smooth complex-valued `(k + 1)`-form `α` satisfies `Δ_∂bar α = 0` exactly
when `∂bar α = 0` and `∂bar* α = 0`. -/
theorem delBarLaplacian_eq_zero_iff (hkl : k + 1 + l = 2 * d) {α : SmoothForm I₀ M ℂ (k + 1)} :
    J.delBarLaplacian o hkl α = 0 ↔ J.delBar α = 0 ∧ J.delBarCodifferential o hkl α = 0 := by
  obtain ⟨σ, rfl⟩ := (complexifiedFormSectionEquiv I₀ M (k + 1)).surjective α
  rcases l with _ | l
  · -- In the top degree every form is `∂bar`-closed.
    have hd : J.delBar (complexifiedFormSectionEquiv I₀ M (k + 1) σ) = 0 :=
      SmoothForm.eq_zero_of_finrank_lt (by rw [← o.card_eq, Fintype.card_fin]; omega) _
    rw [← LinearMap.mem_ker, ← LinearEquiv.map_ker_of_intertwine _ _ _ _
      (LinearMap.congr_fun (J.delBarLaplacian_comp_top o hkl)),
      J.ker_delBarSection_comp_delBarCodifferentialSection_top o hJ hkl]
    simp [hd, ← complexifiedFormSectionEquiv_delBarCodifferentialSection]
  · rw [← LinearMap.mem_ker, ← LinearEquiv.map_ker_of_intertwine _ _ _ _
      (LinearMap.congr_fun (J.delBarLaplacian_comp_add_one_add_one o hkl (by omega))),
      J.ker_delBarSection_comp_add_comp o hJ hkl (by omega), and_comm]
    simp [← complexifiedFormSectionEquiv_delBarSection,
      ← complexifiedFormSectionEquiv_delBarCodifferentialSection]

include hJ in
/-- **The kernel of the Dolbeault Laplacian on functions.** On a compact oriented Riemannian
manifold of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the
metric at every point, a smooth complex-valued function `f` satisfies `Δ_∂bar f = 0` exactly when
`∂bar f = 0`. -/
theorem delBarLaplacian_eq_zero_iff_delBar_eq_zero (hl : 0 + l = 2 * d)
    {f : SmoothForm I₀ M ℂ 0} : J.delBarLaplacian o hl f = 0 ↔ J.delBar f = 0 := by
  rcases l with _ | l
  · -- On a point every one-form vanishes.
    simpa using (J.delBar f).eq_zero_of_finrank_lt (by rw [← o.card_eq, Fintype.card_fin]; omega)
  obtain ⟨σ, rfl⟩ := (complexifiedFormSectionEquiv I₀ M 0).surjective f
  rw [← LinearMap.mem_ker, ← LinearEquiv.map_ker_of_intertwine _ _ _ _
    (LinearMap.congr_fun (J.delBarLaplacian_comp_zero o hl (by omega))),
    J.ker_delBarCodifferentialSection_comp_delBarSection_zero o hJ (l := l) (by omega)]
  simp [← complexifiedFormSectionEquiv_delBarSection]

include hJ in
/-- Forms killed by the Dolbeault Laplacian are `∂bar`-closed. -/
theorem delBar_eq_zero_of_delBarLaplacian_eq_zero (hkl : k + l = 2 * d)
    {α : SmoothForm I₀ M ℂ k} (hα : J.delBarLaplacian o hkl α = 0) : J.delBar α = 0 := by
  rcases k with _ | k
  · exact (J.delBarLaplacian_eq_zero_iff_delBar_eq_zero o hJ hkl).1 hα
  · exact ((J.delBarLaplacian_eq_zero_iff o hJ hkl).1 hα).1

/-! ### The harmonic projection and the Green operator -/

/-- The **harmonic projection** of the Dolbeault Laplacian: on a compact oriented Riemannian
manifold of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the
metric at every point, the projection of the smooth complex-valued `k`-forms onto the harmonic
forms, the kernel of `Δ_∂bar`, along the range of `Δ_∂bar`
(`TauCeti.SmoothAlmostComplexStructure.isCompl_range_ker_delBarLaplacian`). -/
def delBarHarmonicProjection (hkl : k + l = 2 * d) :
    SmoothForm I₀ M ℂ k →ₗ[ℂ] SmoothForm I₀ M ℂ k :=
  (LinearMap.ker (J.delBarLaplacian o hkl)).projection (LinearMap.range (J.delBarLaplacian o hkl))
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl).symm

/-- The **Green operator** of the Dolbeault Laplacian: on a compact oriented Riemannian manifold of
real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at every
point, the group inverse `G = Δ_∂bar^#` of `Δ_∂bar` on the smooth complex-valued `k`-forms. It
vanishes on the harmonic forms and inverts `Δ_∂bar` on its range:
`Δ_∂bar G = G Δ_∂bar = 1 - H` for the harmonic projection `H`
(`TauCeti.SmoothAlmostComplexStructure.delBarHarmonicProjection`). -/
def delBarGreenOperator (hkl : k + l = 2 * d) : SmoothForm I₀ M ℂ k →ₗ[ℂ] SmoothForm I₀ M ℂ k :=
  (J.delBarLaplacian o hkl).groupInverse (J.isCompl_range_ker_delBarLaplacian o hJ hkl)

/-- The harmonic projection is the projection onto the kernel of `Δ_∂bar` along its range. -/
theorem delBarHarmonicProjection_def (hkl : k + l = 2 * d) :
    J.delBarHarmonicProjection o hJ hkl =
      (LinearMap.ker (J.delBarLaplacian o hkl)).projection
        (LinearMap.range (J.delBarLaplacian o hkl))
        (J.isCompl_range_ker_delBarLaplacian o hJ hkl).symm :=
  (rfl)

/-- The Green operator is the group inverse of `Δ_∂bar`. -/
theorem delBarGreenOperator_def (hkl : k + l = 2 * d) :
    J.delBarGreenOperator o hJ hkl =
      (J.delBarLaplacian o hkl).groupInverse (J.isCompl_range_ker_delBarLaplacian o hJ hkl) :=
  (rfl)

/-- The harmonic projection takes values in the harmonic forms: `Δ_∂bar (H α) = 0`. -/
@[simp]
theorem delBarLaplacian_delBarHarmonicProjection (hkl : k + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBarLaplacian o hkl (J.delBarHarmonicProjection o hJ hkl α) = 0 :=
  LinearMap.mem_ker.1 (Submodule.projection_apply_mem _ α)

/-- The harmonic projection fixes exactly the harmonic forms. -/
@[simp]
theorem delBarHarmonicProjection_eq_self_iff (hkl : k + l = 2 * d) {α : SmoothForm I₀ M ℂ k} :
    J.delBarHarmonicProjection o hJ hkl α = α ↔ J.delBarLaplacian o hkl α = 0 :=
  (Submodule.projection_eq_self_iff _ α).trans LinearMap.mem_ker

/-- The harmonic projection vanishes exactly on the range of the Dolbeault Laplacian. -/
@[simp]
theorem delBarHarmonicProjection_eq_zero_iff (hkl : k + l = 2 * d) {α : SmoothForm I₀ M ℂ k} :
    J.delBarHarmonicProjection o hJ hkl α = 0 ↔ α ∈ LinearMap.range (J.delBarLaplacian o hkl) :=
  Submodule.projection_apply_eq_zero_iff _

/-- **Characterization of the harmonic projection**: `H α` is the unique harmonic form `β` such
that `α - β` lies in the range of `Δ_∂bar`. -/
theorem delBarHarmonicProjection_eq_iff (hkl : k + l = 2 * d) {α β : SmoothForm I₀ M ℂ k} :
    J.delBarHarmonicProjection o hJ hkl α = β ↔
      J.delBarLaplacian o hkl β = 0 ∧ α - β ∈ LinearMap.range (J.delBarLaplacian o hkl) := by
  refine ⟨?_, fun ⟨hβ, hαβ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨J.delBarLaplacian_delBarHarmonicProjection o hJ hkl α, Submodule.sub_projection_mem _ α⟩
  · rw [← sub_add_cancel α β, map_add, (J.delBarHarmonicProjection_eq_zero_iff o hJ hkl).2 hαβ,
      (J.delBarHarmonicProjection_eq_self_iff o hJ hkl).2 hβ, zero_add]

/-- The harmonic projection is idempotent. -/
@[simp]
theorem delBarHarmonicProjection_delBarHarmonicProjection (hkl : k + l = 2 * d)
    (α : SmoothForm I₀ M ℂ k) :
    J.delBarHarmonicProjection o hJ hkl (J.delBarHarmonicProjection o hJ hkl α) =
      J.delBarHarmonicProjection o hJ hkl α :=
  (J.delBarHarmonicProjection_eq_self_iff o hJ hkl).2
    (J.delBarLaplacian_delBarHarmonicProjection o hJ hkl α)

/-- The range of the harmonic projection is the space of harmonic forms. -/
@[simp]
theorem range_delBarHarmonicProjection (hkl : k + l = 2 * d) :
    LinearMap.range (J.delBarHarmonicProjection o hJ hkl) =
      LinearMap.ker (J.delBarLaplacian o hkl) :=
  Submodule.range_projection _

/-- The kernel of the harmonic projection is the range of the Dolbeault Laplacian. -/
@[simp]
theorem ker_delBarHarmonicProjection (hkl : k + l = 2 * d) :
    LinearMap.ker (J.delBarHarmonicProjection o hJ hkl) =
      LinearMap.range (J.delBarLaplacian o hkl) :=
  Submodule.ker_projection _

/-- The harmonic projection kills the range of the Dolbeault Laplacian: `H (Δ_∂bar α) = 0`. -/
@[simp]
theorem delBarHarmonicProjection_delBarLaplacian (hkl : k + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBarHarmonicProjection o hJ hkl (J.delBarLaplacian o hkl α) = 0 :=
  (J.delBarHarmonicProjection_eq_zero_iff o hJ hkl).2 (LinearMap.mem_range_self _ α)

/-- **The Green operator inverts the Dolbeault Laplacian up to the harmonic part**:
`Δ_∂bar (G α) = α - H α`. -/
@[simp]
theorem delBarLaplacian_delBarGreenOperator (hkl : k + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBarLaplacian o hkl (J.delBarGreenOperator o hJ hkl α) =
      α - J.delBarHarmonicProjection o hJ hkl α :=
  LinearMap.apply_groupInverse_apply _ α

/-- **The Green operator is a left inverse of the Dolbeault Laplacian up to the harmonic part**:
`G (Δ_∂bar α) = α - H α`. -/
@[simp]
theorem delBarGreenOperator_delBarLaplacian (hkl : k + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBarGreenOperator o hJ hkl (J.delBarLaplacian o hkl α) =
      α - J.delBarHarmonicProjection o hJ hkl α :=
  LinearMap.groupInverse_apply_apply _ α

/-- The Green operator takes values in the kernel of the harmonic projection: `H (G α) = 0`. -/
@[simp]
theorem delBarHarmonicProjection_delBarGreenOperator (hkl : k + l = 2 * d)
    (α : SmoothForm I₀ M ℂ k) :
    J.delBarHarmonicProjection o hJ hkl (J.delBarGreenOperator o hJ hkl α) = 0 :=
  LinearMap.projection_groupInverse _ α

/-- **The Hodge decomposition `α = H α + Δ_∂bar (G α)`.** -/
theorem delBarHarmonicProjection_add_delBarLaplacian_delBarGreenOperator (hkl : k + l = 2 * d)
    (α : SmoothForm I₀ M ℂ k) :
    J.delBarHarmonicProjection o hJ hkl α +
      J.delBarLaplacian o hkl (J.delBarGreenOperator o hJ hkl α) = α := by
  rw [delBarLaplacian_delBarGreenOperator, add_sub_cancel]

/-- **Characterization of the Green operator**: `G α` is the unique smooth form `β` with
`H β = 0` and `Δ_∂bar β = α - H α`. -/
theorem delBarGreenOperator_eq_iff (hkl : k + l = 2 * d) {α β : SmoothForm I₀ M ℂ k} :
    J.delBarGreenOperator o hJ hkl α = β ↔
      J.delBarHarmonicProjection o hJ hkl β = 0 ∧
        J.delBarLaplacian o hkl β = α - J.delBarHarmonicProjection o hJ hkl α := by
  rw [delBarHarmonicProjection_eq_zero_iff]
  exact LinearMap.groupInverse_eq_iff _

/-- **The Green operator vanishes exactly on the harmonic forms.** -/
@[simp]
theorem delBarGreenOperator_eq_zero_iff (hkl : k + l = 2 * d) {α : SmoothForm I₀ M ℂ k} :
    J.delBarGreenOperator o hJ hkl α = 0 ↔ J.delBarLaplacian o hkl α = 0 :=
  LinearMap.groupInverse_apply_eq_zero_iff _

/-- The kernel of the Green operator is the space of harmonic forms. -/
@[simp]
theorem ker_delBarGreenOperator (hkl : k + l = 2 * d) :
    LinearMap.ker (J.delBarGreenOperator o hJ hkl) = LinearMap.ker (J.delBarLaplacian o hkl) :=
  LinearMap.ker_groupInverse _

/-- The range of the Green operator is the range of the Dolbeault Laplacian. -/
@[simp]
theorem range_delBarGreenOperator (hkl : k + l = 2 * d) :
    LinearMap.range (J.delBarGreenOperator o hJ hkl) =
      LinearMap.range (J.delBarLaplacian o hkl) :=
  LinearMap.range_groupInverse _

/-- The Green operator kills the harmonic part: `G (H α) = 0`. -/
@[simp]
theorem delBarGreenOperator_delBarHarmonicProjection (hkl : k + l = 2 * d)
    (α : SmoothForm I₀ M ℂ k) :
    J.delBarGreenOperator o hJ hkl (J.delBarHarmonicProjection o hJ hkl α) = 0 :=
  (J.delBarGreenOperator_eq_zero_iff o hJ hkl).2
    (J.delBarLaplacian_delBarHarmonicProjection o hJ hkl α)

/-- Harmonic forms are `∂bar`-closed: `∂bar (H α) = 0`. -/
@[simp]
theorem delBar_delBarHarmonicProjection (hkl : k + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBar (J.delBarHarmonicProjection o hJ hkl α) = 0 :=
  J.delBar_eq_zero_of_delBarLaplacian_eq_zero o hJ hkl
    (J.delBarLaplacian_delBarHarmonicProjection o hJ hkl α)

/-- Harmonic forms are killed by `∂bar*`: `∂bar* (H α) = 0`. -/
@[simp]
theorem delBarCodifferential_delBarHarmonicProjection (hkl : k + 1 + l = 2 * d)
    (α : SmoothForm I₀ M ℂ (k + 1)) :
    J.delBarCodifferential o hkl (J.delBarHarmonicProjection o hJ hkl α) = 0 :=
  ((J.delBarLaplacian_eq_zero_iff o hJ hkl).1
    (J.delBarLaplacian_delBarHarmonicProjection o hJ hkl α)).2

/-- **The Hodge decomposition with explicit components.** On a compact oriented Riemannian manifold
of real dimension `2d`, with a smooth almost complex structure `J` skew-adjoint for the metric at
every point, every smooth complex-valued `(k + 1)`-form, `0 < k + 1 < 2d`, is
`α = H α + ∂bar (∂bar* (G α)) + ∂bar* (∂bar (G α))`: a harmonic, a `∂bar`-exact and a
`∂bar*`-exact form. -/
theorem delBarHarmonicProjection_add_delBar_add_delBarCodifferential
    (hkl : k + 1 + (l + 1) = 2 * d) (hkl' : k + 1 + 1 + l = 2 * d)
    (α : SmoothForm I₀ M ℂ (k + 1)) :
    J.delBarHarmonicProjection o hJ hkl α +
        J.delBar (J.delBarCodifferential o hkl (J.delBarGreenOperator o hJ hkl α)) +
      J.delBarCodifferential o hkl' (J.delBar (J.delBarGreenOperator o hJ hkl α)) = α := by
  conv_rhs => rw [← J.delBarHarmonicProjection_add_delBarLaplacian_delBarGreenOperator o hJ hkl α,
    J.delBarLaplacian_add_one_add_one o hkl hkl']
  abel

/-! ### Types -/

omit [T2Space M] [CompactSpace M] in
include hJ in
/-- The Dolbeault Laplacian commutes with the type projections, as linear maps. -/
private theorem delBarLaplacian_comp_typeProjection (hkl : k + l = 2 * d) (p q : ℕ) :
    J.delBarLaplacian o hkl ∘ₗ J.typeProjection p q =
      J.typeProjection p q ∘ₗ J.delBarLaplacian o hkl :=
  LinearMap.ext fun α ↦ (J.typeProjection_delBarLaplacian o hkl hJ p q α).symm

/-- **The harmonic projection preserves types**: the type-`(p,q)` component of `H α` is the
harmonic projection of the type-`(p,q)` component of `α`. -/
theorem typeProjection_delBarHarmonicProjection (hkl : k + l = 2 * d) (p q : ℕ)
    (α : SmoothForm I₀ M ℂ k) :
    J.typeProjection p q (J.delBarHarmonicProjection o hJ hkl α) =
      J.delBarHarmonicProjection o hJ hkl (J.typeProjection p q α) :=
  (LinearMap.congr_fun (LinearMap.projection_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl) (J.isCompl_range_ker_delBarLaplacian o hJ hkl)
    (J.delBarLaplacian_comp_typeProjection o hJ hkl p q)) α).symm

/-- **The Green operator preserves types**: the type-`(p,q)` component of `G α` is the Green
operator applied to the type-`(p,q)` component of `α`. -/
theorem typeProjection_delBarGreenOperator (hkl : k + l = 2 * d) (p q : ℕ)
    (α : SmoothForm I₀ M ℂ k) :
    J.typeProjection p q (J.delBarGreenOperator o hJ hkl α) =
      J.delBarGreenOperator o hJ hkl (J.typeProjection p q α) :=
  (LinearMap.congr_fun (LinearMap.groupInverse_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl) (J.isCompl_range_ker_delBarLaplacian o hJ hkl)
    (J.delBarLaplacian_comp_typeProjection o hJ hkl p q)) α).symm

variable {J} in
/-- The harmonic projection of a form of type `(p,q)` has type `(p,q)`. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.delBarHarmonicProjection (hkl : k + l = 2 * d)
    {p q : ℕ} {α : SmoothForm I₀ M ℂ k} (hα : α.IsOfType J p q) :
    (J.delBarHarmonicProjection o hJ hkl α).IsOfType J p q := by
  rw [SmoothForm.isOfType_iff_typeProjection_eq] at hα ⊢
  exact ⟨hα.1, by rw [J.typeProjection_delBarHarmonicProjection o hJ hkl, hα.2]⟩

variable {J} in
/-- The Green operator sends forms of type `(p,q)` to forms of type `(p,q)`. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.delBarGreenOperator (hkl : k + l = 2 * d)
    {p q : ℕ} {α : SmoothForm I₀ M ℂ k} (hα : α.IsOfType J p q) :
    (J.delBarGreenOperator o hJ hkl α).IsOfType J p q := by
  rw [SmoothForm.isOfType_iff_typeProjection_eq] at hα ⊢
  exact ⟨hα.1, by rw [J.typeProjection_delBarGreenOperator o hJ hkl, hα.2]⟩

/-! ### Complex manifolds -/

section Integrable

variable (hN : J.nijenhuis = 0)

include hN in
/-- **The Green operator commutes with `∂bar`** on a complex manifold: `G (∂bar α) = ∂bar (G α)`. -/
theorem delBarGreenOperator_delBar (hkl : k + 1 + l = 2 * d) (hkl' : k + (l + 1) = 2 * d)
    (α : SmoothForm I₀ M ℂ k) :
    J.delBarGreenOperator o hJ hkl (J.delBar α) = J.delBar (J.delBarGreenOperator o hJ hkl' α) :=
  LinearMap.congr_fun (LinearMap.groupInverse_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl') (J.isCompl_range_ker_delBarLaplacian o hJ hkl)
    (LinearMap.ext (J.delBarLaplacian_delBar_of_nijenhuis_eq_zero hN o hkl hkl'))) α

include hN in
/-- **The Green operator commutes with `∂bar*`** on a complex manifold:
`G (∂bar* β) = ∂bar* (G β)`. -/
theorem delBarGreenOperator_delBarCodifferential (hkl : k + 1 + l = 2 * d)
    (hkl' : k + (l + 1) = 2 * d) (β : SmoothForm I₀ M ℂ (k + 1)) :
    J.delBarGreenOperator o hJ hkl' (J.delBarCodifferential o hkl β) =
      J.delBarCodifferential o hkl (J.delBarGreenOperator o hJ hkl β) :=
  LinearMap.congr_fun (LinearMap.groupInverse_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl) (J.isCompl_range_ker_delBarLaplacian o hJ hkl')
    (LinearMap.ext (J.delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero hN o hkl hkl'))) β

include hN in
/-- **The harmonic projection kills `∂bar`-exact forms** on a complex manifold: `H (∂bar α) = 0`,
since `H (∂bar α) = ∂bar (H α)` and harmonic forms are `∂bar`-closed. -/
@[simp]
theorem delBarHarmonicProjection_delBar (hkl : k + 1 + l = 2 * d) (α : SmoothForm I₀ M ℂ k) :
    J.delBarHarmonicProjection o hJ hkl (J.delBar α) = 0 := by
  have hkl' : k + (l + 1) = 2 * d := by omega
  refine (LinearMap.congr_fun (LinearMap.projection_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl') (J.isCompl_range_ker_delBarLaplacian o hJ hkl)
    (LinearMap.ext (J.delBarLaplacian_delBar_of_nijenhuis_eq_zero hN o hkl hkl'))) α).trans ?_
  exact J.delBar_delBarHarmonicProjection o hJ hkl' α

include hN in
/-- **The harmonic projection kills `∂bar*`-exact forms** on a complex manifold:
`H (∂bar* β) = 0`, since `H (∂bar* β) = ∂bar* (H β)` and harmonic forms are killed by `∂bar*`. -/
@[simp]
theorem delBarHarmonicProjection_delBarCodifferential (hkl : k + 1 + l = 2 * d)
    (hkl' : k + (l + 1) = 2 * d) (β : SmoothForm I₀ M ℂ (k + 1)) :
    J.delBarHarmonicProjection o hJ hkl' (J.delBarCodifferential o hkl β) = 0 := by
  refine (LinearMap.congr_fun (LinearMap.projection_comp_of_comp_eq
    (J.isCompl_range_ker_delBarLaplacian o hJ hkl) (J.isCompl_range_ker_delBarLaplacian o hJ hkl')
    (LinearMap.ext
      (J.delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero hN o hkl hkl'))) β).trans ?_
  exact J.delBarCodifferential_delBarHarmonicProjection o hJ hkl β

include hN in
/-- **The Green operator chooses `∂bar`-primitives.** On a compact oriented Riemannian manifold of
real dimension `2d`, with an integrable almost complex structure `J` skew-adjoint for the metric at
every point, every `∂bar`-closed smooth complex-valued `(k + 1)`-form `α` satisfies
`∂bar (∂bar* (G α)) = α - H α`. So `α` and its harmonic part `H α` differ by a `∂bar`-exact form:
they have the same Dolbeault class. -/
theorem delBar_delBarCodifferential_delBarGreenOperator_of_delBar_eq_zero
    (hkl : k + 1 + l = 2 * d) {α : SmoothForm I₀ M ℂ (k + 1)} (hα : J.delBar α = 0) :
    J.delBar (J.delBarCodifferential o hkl (J.delBarGreenOperator o hJ hkl α)) =
      α - J.delBarHarmonicProjection o hJ hkl α := by
  rw [← J.delBarLaplacian_delBarGreenOperator o hJ hkl]
  rcases l with _ | l
  · rw [delBarLaplacian_add_one_zero]
  · -- `∂bar (G α) = G (∂bar α) = 0`, so only `∂bar ∂bar* (G α)` is left of `Δ_∂bar (G α)`.
    rw [J.delBarLaplacian_add_one_add_one o hkl (by omega),
      ← J.delBarGreenOperator_delBar o hJ hN (by omega) hkl, hα, map_zero, map_zero, zero_add]

end Integrable

end SmoothAlmostComplexStructure

end TauCeti
