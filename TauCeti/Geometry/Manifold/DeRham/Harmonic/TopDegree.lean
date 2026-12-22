/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The harmonic projection, Green operator and primitive selector in the top degree

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of dimension
`m = k + 1 ≥ 1`. The Green operator and the primitive selector of
`TauCeti.Geometry.Manifold.DeRham.Harmonic.Green` are built in the intermediate degrees. This file
builds them on the top-degree forms, where every form is closed and the Hodge Laplacian is
`Δ = dd*`, so that together they give a primitive selector `S = d* ∘ G` on smooth forms of every
positive degree. In dimension two this is the degree in which Moser's argument deforms area forms.

**The harmonic projection.** Every top form `φ` is closed, and by the Hodge theorem its de Rham
class has exactly one harmonic representative. The **harmonic projection**
`H : Ωᵐ(M) → ℋᵐ(M)` (`TauCeti.harmonicProjectionTop`) sends `φ` to that representative, so `H φ`
is the unique harmonic form with `φ - H φ` exact (`TauCeti.harmonicProjectionTop_eq_iff`), and `H`
vanishes exactly on the exact forms (`TauCeti.ker_harmonicProjectionTop`). An exact form is
orthogonal to the coclosed, in particular to the harmonic, forms, so `H` is the orthogonal
projection onto the harmonic forms for the pairing `∫_M ⟨α, β⟩ vol`
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`). It preserves integrals,
`∫_M H φ = ∫_M φ` (`TauCeti.integralTopForm_harmonicProjectionTop`). On a connected manifold the
harmonic top forms are the constant multiples of the volume form
(`TauCeti.mem_harmonicForms_top_iff_of_preconnectedSpace`), so this determines `H φ`.

**The Poisson equation.** An exact top form `η = dα` is `Δβ = dd*β` for a top form `β`
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`). Indeed, by the Hodge decomposition
in the degree `m - 1` (`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`, or
`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero` when `m = 1`), `α` is a closed form plus a
coexact form `d*β`, so `dα = dd*β`.

**The Green operator and the primitive selector.** Hence `Δ` restricts to a linear automorphism
of the forms with zero harmonic projection, and the **Green operator** `G`
(`TauCeti.greenOperatorTop`) is its inverse applied to `φ - H φ`: `G φ` is the unique top form
with `H (G φ) = 0` and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperatorTop_eq_iff`). The **primitive
selector** `S = d* ∘ G` (`TauCeti.primitiveSelectorTop`) sends top forms to coexact forms of degree
`m - 1`, with `d (S φ) = dd*Gφ = ΔGφ = φ - H φ` (`TauCeti.mextDerivₗ_primitiveSelectorTop`). So it
is a linear right inverse of the exterior derivative on exact forms
(`TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`), and `S η` is the only coexact
primitive of an exact form `η` (`TauCeti.primitiveSelectorTop_eq_of_mem_coexactForms`).
The Green operators of the two top degrees commute with `d` and `d*`:
`G (dα) = d (G α)` and `G (d*β) = d* (G β)` (`TauCeti.greenOperatorTop_mextDerivₗ`,
`TauCeti.greenOperator_codifferential_eq_codifferential_greenOperatorTop`).

**On sections.** Read on the smooth sections of the form bundles, as the Hodge Laplacian
`TauCeti.hodgeLaplacianSection` and the codifferential `TauCeti.codifferentialSection` are, the
Green operator and the primitive selector are `TauCeti.greenOperatorTopSection` and
`TauCeti.primitiveSelectorTopSection`. There `G` commutes with `Δ`, and `Δ G Δ = Δ` and
`G Δ G = G`, so `G` is the group inverse `Δ^#` of `Δ`
(`TauCeti.groupInverse_hodgeLaplacianSection_top`). In this form the complexifications of `G` and
of `S` are classical pseudodifferential operators of orders `-2` and `-1`
(`complexifyLinearMap_greenOperatorTopSection_mem_sectionClassicalPseudodifferentialOperators`,
`complexifyLinearMap_primitiveSelectorTopSection_mem_sectionClassicalPseudodifferentialOperators`
in the namespace `TauCeti`, in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Ends`).

**The `L²` classes.** The `L²` realization of `Δ = dd*` on top forms is `(d*_w)† d*_w`, for the
weak codifferential `d*_w` (`TauCeti.L2Form.weakCodifferential`), and its kernel consists of the
weakly coclosed forms. A smooth top form is weakly coclosed exactly when it is harmonic
(`TauCeti.toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms`), and exact forms are
orthogonal to the weakly coclosed forms. So the `L²` class of `H φ` is the orthogonal projection of
the class of `φ` onto the weakly coclosed forms (`TauCeti.toL2Form_harmonicProjectionTop`), and the
class of `G φ` is orthogonal to them and is sent by `(d*_w)† d*_w` to the class of `φ - H φ`
(`TauCeti.toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential`,
`TauCeti.toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential`).

## Main definitions

* `TauCeti.harmonicProjectionTop`: the harmonic projection of top forms.
* `TauCeti.greenOperatorTop`: the Green operator of the Hodge Laplacian on top forms.
* `TauCeti.primitiveSelectorTop`: the primitive selector `S = d* ∘ G` on top forms.
* `TauCeti.greenOperatorTopSection`, `TauCeti.primitiveSelectorTopSection`: the same operators on
  the smooth sections of the form bundles.

## Main results

* `TauCeti.harmonicProjectionTop_eq_iff`, `TauCeti.sub_harmonicProjectionTop_mem_exactForms`:
  `H φ` is the harmonic form cohomologous to `φ`.
* `TauCeti.harmonicProjectionTop_eq_harmonicProjectionTop_iff`: cohomologous top forms are those
  with the same harmonic projection.
* `TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`: `φ - H φ` is orthogonal to
  the harmonic forms.
* `TauCeti.integralTopForm_harmonicProjectionTop`: `∫_M H φ = ∫_M φ`.
* `TauCeti.coe_harmonicProjectionTop_eq_smul`: on a connected manifold,
  `H φ = (∫_M φ / ∫_M vol) vol`.
* `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjectionTop`: the Poisson equation `Δβ = φ` is
  solvable exactly when `φ` is exact.
* `TauCeti.hodgeLaplacian_greenOperatorTop`, `TauCeti.harmonicProjectionTop_greenOperatorTop`,
  `TauCeti.greenOperatorTop_eq_iff`: `Δ (G φ) = φ - H φ` and `H (G φ) = 0`, which characterize
  `G φ`.
* `TauCeti.mextDerivₗ_primitiveSelectorTop`,
  `TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`: `d (S φ) = φ - H φ`, and
  `d (S η) = η` for exact `η`.
* `TauCeti.primitiveSelectorTop_eq_of_mem_coexactForms`: `S η` is the unique coexact primitive of
  an exact form `η`.
* `TauCeti.groupInverse_hodgeLaplacianSection_top`: on sections, `G` is the group inverse of `Δ`.
* `TauCeti.toL2Form_harmonicProjectionTop`: the `L²` class of `H φ` is the orthogonal projection
  of the class of `φ` onto the weakly coclosed forms.
* `TauCeti.toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential`,
  `TauCeti.toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential`: the `L²` class of
  `G φ` is the `L²` solution of `Δ w = φ - H φ` orthogonal to the harmonic top forms.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.10 (the Green operator).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press
  (2017), §3.2 (Moser's argument).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hk : k + 1 + 0 = m)

/-! ### The harmonic projection -/

/-- **The harmonic projection** of smooth top forms on a compact oriented Riemannian manifold
without boundary: the harmonic representative of the de Rham class of a top form, which is closed.
It is the orthogonal projection onto the harmonic forms
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`). -/
def harmonicProjectionTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] harmonicForms o hk :=
  (harmonicFormsEquivDeRhamCohomology o hk).symm.toLinearMap ∘ₗ
    deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) ∘ₗ
      LinearMap.codRestrict _ LinearMap.id (mem_closedForms_top o hk.ge)

/-- The inverse of the Hodge isomorphism sends the de Rham class of a top form to its harmonic
projection. -/
@[simp]
theorem harmonicFormsEquivDeRhamCohomology_symm_mk_top
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    (harmonicFormsEquivDeRhamCohomology o hk).symm
        (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ) =
      harmonicProjectionTop o hk φ := by
  rw [harmonicProjectionTop, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  -- `codRestrict` sends `↑φ` back to `φ`.
  exact congrArg _ (congrArg _
    (Subtype.ext ((LinearMap.codRestrict_apply _ _ _).trans (LinearMap.id_apply _)).symm))

/-- **The harmonic projection of a top form represents its de Rham class.** -/
theorem harmonicForms.toDeRhamCohomology_harmonicProjectionTop
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    harmonicForms.toDeRhamCohomology o hk (harmonicProjectionTop o hk φ) =
      deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ := by
  rw [← harmonicFormsEquivDeRhamCohomology_symm_mk_top, ← harmonicFormsEquivDeRhamCohomology_apply,
    LinearEquiv.apply_symm_apply]

/-- **Characterization of the harmonic projection**: `H φ` is the harmonic form `η` such that
`φ - η` is exact. -/
theorem harmonicProjectionTop_eq_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    {η : harmonicForms o hk} :
    harmonicProjectionTop o hk φ = η ↔
      φ - η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have h :=
    harmonicForms.toDeRhamCohomology_harmonicProjectionTop o hk ⟨φ, mem_closedForms_top o hk.ge φ⟩
  rw [Subtype.coe_mk] at h
  rw [← (harmonicForms.toDeRhamCohomology_injective o hk).eq_iff, h,
    harmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff]

/-- **A top form differs from its harmonic projection by an exact form.** -/
theorem sub_harmonicProjectionTop_mem_exactForms
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    φ - harmonicProjectionTop o hk φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  (harmonicProjectionTop_eq_iff o hk).1 rfl

/-- **Cohomologous top forms have the same harmonic projection**, and conversely. -/
theorem harmonicProjectionTop_eq_harmonicProjectionTop_iff
    {φ ψ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjectionTop o hk φ = harmonicProjectionTop o hk ψ ↔
      φ - ψ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have h := sub_harmonicProjectionTop_mem_exactForms o hk ψ
  rw [harmonicProjectionTop_eq_iff]
  exact ⟨fun h' ↦ by simpa only [sub_sub_sub_cancel_right] using sub_mem h' h,
    fun h' ↦ by simpa only [sub_add_sub_cancel] using add_mem h' h⟩

/-- **The harmonic projection is the identity on harmonic forms.** -/
@[simp]
theorem harmonicProjectionTop_coe (α : harmonicForms o hk) :
    harmonicProjectionTop o hk α = α :=
  (harmonicProjectionTop_eq_iff o hk).2 (by rw [sub_self]; exact zero_mem _)

/-- **The harmonic projection fixes harmonic forms**, read as smooth forms. -/
theorem coe_harmonicProjectionTop_of_mem {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ harmonicForms o hk) :
    (harmonicProjectionTop o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = φ :=
  congrArg Subtype.val (harmonicProjectionTop_coe o hk ⟨φ, hφ⟩)

/-- The harmonic projection is onto the harmonic forms. -/
theorem harmonicProjectionTop_surjective : Function.Surjective (harmonicProjectionTop o hk) :=
  fun α ↦ ⟨α, harmonicProjectionTop_coe o hk α⟩

/-- **Harmonic projections are harmonic**: `Δ (H φ) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjectionTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hk (harmonicProjectionTop o hk φ) = 0 :=
  (mem_harmonicForms o hk _).1 (Submodule.coe_mem _)

/-- **The harmonic projection vanishes exactly on the exact forms.** -/
theorem harmonicProjectionTop_eq_zero_iff
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjectionTop o hk φ = 0 ↔ φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  rw [harmonicProjectionTop_eq_iff, Submodule.coe_zero, sub_zero]

/-- The kernel of the harmonic projection is the space of exact forms. -/
theorem ker_harmonicProjectionTop :
    LinearMap.ker (harmonicProjectionTop o hk) = exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  Submodule.ext fun _ ↦ harmonicProjectionTop_eq_zero_iff o hk

/-- **Exact forms have zero harmonic projection.** -/
@[simp]
theorem harmonicProjectionTop_mextDerivₗ (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    harmonicProjectionTop o hk (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k α) = 0 :=
  (harmonicProjectionTop_eq_zero_iff o hk).2 ((exactForms_succ _ k).ge ⟨α, rfl⟩)

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ β) = H (d (d*β)) = 0`. -/
@[simp]
theorem harmonicProjectionTop_hodgeLaplacian
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (SmoothForm.hodgeLaplacian o hk β) = 0 := by
  rw [SmoothForm.hodgeLaplacian_add_one_zero, harmonicProjectionTop_mextDerivₗ]

/-- The remainder `β - H β` has zero harmonic projection. -/
@[simp]
theorem harmonicProjectionTop_sub_harmonicProjectionTop
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (β - harmonicProjectionTop o hk β) = 0 := by
  rw [LinearMap.map_sub, harmonicProjectionTop_coe, sub_self]

/-- **`φ - H φ` is orthogonal to the harmonic forms**: for every smooth top form `φ` and harmonic
top form `η`, `∫_M ⟨φ - H φ, η⟩ vol = 0`. So the harmonic projection is the orthogonal projection
onto the harmonic forms. -/
theorem integralTopForm_inner_sub_harmonicProjectionTop_eq_zero
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) (η : harmonicForms o hk) :
    integralTopForm o (fun x ↦ alternatingFormInner
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
      ((φ - harmonicProjectionTop o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x)
      ((η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x) •
        riemannianVolumeForm o x) = 0 := by
  obtain ⟨α, hα⟩ := (exactForms_succ _ k).le (sub_harmonicProjectionTop_mem_exactForms o hk φ)
  rw [← hα]
  exact SmoothForm.integralTopForm_inner_mextDeriv_eq_zero_of_codifferential_eq_zero o hk α
    (codifferential_eq_zero_of_mem_harmonicForms o hk η.property)
    (.inl (by simp [compactlySupportedForms_eq_top]))

/-- **The harmonic projection preserves integrals**: `∫_M H φ = ∫_M φ`, since `φ - H φ` is exact
and exact top forms have integral zero. On a connected manifold, `H φ` is therefore the constant
multiple of the volume form with the same integral as `φ`. -/
@[simp]
theorem integralTopForm_harmonicProjectionTop
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1)))
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    integralTopForm o
        (harmonicProjectionTop o rfl φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val =
      integralTopForm o φ.val := by
  obtain ⟨α, hα⟩ := (exactForms_succ _ k).le (sub_harmonicProjectionTop_mem_exactForms o rfl φ)
  have h := SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o α
  rw [hα, map_sub, sub_eq_zero, SmoothForm.integralTopFormₗ_apply,
    SmoothForm.integralTopFormₗ_apply] at h
  exact h.symm

/-! ### The Poisson equation -/

/-- A form of degree `m - 1` is a closed form plus a coexact form `d*β`, by the Hodge decomposition
in degree `m - 1`, or in degree zero when `m = 1`. -/
private theorem exists_sub_codifferential_mem_closedForms
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      α - SmoothForm.codifferential o hk β ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M k := by
  rcases k with _ | k
  · -- In dimension one, `α = h + d*β` with `h` a harmonic, hence closed, function.
    have hl : 0 + (0 + 1) = m := by omega
    obtain ⟨h, hh, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_coexactForms_eq_top_zero o hl).ge (Submodule.mem_top (x := α)))
    obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1 hc
    exact ⟨β, by simpa using harmonicForms_le_closedForms o _ hh⟩
  · -- Otherwise `α = h + dγ + d*β` by the Hodge decomposition in the intermediate degree `m - 1`.
    have hl : k + 1 + (0 + 1) = m := by omega
    obtain ⟨hd, hhd, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((harmonicForms_sup_exactForms_sup_coexactForms_eq_top o hl).ge
        (Submodule.mem_top (x := α)))
    obtain ⟨β, rfl⟩ := (mem_coexactForms_add_one o hl c).1 hc
    refine ⟨β, ?_⟩
    rw [add_sub_cancel_right]
    exact sup_le (harmonicForms_le_closedForms o _)
      (exactForms_le_closedForms 𝓘(ℝ, CoordinateSpace n) (k + 1)) hhd

/-- **Solvability of the Poisson equation for top forms.** On a compact oriented Riemannian
manifold without boundary, a smooth top form is the Hodge Laplacian `Δβ = dd*β` of a smooth top
form exactly when its harmonic projection vanishes, that is when it is exact. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjectionTop :
    LinearMap.range (SmoothForm.hodgeLaplacian o hk) =
      LinearMap.ker (harmonicProjectionTop o hk) := by
  refine le_antisymm ?_ fun η hη ↦ ?_
  · rintro _ ⟨β, rfl⟩
    exact harmonicProjectionTop_hodgeLaplacian o hk β
  · -- `η = dα` and `α - d*β` is closed, so `η = dd*β = Δβ`.
    obtain ⟨α, rfl⟩ := (exactForms_succ _ k).le ((harmonicProjectionTop_eq_zero_iff o hk).1 hη)
    obtain ⟨β, hβ⟩ := exists_sub_codifferential_mem_closedForms o hk α
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, sub_eq_zero] at hβ
    exact ⟨β, by rw [SmoothForm.hodgeLaplacian_add_one_zero, hβ]⟩

/-- **The Poisson equation for top forms**: for every smooth top form `φ` there is a smooth top
form `β` with `Δβ = φ - H φ`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjectionTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      SmoothForm.hodgeLaplacian o hk β = φ - harmonicProjectionTop o hk φ :=
  (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk).ge
    (harmonicProjectionTop_sub_harmonicProjectionTop o hk φ)

/-- **A top form with zero harmonic projection and zero Hodge Laplacian vanishes**: such a form is
harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionTop_eq_zero
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hΔ : SmoothForm.hodgeLaplacian o hk β = 0) (hH : harmonicProjectionTop o hk β = 0) :
    β = 0 := by
  rw [← coe_harmonicProjectionTop_of_mem o hk ((mem_harmonicForms o hk β).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The Green operator -/

/-- **The Green operator** of the Hodge Laplacian on smooth top forms of a compact oriented
Riemannian manifold without boundary: `G φ` is the unique smooth top form with zero harmonic
projection and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperatorTop_eq_iff`). It is the Green operator
`LinearMap.greenOperator` of `Δ` relative to the harmonic projection. -/
def greenOperatorTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) :=
  (SmoothForm.hodgeLaplacian o hk).greenOperator (harmonicProjectionTop o hk)
    (fun _ ↦ coe_harmonicProjectionTop_of_mem o hk)
    (Submodule.ext fun φ ↦ LinearMap.mem_ker.trans (mem_harmonicForms o hk φ).symm)
    (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk)

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G φ) = φ - H φ`. -/
@[simp]
theorem hodgeLaplacian_greenOperatorTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hk (greenOperatorTop o hk φ) =
      φ - harmonicProjectionTop o hk φ :=
  LinearMap.apply_greenOperator _ _ _ _ _ φ

/-- **The Green operator takes values orthogonal to the harmonic forms**: `H (G φ) = 0`. -/
@[simp]
theorem harmonicProjectionTop_greenOperatorTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (greenOperatorTop o hk φ) = 0 :=
  LinearMap.apply_greenOperator_eq_zero _ _ _ _ _ φ

/-- **The Hodge decomposition `φ = H φ + Δ (G φ)` of a top form.** -/
theorem harmonicProjectionTop_add_hodgeLaplacian_greenOperatorTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk φ +
      SmoothForm.hodgeLaplacian o hk (greenOperatorTop o hk φ) = φ := by
  rw [hodgeLaplacian_greenOperatorTop, add_sub_cancel]

/-- **Characterization of the Green operator**: `G φ` is the unique smooth top form `β` with zero
harmonic projection and `Δβ = φ - H φ`. -/
theorem greenOperatorTop_eq_iff {φ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperatorTop o hk φ = β ↔
      harmonicProjectionTop o hk β = 0 ∧
        SmoothForm.hodgeLaplacian o hk β = φ - harmonicProjectionTop o hk φ :=
  LinearMap.greenOperator_eq_iff _ _ _ _ _

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic forms**:
`G (Δ β) = β - H β`. -/
@[simp]
theorem greenOperatorTop_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperatorTop o hk (SmoothForm.hodgeLaplacian o hk β) =
      β - harmonicProjectionTop o hk β :=
  LinearMap.greenOperator_apply_apply _ _ _ _ _ β

/-- **The Green operator vanishes exactly on the harmonic forms.** -/
theorem greenOperatorTop_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperatorTop o hk φ = 0 ↔ φ ∈ harmonicForms o hk :=
  LinearMap.greenOperator_eq_zero_iff _ _ _ _ _

/-- The Green operator kills harmonic forms. -/
@[simp]
theorem greenOperatorTop_coe (α : harmonicForms o hk) :
    greenOperatorTop o hk (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 :=
  (greenOperatorTop_eq_zero_iff o hk).2 α.property

/-- The kernel of the Green operator is the space of harmonic forms. -/
theorem ker_greenOperatorTop : LinearMap.ker (greenOperatorTop o hk) = harmonicForms o hk :=
  LinearMap.ker_greenOperator _ _ _ _ _

/-- The range of the Green operator is the kernel of the harmonic projection, the exact top
forms. -/
theorem range_greenOperatorTop :
    LinearMap.range (greenOperatorTop o hk) = LinearMap.ker (harmonicProjectionTop o hk) :=
  LinearMap.range_greenOperator _ _ _ _ _

section Intermediate

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- **The Green operator commutes with the exterior derivative into the top degree**:
`G (dα) = d (G α)` for a form `α` of the intermediate degree `m - 1`. -/
theorem greenOperatorTop_mextDerivₗ {j : ℕ} (hj : j + 1 + 1 + 0 = m) (hj' : j + 1 + (0 + 1) = m)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (j + 1)) :
    greenOperatorTop o hj (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) α) =
      mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) (greenOperator o hj hj' α) := by
  refine (greenOperatorTop_eq_iff o hj).2 ⟨harmonicProjectionTop_mextDerivₗ o hj _, ?_⟩
  -- `Δ (d G α) = d (Δ G α) = d (α - H α) = dα`, since harmonic forms are closed.
  have hH : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (j + 1) (harmonicProjection o hj hj' α) = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1
      (harmonicForms_le_closedForms o hj' (Submodule.coe_mem _))
  rw [SmoothForm.hodgeLaplacian_mextDerivₗ o hj hj']
  simp [hH]

/-- **The Green operator commutes with the codifferential out of the top degree**:
`G (d*β) = d* (G β)` for a top form `β`, when `m - 1` is an intermediate degree. -/
theorem greenOperator_codifferential_eq_codifferential_greenOperatorTop {j : ℕ}
    (hj : j + 1 + 1 + 0 = m) (hj' : j + 1 + (0 + 1) = m)
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (j + 1 + 1)) :
    greenOperator o hj hj' (SmoothForm.codifferential o hj β) =
      SmoothForm.codifferential o hj (greenOperatorTop o hj β) := by
  refine (greenOperator_eq_iff o hj hj').2 ⟨harmonicProjection_codifferential o hj hj' _, ?_⟩
  -- `Δ (d* G β) = d* (Δ G β) = d* (β - H β) = d*β`, since harmonic forms are coclosed.
  have hH : SmoothForm.codifferential o hj (harmonicProjectionTop o hj β) = 0 :=
    codifferential_eq_zero_of_mem_harmonicForms o hj (Submodule.coe_mem _)
  rw [SmoothForm.hodgeLaplacian_codifferential o hj hj']
  simp [hH]

end Intermediate

/-! ### The primitive selector -/

/-- **The primitive selector** `S = d* ∘ G`, from smooth top forms to coexact forms of degree
`m - 1` on a compact oriented Riemannian manifold without boundary. It is a linear right inverse of
the exterior derivative on exact forms
(`TauCeti.mextDerivₗ_primitiveSelectorTop_of_mem_exactForms`). -/
def primitiveSelectorTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k :=
  SmoothForm.codifferential o hk ∘ₗ greenOperatorTop o hk

/-- The primitive selector is `S φ = d* (G φ)`. -/
theorem primitiveSelectorTop_apply (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelectorTop o hk φ = SmoothForm.codifferential o hk (greenOperatorTop o hk φ) :=
  (rfl)

/-- The primitive selector takes coexact values. -/
theorem primitiveSelectorTop_mem_coexactForms (hk' : k + (0 + 1) = m)
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    primitiveSelectorTop o hk φ ∈ coexactForms o hk' :=
  (mem_coexactForms_add_one o hk' _).2 ⟨_, (primitiveSelectorTop_apply o hk φ).symm⟩

/-- The primitive selector kills harmonic forms. -/
@[simp]
theorem primitiveSelectorTop_coe (α : harmonicForms o hk) :
    primitiveSelectorTop o hk (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 := by
  rw [primitiveSelectorTop_apply, greenOperatorTop_coe, map_zero]

/-- **The primitive selector of a top form**: `d (S φ) = dd*Gφ = Δ (G φ) = φ - H φ`. -/
@[simp]
theorem mextDerivₗ_primitiveSelectorTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk φ) =
      φ - harmonicProjectionTop o hk φ := by
  rw [primitiveSelectorTop_apply, ← SmoothForm.hodgeLaplacian_add_one_zero,
    hodgeLaplacian_greenOperatorTop]

/-- **The primitive selector is a right inverse of `d` on exact forms**: if the top form `η` is
exact, then `d (S η) = η`. -/
theorem mextDerivₗ_primitiveSelectorTop_of_mem_exactForms
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hη : η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk η) = η := by
  rw [mextDerivₗ_primitiveSelectorTop, (harmonicProjectionTop_eq_zero_iff o hk).2 hη,
    Submodule.coe_zero, sub_zero]

/-- **A top form is exact exactly when it is the differential of its primitive selector.** -/
theorem mextDerivₗ_primitiveSelectorTop_eq_self_iff
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k (primitiveSelectorTop o hk η) = η ↔
      η ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) :=
  ⟨fun h ↦ (exactForms_succ _ k).ge ⟨_, h⟩, mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk⟩

/-- **Uniqueness of the coexact primitive**: a coexact primitive `β` of a top form `η`, so that
`η = dβ` is exact, is `S η`. -/
theorem primitiveSelectorTop_eq_of_mem_coexactForms (hk' : k + (0 + 1) = m)
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k} (hβ : β ∈ coexactForms o hk')
    {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hdβ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k β = η) :
    primitiveSelectorTop o hk η = β := by
  -- The difference `S η - β` is closed and coexact, hence zero.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 (disjoint_closedForms_coexactForms o hk') _ ?_
    (sub_mem (primitiveSelectorTop_mem_coexactForms o hk hk' η) hβ)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub,
    mextDerivₗ_primitiveSelectorTop_of_mem_exactForms o hk ((exactForms_succ _ k).ge ⟨β, hdβ⟩), hdβ,
    sub_self]

/-! ### The Green operator and the primitive selector on sections -/

/-- **The Green operator on sections** of top forms: the Green operator
`TauCeti.greenOperatorTop` of smooth top forms, read on the smooth sections of the bundle
`Λᵐ T*M`, as the Hodge Laplacian `TauCeti.hodgeLaplacianSection` is. -/
def greenOperatorTopSection :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ :=
  (SmoothBundleForm.toContMDiffSectionEquiv 𝓘(ℝ, CoordinateSpace n) ℝ (Trivial M ℝ) (k + 1)).conj
    (greenOperatorTop o hk)

/-- The section `G s` is the Green operator of the smooth top form `s`. -/
@[simp]
theorem ofContMDiffSection_greenOperatorTopSection
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (greenOperatorTopSection o hk s) =
      greenOperatorTop o hk (SmoothBundleForm.ofContMDiffSection s) := by
  simp [greenOperatorTopSection, LinearEquiv.conj_apply]

/-- **The primitive selector on sections** `S = d* ∘ G`: the primitive selector
`TauCeti.primitiveSelectorTop` of smooth top forms, read on the smooth sections of the form
bundles. -/
def primitiveSelectorTopSection :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ,
        fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x⟯ :=
  codifferentialSection o hk ∘ₗ greenOperatorTopSection o hk

/-- The primitive selector on sections is `S = d* ∘ G`. -/
theorem primitiveSelectorTopSection_def :
    primitiveSelectorTopSection o hk = codifferentialSection o hk ∘ₗ greenOperatorTopSection o hk :=
  (rfl)

/-- The section `S s` is the primitive selector of the smooth top form `s`. -/
@[simp]
theorem ofContMDiffSection_primitiveSelectorTopSection
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection (primitiveSelectorTopSection o hk s) =
      primitiveSelectorTop o hk (SmoothBundleForm.ofContMDiffSection s) := by
  simp [primitiveSelectorTopSection, primitiveSelectorTop_apply]

/-- **The Green operator commutes with the Hodge Laplacian** on the smooth sections of
`Λᵐ T*M`. -/
theorem commute_hodgeLaplacianSection_greenOperatorTopSection :
    Commute (hodgeLaplacianSection o hk) (greenOperatorTopSection o hk) :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, greenOperatorTop_hodgeLaplacian]

/-- **`Δ G Δ = Δ`** on the smooth sections of `Λᵐ T*M`. -/
theorem hodgeLaplacianSection_comp_greenOperatorTopSection_comp_hodgeLaplacianSection :
    hodgeLaplacianSection o hk ∘ₗ greenOperatorTopSection o hk ∘ₗ hodgeLaplacianSection o hk =
      hodgeLaplacianSection o hk :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection, hodgeLaplacian_harmonicProjectionTop]

/-- **`G Δ G = G`** on the smooth sections of `Λᵐ T*M`. -/
theorem greenOperatorTopSection_comp_hodgeLaplacianSection_comp_greenOperatorTopSection :
    greenOperatorTopSection o hk ∘ₗ hodgeLaplacianSection o hk ∘ₗ greenOperatorTopSection o hk =
      greenOperatorTopSection o hk :=
  LinearMap.ext fun s ↦ SmoothBundleForm.ofContMDiffSection_injective <| by
    simp [ofContMDiffSection_hodgeLaplacianSection]

/-- The range and the kernel of the Hodge Laplacian on the smooth sections of `Λᵐ T*M` are
complementary. -/
theorem isCompl_range_ker_hodgeLaplacianSection_top :
    IsCompl (LinearMap.range (hodgeLaplacianSection o hk))
      (LinearMap.ker (hodgeLaplacianSection o hk)) :=
  LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorTopSection o hk)
    (hodgeLaplacianSection_comp_greenOperatorTopSection_comp_hodgeLaplacianSection o hk)

/-- **The Green operator is the group inverse of the Hodge Laplacian** on the smooth sections of
`Λᵐ T*M`: it vanishes on the harmonic top forms and inverts `Δ` on its range. -/
theorem groupInverse_hodgeLaplacianSection_top
    (h : IsCompl (LinearMap.range (hodgeLaplacianSection o hk))
      (LinearMap.ker (hodgeLaplacianSection o hk))) :
    (hodgeLaplacianSection o hk).groupInverse h = greenOperatorTopSection o hk :=
  LinearMap.groupInverse_eq_of_commute h
    (commute_hodgeLaplacianSection_greenOperatorTopSection o hk)
    (hodgeLaplacianSection_comp_greenOperatorTopSection_comp_hodgeLaplacianSection o hk)
    (greenOperatorTopSection_comp_hodgeLaplacianSection_comp_greenOperatorTopSection o hk)

/-! ### The `L²` classes of the harmonic projection and the Green operator -/

section L2

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The `L²` space of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTopDegree :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- **The `L²` harmonic top forms are the smooth harmonic top forms**: the `L²` class of a smooth
top form is weakly coclosed exactly when the form is harmonic. -/
theorem toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker ↔ φ ∈ harmonicForms o hk := by
  have hd : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) φ = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ _).1 (mem_closedForms_top o hk.ge φ)
  rw [L2Form.toL2Form_mem_ker_weakCodifferential_iff o hk, mem_harmonicForms_add_one_iff o hk,
    Subtype.ext_iff, compactlySupportedForms.coe_codifferential,
    compactlySupportedForms.coe_ofCompactSpace, ZeroMemClass.coe_zero]
  exact (and_iff_right hd).symm

/-- **The harmonic projection is the orthogonal projection onto the `L²` harmonic top forms**: the
`L²` class of `H φ` is the orthogonal projection of the class of `φ` onto the weakly coclosed
forms, the kernel of the Hodge Laplacian `(d*_w)† d*_w` on `L²` top forms
(`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). -/
theorem toL2Form_harmonicProjectionTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (harmonicProjectionTop o hk φ)) =
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).ker.starProjection
        (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    ((toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk _).2 (Submodule.coe_mem _))
    ?_).symm
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub]
  exact toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms
    (sub_harmonicProjectionTop_mem_exactForms o hk φ)

/-- **The `L²` class of `G φ` is orthogonal to the `L²` harmonic top forms**, since `G φ` has zero
harmonic projection, so it is exact. -/
theorem toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperatorTop o hk φ)) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).kerᗮ :=
  toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms
    ((harmonicProjectionTop_eq_zero_iff o hk).1 (harmonicProjectionTop_greenOperatorTop o hk φ))

/-- **The `L²` Hodge Laplacian of the class of `G φ` is the class of `φ - H φ`.** The `L²` class of
`G φ` lies in the domain of the Hodge Laplacian `(d*_w)† d*_w` on `L²` top forms, which sends it
to the class of `φ` minus the class of its harmonic projection. -/
theorem toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (greenOperatorTop o hk φ)),
      compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) -
        compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
            (harmonicProjectionTop o hk φ))) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).adjointComp.graph := by
  have hΔ : compactlySupportedForms.hodgeLaplacian o hk
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (greenOperatorTop o hk φ)) =
      compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (φ - harmonicProjectionTop o hk φ) :=
    Subtype.ext (by simp)
  rw [← compactlySupportedForms.toL2Form_ofCompactSpace_sub, ← hΔ]
  exact L2Form.toL2Form_mem_graph_adjointComp_weakCodifferential_top o hk _

end L2

/-! ### Connected manifolds -/

section Connected

variable [PreconnectedSpace M]

/-- **The harmonic projection on a connected manifold is the mean value times the volume form**:
`H φ = (∫_M φ / ∫_M vol) vol`. The harmonic top forms of a connected manifold are the constant
multiples of the volume form, and `H` preserves integrals. -/
theorem coe_harmonicProjectionTop_eq_smul
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1)))
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    (harmonicProjectionTop o rfl φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val =
      (integralTopForm o φ.val / integralTopForm o (riemannianVolumeForm o)) •
        riemannianVolumeForm o := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact funext fun x ↦ isEmptyElim x
  obtain ⟨c, hc⟩ := (mem_harmonicForms_top_iff_of_preconnectedSpace o rfl _).1
    (harmonicProjectionTop o rfl φ).property
  have h := integralTopForm_harmonicProjectionTop o φ
  rw [hc, integralTopForm_smul] at h
  -- A smooth metric is continuous, which is what the positivity of the volume asks for.
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  rw [hc, ← h, mul_div_cancel_right₀ _ (integralTopForm_riemannianVolumeForm_pos o).ne']

end Connected

end TauCeti
