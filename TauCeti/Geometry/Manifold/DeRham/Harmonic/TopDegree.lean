/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
import TauCeti.Geometry.Manifold.DeRham.Harmonic.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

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

## Main definitions

* `TauCeti.harmonicProjectionTop`: the harmonic projection of top forms.
* `TauCeti.greenOperatorTop`: the Green operator of the Hodge Laplacian on top forms.
* `TauCeti.primitiveSelectorTop`: the primitive selector `S = d* ∘ G` on top forms.

## Main results

* `TauCeti.harmonicProjectionTop_eq_iff`, `TauCeti.sub_harmonicProjectionTop_mem_exactForms`:
  `H φ` is the harmonic form cohomologous to `φ`.
* `TauCeti.harmonicProjectionTop_eq_harmonicProjectionTop_iff`: cohomologous top forms are those
  with the same harmonic projection.
* `TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`: `φ - H φ` is orthogonal to
  the harmonic forms.
* `TauCeti.integralTopForm_harmonicProjectionTop`: `∫_M H φ = ∫_M φ`.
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

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] [T2Space M] [CompactSpace M] in
include o hk in
/-- Top forms are closed: there are no nonzero forms above the top degree. -/
private theorem mem_closedForms_top (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    φ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  have h := o.card_eq
  rw [Fintype.card_fin] at h
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  refine Subtype.ext ?_
  rw [mextDerivₗ_apply, mextDeriv_eq_zero_of_finrank_le (by omega) φ.val, ZeroMemClass.coe_zero]

/-! ### The harmonic projection -/

/-- **The harmonic projection** of smooth top forms on a compact oriented Riemannian manifold
without boundary: the harmonic representative of the de Rham class of a top form, which is closed.
It is the orthogonal projection onto the harmonic forms
(`TauCeti.integralTopForm_inner_sub_harmonicProjectionTop_eq_zero`). -/
def harmonicProjectionTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] harmonicForms o hk :=
  (harmonicFormsEquivDeRhamCohomology o hk).symm.toLinearMap ∘ₗ
    deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) ∘ₗ
      LinearMap.codRestrict _ LinearMap.id (mem_closedForms_top o hk)

/-- The inverse of the Hodge isomorphism sends the de Rham class of a top form to its harmonic
projection. -/
@[simp]
theorem harmonicFormsEquivDeRhamCohomology_symm_mk_top
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    (harmonicFormsEquivDeRhamCohomology o hk).symm
        (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ) =
      harmonicProjectionTop o hk φ := by
  simp only [harmonicProjectionTop, LinearMap.comp_apply]
  rfl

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
  have h := harmonicForms.toDeRhamCohomology_harmonicProjectionTop o hk
    ⟨φ, mem_closedForms_top o hk φ⟩
  rw [← (harmonicForms.toDeRhamCohomology_injective o hk).eq_iff,
    show harmonicForms.toDeRhamCohomology o hk (harmonicProjectionTop o hk φ) = _ from h,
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
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (k + 1))) (hk : k + 1 + 0 = k + 1)
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    integralTopForm o
        (harmonicProjectionTop o hk φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val =
      integralTopForm o φ.val := by
  obtain ⟨α, hα⟩ := (exactForms_succ _ k).le (sub_harmonicProjectionTop_mem_exactForms o hk φ)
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

/-- The Hodge Laplacian of top forms, restricted to the forms with zero harmonic projection. -/
private def hodgeLaplacianKerTop :
    LinearMap.ker (harmonicProjectionTop o hk) →ₗ[ℝ] LinearMap.ker (harmonicProjectionTop o hk) :=
  (SmoothForm.hodgeLaplacian o hk).restrict fun β _ ↦
    LinearMap.mem_ker.2 (harmonicProjectionTop_hodgeLaplacian o hk β)

/-- The Hodge Laplacian is a linear automorphism of the top forms with zero harmonic
projection. -/
private theorem bijective_hodgeLaplacianKerTop :
    Function.Bijective (hodgeLaplacianKerTop o hk) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun β hβ ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · exact eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionTop_eq_zero o hk
      (congrArg Subtype.val hβ) (LinearMap.mem_ker.1 β.property)
  · -- A solution `β` of `Δβ = ψ`, corrected by its harmonic part `H β`.
    obtain ⟨β, hβ⟩ := (range_hodgeLaplacian_eq_ker_harmonicProjectionTop o hk).ge ψ.property
    refine ⟨⟨β - harmonicProjectionTop o hk β, LinearMap.mem_ker.2
      (harmonicProjectionTop_sub_harmonicProjectionTop o hk β)⟩, Subtype.ext ?_⟩
    simp [hodgeLaplacianKerTop, hβ]

/-- The projection `φ ↦ φ - H φ` onto the top forms with zero harmonic projection. -/
private def subHarmonicProjectionTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      LinearMap.ker (harmonicProjectionTop o hk) :=
  LinearMap.codRestrict _ (LinearMap.id - (harmonicForms o hk).subtype ∘ₗ
    harmonicProjectionTop o hk) fun φ ↦ LinearMap.mem_ker.2 (by simp)

/-- **The Green operator** of the Hodge Laplacian on smooth top forms of a compact oriented
Riemannian manifold without boundary: `G φ` is the unique smooth top form with zero harmonic
projection and `Δ (G φ) = φ - H φ` (`TauCeti.greenOperatorTop_eq_iff`). -/
def greenOperatorTop :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ]
      SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) :=
  (LinearMap.ker (harmonicProjectionTop o hk)).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_hodgeLaplacianKerTop o hk)).symm.toLinearMap ∘ₗ
      subHarmonicProjectionTop o hk

/-- **The Green operator inverts the Hodge Laplacian up to the harmonic part**:
`Δ (G φ) = φ - H φ`. -/
@[simp]
theorem hodgeLaplacian_greenOperatorTop (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hk (greenOperatorTop o hk φ) =
      φ - harmonicProjectionTop o hk φ :=
  congrArg Subtype.val
    ((LinearEquiv.ofBijective _ (bijective_hodgeLaplacianKerTop o hk)).apply_symm_apply
      (subHarmonicProjectionTop o hk φ))

/-- **The Green operator takes values orthogonal to the harmonic forms**: `H (G φ) = 0`. -/
@[simp]
theorem harmonicProjectionTop_greenOperatorTop
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjectionTop o hk (greenOperatorTop o hk φ) = 0 :=
  LinearMap.mem_ker.1 (Submodule.coe_mem _)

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
        SmoothForm.hodgeLaplacian o hk β = φ - harmonicProjectionTop o hk φ := by
  refine ⟨?_, fun ⟨hH, hΔ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨harmonicProjectionTop_greenOperatorTop o hk φ, hodgeLaplacian_greenOperatorTop o hk φ⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjectionTop_eq_zero o hk ?_ ?_
    · rw [map_sub, hodgeLaplacian_greenOperatorTop, hΔ, sub_self]
    · rw [LinearMap.map_sub, harmonicProjectionTop_greenOperatorTop, hH, sub_self]

/-- **The Green operator inverts the Hodge Laplacian on the complement of the harmonic forms**:
`G (Δ β) = β - H β`. -/
@[simp]
theorem greenOperatorTop_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    greenOperatorTop o hk (SmoothForm.hodgeLaplacian o hk β) =
      β - harmonicProjectionTop o hk β := by
  refine (greenOperatorTop_eq_iff o hk).2
    ⟨harmonicProjectionTop_sub_harmonicProjectionTop o hk β, ?_⟩
  simp

/-- **The Green operator vanishes exactly on the harmonic forms.** -/
theorem greenOperatorTop_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    greenOperatorTop o hk φ = 0 ↔ φ ∈ harmonicForms o hk := by
  rw [greenOperatorTop_eq_iff, map_zero, map_zero]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hφ ↦ ⟨rfl, ?_⟩⟩
  · rw [eq_comm, sub_eq_zero] at h
    exact h ▸ Submodule.coe_mem _
  · rw [coe_harmonicProjectionTop_of_mem o hk hφ, sub_self]

/-- The Green operator kills harmonic forms. -/
@[simp]
theorem greenOperatorTop_coe (α : harmonicForms o hk) :
    greenOperatorTop o hk (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = 0 :=
  (greenOperatorTop_eq_zero_iff o hk).2 α.property

/-- The kernel of the Green operator is the space of harmonic forms. -/
theorem ker_greenOperatorTop : LinearMap.ker (greenOperatorTop o hk) = harmonicForms o hk :=
  Submodule.ext fun _ ↦ greenOperatorTop_eq_zero_iff o hk

/-- The range of the Green operator is the kernel of the harmonic projection, the exact top
forms. -/
theorem range_greenOperatorTop :
    LinearMap.range (greenOperatorTop o hk) = LinearMap.ker (harmonicProjectionTop o hk) := by
  refine le_antisymm ?_ fun β hβ ↦ ⟨SmoothForm.hodgeLaplacian o hk β, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact harmonicProjectionTop_greenOperatorTop o hk φ
  · simp [LinearMap.mem_ker.1 hβ]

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

end TauCeti
