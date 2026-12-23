/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Projection
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.CompactResolvent
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.LocallyConstant.ConnectedComponents

/-!
# The Hodge theorem for de Rham cohomology

Let `M` be a compact oriented Riemannian manifold without boundary, with a smooth metric, of
dimension `m`. This file proves the **Hodge theorem**: every de Rham class of `M`, in every degree
`k ≤ m`, has exactly one harmonic representative, and the de Rham cohomology of `M` is
finite-dimensional in every degree `k ≤ m`. The intermediate results below (the Poisson equation,
the Hodge decomposition, `TauCeti.harmonicFormsEquivDeRhamCohomology` and finiteness) are proved
for `M` modelled on `ℝⁿ`; the final statement `TauCeti.hodge_theorem_deRham` is then deduced for
`M` modelled on an arbitrary finite-dimensional real normed space, through any model with corners.

The analytic input is the **Poisson equation** in the intermediate degrees `0 < k + 1 < m`: for
a smooth `(k + 1)`-form `φ` with harmonic projection `H φ` (`TauCeti.harmonicProjection`), there
is a smooth form `β` with `Δβ = φ - H φ`
(`TauCeti.exists_hodgeLaplacian_eq_sub_harmonicProjection`).
Indeed the `L²` class of `φ - H φ` is orthogonal to the `L²` harmonic space, the kernel of the
self-adjoint `L²` Hodge Laplacian, which has compact resolvent
(`TauCeti.L2Form.hasCompactResolvent_hodgeLaplacian`), so it lies in its range
(`IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker`); and a solution `u` of `Δu = f` with `f`
smooth is smooth, by elliptic regularity (`TauCeti.L2Form.mem_range_toL2Form_iff_hodgeLaplacian`).
Thus the image of the Hodge Laplacian on smooth forms is the kernel of the harmonic projection
(`TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjection`).

Writing `Δβ = d d*β + d* dβ` gives the **Hodge decomposition** of smooth forms
`φ = H φ + d(d*β) + d*(dβ)`, so that the harmonic, exact and coexact forms span all forms
(`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`). If `φ` is closed, the coexact
summand `d*dβ` is closed too, hence zero (`TauCeti.disjoint_closedForms_coexactForms`), and
`φ - H φ = d(d*β)` is exact (`TauCeti.sub_harmonicProjection_mem_exactForms`), so `H φ` represents
the class of `φ` (`TauCeti.harmonicForms.toDeRhamCohomology_harmonicProjection`). So sending a
harmonic form to its de Rham class is surjective, and it is injective in every degree
(`TauCeti.harmonicForms.toDeRhamCohomology_injective`). With the degrees `0` and `m`, where the
harmonic forms are the locally constant functions and their multiples of the volume form, this
gives the Hodge theorem in every degree (`TauCeti.harmonicForms.toDeRhamCohomology_bijective`,
`TauCeti.harmonicFormsEquivDeRhamCohomology`), whose inverse sends the class of a closed form to
its harmonic projection (`TauCeti.harmonicFormsEquivDeRhamCohomology_symm_mk`).
The harmonic forms are finite-dimensional (`TauCeti.finiteDimensional_harmonicForms`): in the
intermediate degrees they are the `L²` harmonic space, the kernel of an operator with compact
resolvent, and in the extreme degrees a compact manifold has finitely many connected components.
Hence so is the de Rham cohomology (`TauCeti.finiteDimensional_deRhamCohomology`).

The statement `TauCeti.hodge_theorem_deRham` combines finiteness with the unique representation of
each class of positive degree by a closed form annihilated by the codifferential, and holds for a
manifold `M` without boundary modelled on any finite-dimensional real normed space `E`, through any
model with corners `I`. Composing the charts of `M` with `I` and a linear isomorphism `E ≃ ℝᵐ`
(`TauCeti.BoundarylessModel.interiorChartedSpace`) gives a copy of `M` modelled on `ℝᵐ`, and the
identity map from the copy to `M` is a diffeomorphism
(`TauCeti.BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv`). Pulling the metric and
the orientation back along it makes it an orientation-preserving local Riemannian isometry, so
pullback commutes with the codifferential
(`TauCeti.IsLocalRiemannianIsometry.codifferential_mpullback`) and is a linear equivalence on de
Rham cohomology (`TauCeti.deRhamCohomology.equivOfDiffeomorph`). The statement on `M` then follows
from the one on the copy.

## Main results

* `TauCeti.exists_hodgeLaplacian_eq_sub_harmonicProjection`,
  `TauCeti.range_hodgeLaplacian_eq_ker_harmonicProjection`: the Poisson equation `Δβ = φ` for
  smooth forms is solvable exactly when `φ` has zero harmonic projection.
* `TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`: the Hodge decomposition of smooth
  forms.
* `TauCeti.sub_harmonicProjection_mem_exactForms`: a closed form differs from its harmonic
  projection by an exact form.
* `TauCeti.harmonicProjection_eq_zero_iff_mem_exactForms`: a closed form is exact exactly when its
  harmonic projection vanishes.
* `TauCeti.harmonicForms.toDeRhamCohomology_harmonicProjection`: the harmonic projection of a
  closed form represents its de Rham class.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective`,
  `TauCeti.harmonicFormsEquivDeRhamCohomology`: the Hodge theorem, every de Rham class has exactly
  one harmonic representative.
* `TauCeti.harmonicFormsEquivDeRhamCohomology_symm_mk`: the harmonic representative of the class of
  a closed form is its harmonic projection.
* `TauCeti.finiteDimensional_harmonicForms`, `TauCeti.finiteDimensional_deRhamCohomology`: the
  harmonic forms and the de Rham cohomology are finite-dimensional.
* `TauCeti.hodge_theorem_deRham`: on a compact oriented boundaryless Riemannian manifold with any
  model, the de Rham cohomology in positive degree is finite-dimensional, and each class has
  exactly one closed representative with zero codifferential.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §§6.8–6.11 (the Hodge theorem).
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, (3.16)–(3.17)
  (harmonic representatives of de Rham classes).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer (2011), Chapter 5, §8 (the
  Hodge decomposition through the compact resolvent of the Hodge Laplacian).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

/-! ### The Poisson equation -/

section Poisson

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHodgeTheorem :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms in
/-- **The Poisson equation for forms.** On a compact oriented Riemannian manifold without boundary,
for every smooth `(k + 1)`-form `φ` in an intermediate degree there is a smooth form `β` with
`Δβ = φ - H φ`, where `H φ` is the harmonic projection of `φ`. -/
theorem exists_hodgeLaplacian_eq_sub_harmonicProjection
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    ∃ β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1),
      SmoothForm.hodgeLaplacian o hkl' β = φ - harmonicProjection o hkl hkl' φ := by
  -- The `L²` class of `φ - H φ` is orthogonal to the `L²` harmonic space, the kernel of the
  -- self-adjoint `L²` Hodge Laplacian with compact resolvent, so it is `Δ u` for some `u`.
  have hψ : toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (φ - harmonicProjection o hkl hkl' φ)) ∈ (L2Form.hodgeLaplacian o hkl).kerᗮ := by
    rw [L2Form.ker_hodgeLaplacian, toL2Form_ofCompactSpace_sub, toL2Form_harmonicProjection]
    exact Submodule.sub_starProjection_mem_orthogonal _
  obtain ⟨⟨v, hv⟩, hu⟩ :=
    ((L2Form.isSelfAdjoint_hodgeLaplacian o hkl).exists_apply_eq_iff_mem_orthogonal_ker
      (L2Form.hasCompactResolvent_hodgeLaplacian o hkl).isClosed_range).2 hψ
  -- By elliptic regularity `u` is the class of a smooth form `β`, and `Δ [β] = [Δβ]`.
  obtain ⟨β, rfl⟩ := (L2Form.mem_range_toL2Form_iff_hodgeLaplacian o hkl ⟨v, hv⟩).2
    (hu ▸ LinearMap.mem_range_self _ _)
  rw [L2Form.hodgeLaplacian_toL2Form] at hu
  refine ⟨β, ?_⟩
  simpa using congrArg Subtype.val (toL2Form_injective hu)

/-- **Solvability of the Poisson equation for forms.** On a compact oriented Riemannian manifold
without boundary, a smooth `(k + 1)`-form `φ` in an intermediate degree is the Hodge Laplacian of a
smooth form exactly when its harmonic projection vanishes, that is when `φ` is orthogonal to the
harmonic forms. -/
theorem range_hodgeLaplacian_eq_ker_harmonicProjection :
    LinearMap.range (SmoothForm.hodgeLaplacian o hkl') =
      LinearMap.ker (harmonicProjection o hkl hkl') := by
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨β, rfl⟩
    exact harmonicProjection_hodgeLaplacian o hkl hkl' β
  · obtain ⟨β, hβ⟩ := exists_hodgeLaplacian_eq_sub_harmonicProjection o hkl hkl' φ
    exact ⟨β, by rw [hβ, LinearMap.mem_ker.1 hφ, Submodule.coe_zero, sub_zero]⟩

/-- **A closed form is its harmonic projection plus an exact form.** On a compact oriented
Riemannian manifold without boundary, if the smooth `(k + 1)`-form `φ` in an intermediate degree is
closed, then `φ - H φ` is exact. -/
theorem sub_harmonicProjection_mem_exactForms
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    φ - harmonicProjection o hkl hkl' φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  obtain ⟨β, hβ⟩ := exists_hodgeLaplacian_eq_sub_harmonicProjection o hkl hkl' φ
  rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl' hkl] at hβ
  -- The coexact summand `d*dβ = (φ - H φ) - dd*β` is closed, hence zero.
  have hc :
      SmoothForm.codifferential o hkl (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) β) = 0 := by
    refine Submodule.disjoint_def.1 (disjoint_closedForms_coexactForms o hkl') _ ?_
      ((mem_coexactForms_add_one o hkl' _).2 ⟨_, rfl⟩)
    rw [eq_sub_of_add_eq hβ]
    refine sub_mem (sub_mem hφ (harmonicForms_le_closedForms o hkl' (Submodule.coe_mem _)))
      (exactForms_le_closedForms 𝓘(ℝ, CoordinateSpace n) (k + 1) ?_)
    rw [exactForms_succ]
    exact ⟨_, rfl⟩
  rw [← hβ, hc, zero_add, exactForms_succ]
  exact ⟨_, rfl⟩

/-- **A closed form is exact exactly when its harmonic projection vanishes.** On a compact oriented
Riemannian manifold without boundary, a closed smooth `(k + 1)`-form `φ` in an intermediate degree
is exact if and only if `H φ = 0`. -/
theorem harmonicProjection_eq_zero_iff_mem_exactForms
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    harmonicProjection o hkl hkl' φ = 0 ↔ φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) := by
  refine ⟨fun h ↦ by simpa [h] using sub_harmonicProjection_mem_exactForms o hkl hkl' hφ,
    fun h ↦ ?_⟩
  rw [exactForms_succ] at h
  obtain ⟨α, rfl⟩ := h
  exact harmonicProjection_mextDerivₗ o hkl hkl' α

/-- **The harmonic projection of a closed form represents its de Rham class.** On a compact
oriented Riemannian manifold without boundary, if the smooth `(k + 1)`-form `φ` in an intermediate
degree is closed, then `H φ` and `φ` have the same de Rham class. -/
theorem harmonicForms.toDeRhamCohomology_harmonicProjection
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    harmonicForms.toDeRhamCohomology o hkl' (harmonicProjection o hkl hkl' φ) =
      deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ := by
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  simpa using neg_mem (sub_harmonicProjection_mem_exactForms o hkl hkl' φ.property)

end Poisson

/-! ### The Hodge decomposition and the Hodge theorem -/

/-- **The Hodge decomposition of smooth forms.** On a compact oriented Riemannian manifold without
boundary, every smooth `(k + 1)`-form in an intermediate degree is the sum of a harmonic form, an
exact form and a coexact form. The three summands are independent
(`TauCeti.disjoint_harmonicForms_exactForms`,
`TauCeti.disjoint_harmonicForms_sup_exactForms_coexactForms`). -/
theorem harmonicForms_sup_exactForms_sup_coexactForms_eq_top (hkl : k + 1 + (l + 1) = m) :
    harmonicForms o hkl ⊔ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1) ⊔ coexactForms o hkl =
      ⊤ := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have hkl' : k + 1 + 1 + l = m := by omega
  refine eq_top_iff.2 fun φ _ ↦ ?_
  -- `φ = H φ + d(d*β) + d*(dβ)` for a solution `β` of `Δβ = φ - H φ`.
  obtain ⟨β, hβ⟩ := exists_hodgeLaplacian_eq_sub_harmonicProjection o hkl' hkl φ
  rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl hkl'] at hβ
  rw [← sub_add_cancel φ
      (harmonicProjection o hkl' hkl φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)), ← hβ]
  refine add_mem (add_mem
    (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).2 ⟨_, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ?_)))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.coe_mem _)))
  rw [exactForms_succ]
  exact ⟨_, rfl⟩

/-- **The Hodge theorem.** On a compact oriented Riemannian manifold without boundary, every de Rham
class of every degree `k ≤ m` has exactly one harmonic representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective (hkl : k + l = m) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  rcases k with _ | k
  · exact harmonicForms.toDeRhamCohomology_bijective_zero o hkl
  rcases l with _ | l
  · obtain rfl : m = k + 1 := by omega
    exact harmonicForms.toDeRhamCohomology_bijective_top o hkl
  refine ⟨harmonicForms.toDeRhamCohomology_injective o hkl, fun c ↦ ?_⟩
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have hkl' : k + 1 + 1 + l = m := by omega
  -- The harmonic projection of a closed representative represents the same class.
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, CoordinateSpace n) (k + 1) c
  exact ⟨_, harmonicForms.toDeRhamCohomology_harmonicProjection o hkl' hkl φ⟩

/-- **The Hodge isomorphism**: on a compact oriented Riemannian manifold without boundary, sending a
harmonic form to its de Rham class is a linear isomorphism onto the de Rham cohomology. -/
def harmonicFormsEquivDeRhamCohomology (hkl : k + l = m) :
    harmonicForms o hkl ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k :=
  LinearEquiv.ofBijective _ (harmonicForms.toDeRhamCohomology_bijective o hkl)

/-- The Hodge isomorphism sends a harmonic form to its de Rham class. -/
@[simp]
theorem harmonicFormsEquivDeRhamCohomology_apply (hkl : k + l = m) (α : harmonicForms o hkl) :
    harmonicFormsEquivDeRhamCohomology o hkl α = harmonicForms.toDeRhamCohomology o hkl α :=
  (rfl)

/-- The inverse of the Hodge isomorphism sends the de Rham class of a closed form in an
intermediate degree to its harmonic projection, the harmonic representative of the class. -/
@[simp]
theorem harmonicFormsEquivDeRhamCohomology_symm_mk [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)
    (φ : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    (harmonicFormsEquivDeRhamCohomology o hkl').symm
        (deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) φ) =
      harmonicProjection o hkl hkl' φ :=
  (LinearEquiv.symm_apply_eq _).2
    (harmonicForms.toDeRhamCohomology_harmonicProjection o hkl hkl' φ).symm

/-! ### Finite dimensionality -/

/-- **The harmonic forms are finite-dimensional** on a compact oriented Riemannian manifold without
boundary, in every degree. -/
theorem finiteDimensional_harmonicForms (hkl : k + l = m) :
    FiniteDimensional ℝ (harmonicForms o hkl) := by
  have : LocallyPathConnectedSpace M :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℝ, CoordinateSpace n) M
  rcases k with _ | k
  · exact Module.Finite.equiv (harmonicFormsZeroEquiv o hkl).symm
  rcases l with _ | l
  · obtain rfl : m = k + 1 := by omega
    exact Module.Finite.equiv (harmonicFormsTopEquiv o hkl).symm
  -- In an intermediate degree the harmonic forms are the `L²` harmonic space.
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have hkl' : k + 1 + 1 + l = m := by omega
  have := L2Form.finiteDimensional_harmonicSpace o hkl'
  exact Module.Finite.equiv (harmonicFormsEquivHarmonicSpace o hkl' hkl).symm

include o in
/-- **The de Rham cohomology of a compact orientable manifold is finite-dimensional**, in every
degree `k ≤ m`, where `m` is its dimension. -/
theorem finiteDimensional_deRhamCohomology (hkl : k + l = m) :
    FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) :=
  have := finiteDimensional_harmonicForms o hkl
  Module.Finite.equiv (harmonicFormsEquivDeRhamCohomology o hkl)

/-- The Hodge theorem `TauCeti.hodge_theorem_deRham` for manifolds modelled on `ℝⁿ`, from which
the general case is transported. -/
private theorem hodge_theorem_deRham_coordinateSpace (hkl : k + 1 + l = m) :
    FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1)) ∧
      ∀ c : deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1),
        ∃! α : closedForms 𝓘(ℝ, CoordinateSpace n) M (k + 1),
          SmoothForm.codifferential o hkl α.val = 0 ∧
            deRhamCohomology.mk 𝓘(ℝ, CoordinateSpace n) (k + 1) α = c := by
  refine ⟨finiteDimensional_deRhamCohomology o hkl, fun c ↦ ?_⟩
  obtain ⟨h, rfl⟩ := (harmonicForms.toDeRhamCohomology_bijective o hkl).2 c
  refine ⟨⟨h, harmonicForms_le_closedForms o hkl h.property⟩,
    ⟨codifferential_eq_zero_of_mem_harmonicForms o hkl h.property,
      (harmonicForms.toDeRhamCohomology_apply o hkl h).symm⟩, ?_⟩
  -- A closed and coclosed representative is harmonic, and harmonic representatives are unique.
  rintro α ⟨hα, hαc⟩
  have hαh : α.val ∈ harmonicForms o hkl :=
    (mem_harmonicForms_add_one_iff o hkl _).2
      ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, CoordinateSpace n) _).1 α.property, hα⟩
  have := harmonicForms.toDeRhamCohomology_injective o hkl (a₁ := ⟨α.val, hαh⟩) (a₂ := h)
    ((harmonicForms.toDeRhamCohomology_apply o hkl _).trans hαc)
  exact Subtype.ext (congrArg Subtype.val this :)

end TauCeti

/-! ### Arbitrary boundaryless models -/

namespace TauCeti

section Transport

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {m k l : ℕ}

/-- The conclusion of the Hodge theorem passes from `N` to `M` along an orientation-preserving
diffeomorphism `Φ : N ≃ M` that is a local Riemannian isometry: pulling back along `Φ` is a linear
equivalence on de Rham cohomology and commutes with the codifferential. -/
private theorem hodge_theorem_deRham_of_diffeomorph {o : Manifold.Orientation I M (Fin m)}
    {o' : Manifold.Orientation J N (Fin m)} (Φ : N ≃ₘ⟮J, I⟯ M)
    (hΦ : IsLocalRiemannianIsometry J I Φ) (ho : ∀ y, o'.IsOrientationPreservingAt o Φ y)
    (hkl : k + 1 + l = m)
    (h : FiniteDimensional ℝ (deRhamCohomology J N (k + 1)) ∧
      ∀ c : deRhamCohomology J N (k + 1), ∃! α : closedForms J N (k + 1),
        SmoothForm.codifferential o' hkl α.val = 0 ∧ deRhamCohomology.mk J (k + 1) α = c) :
    FiniteDimensional ℝ (deRhamCohomology I M (k + 1)) ∧
      ∀ c : deRhamCohomology I M (k + 1), ∃! α : closedForms I M (k + 1),
        SmoothForm.codifferential o hkl α.val = 0 ∧ deRhamCohomology.mk I (k + 1) α = c := by
  obtain ⟨hfin, huniq⟩ := h
  let eH := deRhamCohomology.equivOfDiffeomorph Φ (k + 1)
  have hinj (j : ℕ) : Function.Injective (SmoothForm.mpullback (F := ℝ) (k := j) Φ Φ.contMDiff) :=
    SmoothForm.mpullback_injective_of_rightInverse Φ.contMDiff Φ.symm.contMDiff
      Φ.apply_symm_apply
  have hcod (α : SmoothForm I M ℝ (k + 1)) :
      SmoothForm.codifferential o' hkl (SmoothForm.mpullback Φ Φ.contMDiff α) =
        SmoothForm.mpullback Φ Φ.contMDiff (SmoothForm.codifferential o hkl α) :=
    hΦ.codifferential_mpullback ho hkl α
  -- The class of `Φ^* α` is the image of the class of `α`.
  have hmk (α : closedForms I M (k + 1)) :
      eH (deRhamCohomology.mk I (k + 1) α) =
        deRhamCohomology.mk J (k + 1) (closedForms.mpullback Φ Φ.contMDiff (k + 1) α) := by
    rw [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology.map_mk]
  refine ⟨Module.Finite.equiv eH.symm, fun c ↦ ?_⟩
  obtain ⟨α', ⟨hα'cod, hα'c⟩, hα'uniq⟩ := huniq (eH c)
  -- The candidate representative on `M` is the pullback of `α'` along `Φ⁻¹`.
  set α := closedForms.mpullback Φ.symm Φ.symm.contMDiff (k + 1) α'
  have hα : closedForms.mpullback Φ Φ.contMDiff (k + 1) α = α' :=
    Subtype.ext (by simp [α, closedForms.coe_mpullback])
  refine ⟨α, ⟨hinj k ?_, eH.injective ?_⟩, fun β ⟨hβcod, hβc⟩ ↦ ?_⟩
  · rw [← hcod, map_zero, ← closedForms.coe_mpullback, hα, hα'cod]
  · rw [hmk, hα, hα'c]
  · -- The pullback of another representative `β` is a representative on `N`, hence `α'`.
    have hβ : closedForms.mpullback Φ Φ.contMDiff (k + 1) β = α' := by
      refine hα'uniq _ ⟨?_, ?_⟩
      · rw [closedForms.coe_mpullback, hcod, hβcod, map_zero]
      · rw [← hmk, hβc]
    rw [← hα] at hβ
    have hβ' := congrArg Subtype.val hβ
    rw [closedForms.coe_mpullback, closedForms.coe_mpullback] at hβ'
    exact Subtype.ext (hinj (k + 1) hβ')

end Transport

/-- **The Hodge theorem for de Rham cohomology.** On a compact Riemannian manifold without
boundary, modelled on a finite-dimensional real normed space, with an orientation `o`, of
dimension `m = k + 1 + l`, the de Rham cohomology in degree `k + 1` is finite-dimensional, and
every class has exactly one closed representative annihilated by the codifferential, that is,
exactly one harmonic representative. -/
theorem hodge_theorem_deRham {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    FiniteDimensional ℝ (deRhamCohomology I M (k + 1)) ∧
      ∀ c : deRhamCohomology I M (k + 1), ∃! α : closedForms I M (k + 1),
        SmoothForm.codifferential o hkl α.val = 0 ∧ deRhamCohomology.mk I (k + 1) α = c := by
  -- Read `M` in charts with values in `ℝᵐ`: compose its charts with `I` and a linear isomorphism
  -- `E ≃ ℝᵐ`, and pull the metric and the orientation back along the identity `Φ`.
  let e : E ≃L[ℝ] CoordinateSpace m :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using o.card_eq.symm)
  let _ := BoundarylessModel.interiorChartedSpace (I.transContinuousLinearEquiv e) (M := M)
  let Φ : BoundarylessModel (I.transContinuousLinearEquiv e) M ≃ₘ⟮𝓘(ℝ, CoordinateSpace m), I⟯ M :=
    (BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I e ∞).symm
  have hdΦ (y) : (mfderiv 𝓘(ℝ, CoordinateSpace m) I Φ y).IsInvertible :=
    Φ.isInvertible_mfderiv (by simp)
  let g := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)).pullback Φ Φ.contMDiff fun y ↦ (hdΦ y).injective
  let _ : RiemannianBundle fun y : BoundarylessModel (I.transContinuousLinearEquiv e) M ↦
      TangentSpace 𝓘(ℝ, CoordinateSpace m) y :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace m) ∞ (CoordinateSpace m)
      fun y : BoundarylessModel (I.transContinuousLinearEquiv e) M ↦
        TangentSpace 𝓘(ℝ, CoordinateSpace m) y :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hΦ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace m) I Φ := by
    have h := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)).isLocalRiemannianIsometry_pullback_of_isInvertible
        Φ.contMDiff hdΦ
    -- `h` installs the metric of `M` repackaged as a `RiemannianBundle`; unpack it.
    rwa [ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle] at h
  let o' := o.pullback (Φ.contMDiff.of_le (by simp)) hdΦ (by simp)
  exact hodge_theorem_deRham_of_diffeomorph Φ hΦ
    (Manifold.Orientation.isOrientationPreservingAt_pullback o _ hdΦ _) hkl
    (hodge_theorem_deRham_coordinateSpace o' hkl)

end TauCeti
