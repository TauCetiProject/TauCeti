/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Scheme
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth

/-!
# Projective orbits through every line

Let `G` be an affine group of finite type over an algebraically closed field `k`, acting on a
finite-dimensional representation `M`. Suppose the rational points of `G` act transitively on the
lines of `M`: every line `k ∙ m'` is a translate `k ∙ g m` of a fixed line `k ∙ m`. Then the
orbit of `[m]`, the full image of the projective orbit morphism `G ⟶ ℙ(M)`, is the whole
projective space, nonclosed points included. Consequently the orbit scheme of `[m]` is closed in
`ℙ(M)`, hence proper over `k`, and its inclusion into `ℙ(M)` is an isomorphism.

The closed points of `ℙ(M)` are exactly the lines of `M`
(`ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq`), so transitivity puts
every closed point in the orbit. The orbit is locally closed, so its complement in its closure is
closed, and a nonempty closed subset of `ℙ(M)` contains a closed point: the orbit is closed. Closed
points are dense in `ℙ(M)`, which is of finite type over `k`, so the orbit is everything. A
surjective closed immersion into the reduced scheme `ℙ(M)` is an isomorphism.

The standard example is `SL₂` acting on `k²`, where the orbit of the line through the first basis
vector is the projective line.

## Main declarations

* `TauCeti.Comodule.range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq`: an orbit through
  every line is all of projective space.
* `TauCeti.Comodule.isClosed_range_projectiveOrbitMap_of_forall_exists_span_eq`: such an orbit is
  closed.
* `TauCeti.Comodule.isProper_projectiveOrbitToSpec_of_forall_exists_span_eq`: its orbit scheme is
  proper over the base field.
* `TauCeti.Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq`: its orbit scheme is the
  whole projective space.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.c–7.f, orbits and homogeneous spaces.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §8.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Comodule

universe u

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M]
  [Module.Finite k M]

omit [Algebra.FiniteType k H] in
/-- If rational group points move the line `[m]` to every line of `M`, every closed point of
projective space lies in the orbit of `[m]`. -/
private theorem closedPoints_subset_range_projectiveOrbitMap
    (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ m' : M, m' ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ m') :
    closedPoints (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))) ⊆
      Set.range (projectiveOrbitMap (H := H) m hm) := by
  intro y hy
  obtain ⟨m', hm', rfl⟩ :=
    (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq (H := H) y).mp hy
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm'
    simp at hf
  obtain ⟨g, hg⟩ := htrans m' hm'0
  refine ⟨AlgHom.kernelPoint g.ofConv, ?_⟩
  rw [← Bialgebra.ofConv_one_eq_counitAlgHom,
    projectiveOrbitMap_kernelPoint_eq_iff_span_eq, map_one, one_apply_eq_self]
  exact hg

/-- **An orbit through every line is closed.** If rational group points move the line `[m]` to
every line of `M`, the orbit of `[m]` is closed in projective space. -/
theorem isClosed_range_projectiveOrbitMap_of_forall_exists_span_eq
    (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ m' : M, m' ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ m') :
    IsClosed (Set.range (projectiveOrbitMap (H := H) m hm)) := by
  refine closure_subset_iff_isClosed.mp (Set.sdiff_eq_empty.mp ?_)
  by_contra hne
  -- A nonempty closed subset of projective space contains a closed point, which lies in the
  -- orbit by transitivity.
  obtain ⟨y, hy, hyc⟩ :=
    (isClosed_closure_diff_range_projectiveOrbitMap m hm).exists_closed_singleton
      (Set.ne_empty_iff_nonempty.mp hne)
  exact hy.2 (closedPoints_subset_range_projectiveOrbitMap m hm htrans hyc)

/-- **An orbit through every line is all of projective space.** If rational group points move the
line `[m]` to every line of `M`, the orbit of `[m]` is the whole projective space `ℙ(M)`,
nonclosed points included. -/
theorem range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq
    (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ m' : M, m' ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ m') :
    Set.range (projectiveOrbitMap (H := H) m hm) = Set.univ := by
  -- Projective space is of finite type over `k`, so its closed points are dense.
  have : JacobsonSpace (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))) :=
    LocallyOfFiniteType.jacobsonSpace (SymmetricAlgebra.projToSpec k (Module.Dual k M))
  rw [← Set.univ_subset_iff, ← closure_closedPoints,
    ← (isClosed_range_projectiveOrbitMap_of_forall_exists_span_eq m hm htrans).closure_eq]
  exact closure_mono (closedPoints_subset_range_projectiveOrbitMap m hm htrans)

/-- **An orbit through every line is proper.** If rational group points move the line `[m]` to
every line of `M`, the orbit scheme of `[m]` is proper over the base field. -/
theorem isProper_projectiveOrbitToSpec_of_forall_exists_span_eq
    (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ m' : M, m' ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ m') :
    IsProper (projectiveOrbitToSpec (H := H) m hm) :=
  isProper_projectiveOrbitToSpec_of_isClosed M m hm
    (isClosed_range_projectiveOrbitMap_of_forall_exists_span_eq m hm htrans)

/-- **An orbit through every line is the projective space.** If rational group points move the
line `[m]` to every line of `M`, the inclusion of the orbit scheme of `[m]` into the projective
space `ℙ(M)` is an isomorphism. The group need not be reduced, since `ℙ(M)` is. -/
theorem isIso_projectiveOrbitι_of_forall_exists_span_eq
    (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ m' : M, m' ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ m') :
    IsIso (projectiveOrbitι (H := H) m hm) := by
  have : IsClosedImmersion (projectiveOrbitι (H := H) m hm) :=
    (isClosedImmersion_projectiveOrbitι_iff_isClosed m hm).mpr
      (isClosed_range_projectiveOrbitMap_of_forall_exists_span_eq m hm htrans)
  have : Surjective (projectiveOrbitι (H := H) m hm) := by
    rw [surjective_iff, ← Set.range_eq_univ, range_projectiveOrbitι]
    exact range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq m hm htrans
  -- Projective space over a field is smooth, hence reduced.
  have : Smooth (SymmetricAlgebra.projToSpec k (Module.Dual k M)) :=
    (SymmetricAlgebra.smoothOfRelativeDimension_projToSpec k
      (Module.Free.chooseBasis k (Module.Dual k M))).smooth
  have : IsReduced (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M))) :=
    (SymmetricAlgebra.projToSpec k (Module.Dual k M)).isReduced_of_smooth
  exact isIso_of_isClosedImmersion_of_surjective _

end TauCeti.Comodule
