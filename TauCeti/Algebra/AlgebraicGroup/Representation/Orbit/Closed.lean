/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
public import TauCeti.Topology.Algebra.PointTopology.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-!
# Closed orbits of vectors

Let `G = Spec H` be an affine monoid of finite type over a commutative ring `k`, for instance an
affine group, and let `v` be a vector of a projective representation `V` of `G`. The orbit map
`g ↦ g • v` is a morphism from `G` to the affine space `V`, given on functions by
`TauCeti.Comodule.orbitCoordinates v`. The orbit of `v` is closed when the image of this morphism is
a closed subset of the prime spectrum of the polynomial functions on `V`.

If the matrix coefficients of `v` generate a subalgebra `B` of `H`, then `Spec B` is the closure of
the orbit, so the orbit is closed if `G → Spec B` is surjective. For a subgroup `N` of a group `G`
and the algebra `B` of functions on `G` invariant under right translation by `N`, this is how
homogeneous spaces give closed orbits; see
`TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Reductive`.

This file describes the points of a closed orbit over an algebraically closed field `K` over `k`.
The orbit of `v` under `G(K)` consists of all points of `K ⊗ V` at which the polynomials that
vanish on the orbit vanish. So if `K` is a topological field, for instance `ℂ`, then the orbit of
`v` under `G(K)` is a closed subset of `K ⊗ V` with the module topology over `K`, which is the usual
topology if `K ⊗ V` is finite-dimensional.

Closedness does not depend on the representation in which the orbit is considered: an injective
morphism of representations over a field maps a vector with closed orbit to a vector with closed
orbit, and conversely.

The statement for the points over `K` does not hold over a field that is not algebraically closed.
For the action of `𝔾ₘ` on a line with weight `2`, plus its dual, the orbit of `(1, 1)` is the
hyperbola `x y = 1`, and over `ℝ` the real points with `x < 0` are not in the orbit under
`𝔾ₘ(ℝ)`.

## Main declarations

* `TauCeti.Comodule.orbitCoordinates_map`: the orbit map of the image of a vector under a morphism
  of representations.
* `TauCeti.Comodule.isClosed_range_comap_orbitCoordinates_map_iff`: an injective morphism of
  representations preserves and reflects closedness of orbits.
* `TauCeti.Comodule.range_endOfPoint_tmul_of_isClosed`: the orbit of `v` under `G(K)` is the set of
  zeros of the polynomials that vanish on the orbit.
* `TauCeti.Comodule.isClosed_range_endOfPoint_tmul`: the orbit of `v` under `G(K)` is closed in
  the module topology of `K ⊗ V`.

## References

* A. Borel, *Linear Algebraic Groups* (2nd ed.), Springer GTM 126, §1.8.
-/

public section

open WithConv
open scoped TensorProduct TauCeti.PointTopology

namespace TauCeti.Comodule

/-! ### Closed orbits under morphisms of representations -/

section Map

/-- The orbit map of `f m`, for a morphism `f : M → N` of representations, is the orbit map of `m`
followed by `f`: a polynomial function on `N` is first pulled back along `f`. -/
@[simp]
theorem orbitCoordinates_map {R H M N : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [AddCommMonoid M] [Module R M] [Comodule R H M] [AddCommMonoid N] [Module R N]
    [Comodule R H N] (f : Hom R H M N) (m : M) :
    orbitCoordinates (R := R) (H := H) (f m) =
      (orbitCoordinates m).comp (SymmetricAlgebra.map R f.toLinearMap.dualMap) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)
  simp [matrixCoefficient_map, LinearMap.dualMap_apply']

/-- **Closed orbits in a larger representation.** Let `f` be an injective morphism of
representations over a field. The orbit of `f m` is closed if and only if the orbit of `m` is. -/
theorem isClosed_range_comap_orbitCoordinates_map_iff {k H M N : Type*} [Field k] [CommRing H]
    [Bialgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M] [AddCommGroup N] [Module k N]
    [Comodule k H N] {f : Hom k H M N} (hf : Function.Injective f) (m : M) :
    IsClosed (Set.range
        (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) (f m)).toRingHom)) ↔
      IsClosed (Set.range
        (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) m).toRingHom)) := by
  have hsurj : Function.Surjective (SymmetricAlgebra.map k f.toLinearMap.dualMap) :=
    SymmetricAlgebra.map_surjective k _ (LinearMap.dualMap_surjective_of_injective hf)
  rw [orbitCoordinates_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
    PrimeSpectrum.comap_comp, Set.range_comp, AlgHom.toRingHom_eq_coe]
  exact ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ hsurj).isClosed_iff_image_isClosed
    ).symm

end Map

/-! ### Points of a closed orbit -/

variable {k H V : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup V] [Module k V] [Comodule k H V] [Module.Projective k V] {v : V}
  {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]

/-- **The points of a closed orbit.** If the orbit of `v` is closed, then over an algebraically
closed field `K` a point of `K ⊗ V` is a translate of `v` if and only if all polynomials that vanish
on the orbit vanish at it. -/
theorem range_endOfPoint_tmul_of_isClosed
    (hv : IsClosed
      (Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) v).toRingHom))) :
    Set.range (fun g : H →ₐ[k] K ↦ endOfPoint V g (1 ⊗ₜ[k] v)) =
      {z | ∀ p, orbitCoordinates (R := k) (H := H) v p = 0 →
        SymmetricAlgebra.lift ((Module.Dual.baseChange K).flip z) p = 0} := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩ p hp
    rw [← comp_orbitCoordinates_eq_lift_flip_baseChange, AlgHom.comp_apply, hp, map_zero]
  · intro hz
    have hft : (orbitCoordinates (R := k) (H := H) v).FiniteType := by
      refine AlgHom.FiniteType.of_comp_finiteType (f := Algebra.ofId k _) ?_
      rw [Algebra.comp_ofId]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    obtain ⟨g, hg⟩ := AlgHom.exists_comp_eq_of_isClosed_range_comap _ hft hv
      (SymmetricAlgebra.lift ((Module.Dual.baseChange K).flip z)) hz
    exact ⟨g, SymmetricAlgebra.lift_flip_baseChange_injective k K
      ((comp_orbitCoordinates_eq_lift_flip_baseChange v g).symm.trans hg)⟩

/-- **A closed orbit is closed in the topology of the field.** If the orbit of `v` is closed, then
the translates of `v` by the points of the monoid with values in an algebraically closed topological
field `K` form a closed subset of `K ⊗ V`, for the module topology over `K`. This is the usual
topology if `K ⊗ V` is finite-dimensional. -/
theorem isClosed_range_endOfPoint_tmul [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    [TopologicalSpace (K ⊗[k] V)] [IsModuleTopology K (K ⊗[k] V)]
    (hv : IsClosed
      (Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) v).toRingHom))) :
    IsClosed (Set.range fun g : H →ₐ[k] K ↦ endOfPoint V g (1 ⊗ₜ[k] v)) := by
  rw [range_endOfPoint_tmul_of_isClosed hv]
  -- Evaluation of a polynomial function at a vector is a continuous function of the vector.
  have hcont : Continuous fun z : K ⊗[k] V ↦
      SymmetricAlgebra.lift ((Module.Dual.baseChange K).flip z) := by
    refine (PointTopology.isEmbedding_eval_generators
      (SymmetricAlgebra.adjoin_range_ι k (Module.Dual k V))).continuous_iff.mpr
        (continuous_pi fun φ ↦ ?_)
    simpa using! IsModuleTopology.continuous_of_linearMap (φ.baseChange K)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage ((PointTopology.continuous_eval p).comp hcont)

end TauCeti.Comodule
