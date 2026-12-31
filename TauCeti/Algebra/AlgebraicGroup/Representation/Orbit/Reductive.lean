/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.InvariantTheory
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Coideal

/-!
# Homogeneous spaces of reductive subgroups as closed orbits

Let `G = Spec H` be an affine group of finite type over a field `k`, and let `N` be a linearly
reductive closed subgroup, cut out by a Hopf ideal `I`. The functions on `G` invariant under right
translation by `N` form a finitely generated algebra `B`. This file constructs a finite-dimensional
representation `V` of `G` and a vector `w` of `V` such that

* `N` is the stabilizer of `w`,
* the matrix coefficients of `w` generate `B`, so the map `Spec B → V`, `gN ↦ g • w`, is a closed
  immersion, and
* the orbit of `w` is closed in `V`.

In characteristic zero this applies to every reductive closed subgroup, and to every closed subgroup
whose geometric identity component is reductive, such as a finite subgroup or an orthogonal group.
The group `G` need not be reductive.

If `G` is geometrically reduced, which is automatic in characteristic zero, then `Spec B` represents
the fppf quotient `G/N`; see
`TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants`. The results of this file do
not need this hypothesis.

The vector `w` is constructed in `TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Coideal`, for
every finitely generated left coideal subalgebra. The orbit is the image of `Spec B`, because the
projection `G → Spec B` is surjective.

The map `Spec B → V` and its equivariance are in
`TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Quotient`. The points of the closed orbit over
an algebraically closed field are in
`TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Closed`.

## Main declarations

* `TauCeti.HopfIdeal.exists_isClosed_orbit_of_isLinearlyReductive`: **the homogeneous space of a
  linearly reductive subgroup is a closed orbit.**
* `TauCeti.HopfIdeal.exists_isClosed_orbit_of_reductive`: the same for a reductive subgroup in
  characteristic zero.
* `TauCeti.HopfIdeal.exists_isClosed_orbit_of_reductive_identityComponent`: the same for a subgroup
  whose geometric identity component is reductive.

## References

* A. Borel, Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. **75**
  (1962), §3.8.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS **16**
  (1963), §5.3, pp. 19--20, for disconnected groups.
* Y. Matsushima, *Espaces homogènes de Stein des groupes de Lie complexes*, Nagoya Math. J.
  **16** (1960), 205--218.
-/

public section

namespace TauCeti

universe u v

namespace HopfIdeal

variable {k : Type u} [Field k]

/-- **The homogeneous space of a linearly reductive subgroup is a closed orbit.** Let `N` be a
linearly reductive closed subgroup of an affine group `G` of finite type over a field `k`. There is
a vector `w` in a finite-dimensional representation of `G` over `k` such that `N` is the stabilizer
of `w`, the matrix coefficients of `w` generate the functions on `G` invariant under right
translation by `N`, and the orbit of `w` is closed. -/
theorem exists_isClosed_orbit_of_isLinearlyReductive {H : _root_.CommHopfAlgCat.{v} k}
    [Algebra.FiniteType k H] (I : HopfIdeal k H)
    (hI : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V)
      (_ : Module.Finite k V) (w : V), Comodule.stabilizerHopfIdeal k H w = I ∧
        (Comodule.orbitCoordinates (H := H) w).range = I.coinvariants ∧
        IsClosed (Set.range
          (PrimeSpectrum.comap (Comodule.orbitCoordinates (R := k) (H := H) w).toRingHom)) := by
  obtain ⟨V, _, _, _, _, w, hw⟩ := Comodule.exists_range_orbitCoordinates_eq
    (I.coinvariants.fg_iff_finiteType.mpr
      (I.finiteType_coinvariants_of_isGeometricallyReductive hI.isGeometricallyReductive))
    fun _ hb ↦ comul_mem_range_lTensor_of_mem_coinvariants hb
  have hstab := Comodule.stabilizerHopfIdeal_eq_of_range_orbitCoordinates_eq hw
    (toIdeal_eq_span_coinvariants_counit_eq_zero_of_isLinearlyReductive I hI)
  refine ⟨V, _, _, _, inferInstance, w, hstab, hw, ?_⟩
  -- The orbit map is the surjection `G → Spec B` followed by the closed immersion `Spec B → V`.
  have hsurj := I.surjective_comap_coinvariants_of_isGeometricallyReductive
    hI.isGeometricallyReductive
  rw [AlgHom.toRingHom_eq_coe] at hsurj
  rw [← Comodule.val_comp_quotientOrbitCoordinates hstab.le, AlgHom.toRingHom_eq_coe,
    AlgHom.comp_toRingHom, PrimeSpectrum.comap_comp, hsurj.range_comp]
  exact PrimeSpectrum.isClosed_range_comap_of_surjective _ _
    ((Comodule.quotientOrbitCoordinates_surjective_iff hstab.le).mpr hw)

/-- **The homogeneous space of a reductive subgroup is a closed orbit, in characteristic zero.** Let
`N` be a reductive closed subgroup of an affine group `G` of finite type over a field `k` of
characteristic zero. There is a vector `w` in a finite-dimensional representation of `G` over `k`
such that `N` is the stabilizer of `w`, the matrix coefficients of `w` generate the functions on `G`
invariant under right translation by `N`, and the orbit of `w` is closed. -/
theorem exists_isClosed_orbit_of_reductive [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (I : HopfIdeal k H)
    (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V)
      (_ : Module.Finite k V) (w : V), Comodule.stabilizerHopfIdeal k H w = I ∧
        (Comodule.orbitCoordinates (H := H) w).range = I.coinvariants ∧
        IsClosed (Set.range
          (PrimeSpectrum.comap (Comodule.orbitCoordinates (R := k) (H := H) w).toRingHom)) :=
  I.exists_isClosed_orbit_of_isLinearlyReductive (H := H.obj)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp hred.linearlyReductive)

/-- **The homogeneous space of a disconnected reductive subgroup is a closed orbit.** Let `N` be a
closed subgroup of an affine group `G` of finite type over a field `k` of characteristic zero, and
suppose that the identity component of `N` over an algebraic closure of `k` is reductive; `N` itself
need not be connected. There is a vector `w` in a finite-dimensional representation of `G` over `k`
such that `N` is the stabilizer of `w`, the matrix coefficients of `w` generate the functions on `G`
invariant under right translation by `N`, and the orbit of `w` is closed. -/
theorem exists_isClosed_orbit_of_reductive_identityComponent [CharZero k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (I : HopfIdeal k H)
    (hred : reductiveCommHopfAlgProperty (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.identityComponent
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (FiniteTypeCommHopfAlgCat.quotient H I)))) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k H V)
      (_ : Module.Finite k V) (w : V), Comodule.stabilizerHopfIdeal k H w = I ∧
        (Comodule.orbitCoordinates (H := H) w).range = I.coinvariants ∧
        IsClosed (Set.range
          (PrimeSpectrum.comap (Comodule.orbitCoordinates (R := k) (H := H) w).toRingHom)) :=
  I.exists_isClosed_orbit_of_isLinearlyReductive (H := H.obj)
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      ((linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent _).mpr hred))

end HopfIdeal

end TauCeti
