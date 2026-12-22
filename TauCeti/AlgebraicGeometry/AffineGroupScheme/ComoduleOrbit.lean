/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.PointHom
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec

/-!
# Orbits of sections for an affine group scheme

Let `G = Spec H` act on an affine scheme `X = Spec A` over `Spec R`, by the action
`TauCeti.ComoduleAlgebra.specModObj` of a coaction of `H` on `A`. A section `x` of `X` is given by
an algebra map `q : A → R`. This file describes the orbit of `x` by the orbit map
`TauCeti.ComoduleAlgebra.orbitAlgHom : A → H` of `q`. The action is the left action
`g • x = x · g⁻¹`, so the orbit morphism `G ⟶ X` contains the antipode of `H`.

## Main results

* `TauCeti.ComoduleAlgebra.orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom`: the orbit morphism of a
  section is the spectrum of its orbit map, composed with the antipode.
* `TauCeti.ComoduleAlgebra.orbitClosure_eq_zeroLocus_ker_orbitAlgHom`: the orbit closure of a
  section is the zero locus of the kernel of its orbit map.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The orbit morphism `g ↦ g • x` is the spectrum of the orbit map `A → H`, composed with the
antipode, for the section `x` of `X = Spec A` that is given by `q : A → R`. -/
theorem orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    orbitMap 𝐆[R, H] x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((HopfAlgebra.antipodeAlgHom R H).comp (orbitAlgHom H q))).op := by
  have h₁ : toUnit 𝐆[R, H] ≫ x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.ofId R H).comp q)).op := by
    rw [CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, ← hq, ← Category.assoc]
    exact congrArg (· ≫ x) (toUnit_unique _ _)
  have h₂ : (HopfAlgebra.antipodeAlgHom R H).comp (orbitAlgHom H q) =
      ((Algebra.ofId R H).comp q).pointAct (toConv (HopfAlgebra.antipodeAlgHom R H)) := by
    rw [orbitAlgHom_def, AlgHom.comp_pointAct, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_id, ← AlgHom.comp_assoc, Algebra.comp_ofId]
  rw [h₂, ← Category.id_comp (orbitMap 𝐆[R, H] x), comp_orbitMap, h₁]
  have h := specModObj_smul_map R H A H (AlgHom.id R H) ((Algebra.ofId R H).comp q)
  have hid : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (AlgHom.id R H)).op = 𝟙 𝐆[R, H] :=
    (algSpec (CommRingCat.of R)).map_id _
  rw [hid] at h
  rwa [AlgHom.pointAct_def, ofConv_toConv]

/-- **The orbit closure is the zero locus of the kernel of the orbit map** `A → H`, for the section
`x` of `X = Spec A` that is given by `q : A → R`. If `H` is flat, this kernel is a stable ideal by
`coact_mem_map_includeLeft_ker` and `coact_orbitAlgHom`. -/
theorem orbitClosure_eq_zeroLocus_ker_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    SchemeAction.orbitClosure 𝐆[R, H] x =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom H q : A →+* H) : Set A) := by
  have hinj : Function.Injective (HopfAlgebra.antipodeAlgHom R H : H →+* H) := by
    rw [← HopfAlgebra.antipodeAlgEquiv_toRingHom]
    exact (HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)).injective
  rw [← RingHom.ker_comp_of_injective (orbitAlgHom H q : A →+* H) hinj,
    SchemeAction.orbitClosure_def,
    SchemeAction.orbit_def, orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom hq,
    algSpec_map_left_ofAlgHom]
  exact PrimeSpectrum.closure_range_comap _

end TauCeti.ComoduleAlgebra
