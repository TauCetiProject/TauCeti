/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ExtendedPureInnerTwist.KottwitzSet
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Kernel
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.GaloisCohomology

import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.NewtonKernel

/-!
# Pure inner twists as extended pure inner twists

Let `G` be an affine group over a nonarchimedean local field `E`, and let `σ` be the arithmetic
Frobenius of the maximal unramified extension `E^{ur}`. A pure inner twist `(G', ψ, z)` of `G` split
by `E^{ur}` gives the extended pure inner twist `(G', ψ, z(σ))`. The point `b = z(σ)` is basic:
its Newton morphism is trivial, because the classes from Galois cohomology are in the Newton kernel
(`TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_mem_newtonKernel`).

On isomorphism classes this is the map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`. This map is injective,
so no isomorphism classes of pure inner twists are identified.

## Main definitions

* `TauCeti.PureInnerTwist.toExtendedPureInnerTwist`: the functor `(G', ψ, z) ↦ (G', ψ, z(σ))`.

## Main results

* `TauCeti.PureInnerTwist.kottwitzClass_toExtendedPureInnerTwist_mem_newtonKernel`: the Newton
  morphism of `z(σ)` is trivial.
* `TauCeti.PureInnerTwist.kottwitzClass_toExtendedPureInnerTwist`: the class in `B(G)` is the image
  of the class in `H¹`.
* `TauCeti.PureInnerTwist.nonempty_iso_toExtendedPureInnerTwist_iff`: two pure inner twists are
  isomorphic exactly when the extended pure inner twists are.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints MaxUnramifiedCompletion

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

namespace PureInnerTwist

variable {H : _root_.CommHopfAlgCat.{u} E}

/-- The value at the Frobenius of a cocycle is a representative of the image of its class. -/
private theorem nonabelianH1ToKottwitzSet_mk_eq
    (z : NonabelianH1.Cocycle Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    nonabelianH1ToKottwitzSet E H (.mk z) = .mk _ ((equiv E H (Breve E)).symm
      (mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (z (unramifiedFrobenius E)))) := by
  rw [nonabelianH1ToKottwitzSet_mk, equiv_symm_mapValue]

/-- **Pure inner twists as extended pure inner twists.** The functor from pure inner twists of `G`
split by `E^{ur}` to extended pure inner twists sends `(G', ψ, z)` to `(G', ψ, z(σ))`, for the
arithmetic Frobenius `σ`, and an isomorphism `(f, g)` to `(f, g)`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose] noncomputable def toExtendedPureInnerTwist :
    PureInnerTwist H (Unramified E) ⥤ ExtendedPureInnerTwist H where
  obj P :=
    { form := P.form
      iso := P.iso
      point := P.cocycle (unramifiedFrobenius E)
      isBasic := by
        rw [← nonabelianH1ToKottwitzSet_mk_eq]
        exact KottwitzSet.isBasic_of_mem_newtonKernel
          (nonabelianH1ToKottwitzSet_mem_newtonKernel _)
      scalarConj_iso := P.scalarConj_iso _ }
  map {P Q} a :=
    { iso := RigidInnerTwist.Hom.iso a
      point := mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (RigidInnerTwist.Hom.point a)
      baseChangeMap_comp := by
        rw [ExtendedPureInnerTwist.breveIso_def, ExtendedPureInnerTwist.breveIso_def]
        have h := congrArg (extendScalars (Breve E)) (RigidInnerTwist.Hom.baseChangeMap_comp a)
        rwa [extendScalars_comp, extendScalars_comp, extendScalars_baseChangeMap,
          extendScalars_conjIso_hom, ← extendScalarsIso_hom, ← extendScalarsIso_hom] at h
      brevePoint_eq := by
        rw [ExtendedPureInnerTwist.brevePoint_def, ExtendedPureInnerTwist.brevePoint_def]
        exact (congrArg _ (RigidInnerTwist.Hom.cocycle_eq a _)).trans
          (mapValue_mul_mul_smul_inv (fun x ↦ (frobenius_coe x).symm) _ _) }
  map_id P := ExtendedPureInnerTwist.hom_ext (map_one _)
  map_comp a b := ExtendedPureInnerTwist.hom_ext (map_mul _ _ _)

variable (P Q : PureInnerTwist H (Unramified E))

/-- The group underlying the extended pure inner twist of `(G', ψ, z)` is `G'`. -/
@[simp]
theorem toExtendedPureInnerTwist_obj_form :
    ((toExtendedPureInnerTwist (H := H)).obj P).form = P.form :=
  (rfl)

/-- The isomorphism over `E^{ur}` of the extended pure inner twist of `(G', ψ, z)` is `ψ`. -/
@[simp]
theorem toExtendedPureInnerTwist_obj_iso :
    ((toExtendedPureInnerTwist (H := H)).obj P).iso = P.iso :=
  (rfl)

/-- The point of `G(E^{ur})` of the extended pure inner twist of `(G', ψ, z)` is `z(σ)`. -/
@[simp]
theorem toExtendedPureInnerTwist_obj_point :
    ((toExtendedPureInnerTwist (H := H)).obj P).point = P.cocycle (unramifiedFrobenius E) :=
  (rfl)

/-- The point of `G(Breve E)` of the extended pure inner twist of `(G', ψ, z)` is the image of
`z(σ)`. -/
@[simp]
theorem brevePoint_toExtendedPureInnerTwist :
    ((toExtendedPureInnerTwist (H := H)).obj P).brevePoint =
      mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (P.cocycle (unramifiedFrobenius E)) := by
  rw [ExtendedPureInnerTwist.brevePoint_def, toExtendedPureInnerTwist_obj_point]

/-- The isomorphism over `Breve E` of the extended pure inner twist of `(G', ψ, z)` is the extension
of `ψ`. -/
@[simp]
theorem breveIso_toExtendedPureInnerTwist :
    ((toExtendedPureInnerTwist (H := H)).obj P).breveIso = extendScalarsIso (Breve E) P.iso := by
  rw [ExtendedPureInnerTwist.breveIso_def]
  exact congrArg _ (toExtendedPureInnerTwist_obj_iso P)

variable {P Q} in
/-- The point of the image of an isomorphism `(f, g)` of pure inner twists is the image of `g` in
`G(Breve E)`. -/
@[simp]
theorem point_toExtendedPureInnerTwist_map (a : P ⟶ Q) :
    ExtendedPureInnerTwist.Hom.point ((toExtendedPureInnerTwist (H := H)).map a) =
      mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (RigidInnerTwist.Hom.point a) :=
  (rfl)

variable {P Q} in
/-- The isomorphism over `E` of the image of an isomorphism `(f, g)` of pure inner twists is `f`. -/
@[simp]
theorem iso_toExtendedPureInnerTwist_map (a : P ⟶ Q) :
    ExtendedPureInnerTwist.Hom.iso ((toExtendedPureInnerTwist (H := H)).map a) =
      RigidInnerTwist.Hom.iso a :=
  (rfl)

/-- **The class in `B(G)` of a pure inner twist** is the image of its cohomology class under
`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`. -/
@[simp]
theorem kottwitzClass_toExtendedPureInnerTwist :
    ((toExtendedPureInnerTwist (H := H)).obj P).kottwitzClass =
      nonabelianH1ToKottwitzSet E H P.cohomologyClass := by
  rw [cohomologyClass_def, nonabelianH1ToKottwitzSet_mk_eq,
    ExtendedPureInnerTwist.kottwitzClass_def, brevePoint_toExtendedPureInnerTwist]

/-- **The Newton morphism of a pure inner twist is trivial**: the class in `B(G)` of a pure inner
twist is in the Newton kernel. -/
theorem kottwitzClass_toExtendedPureInnerTwist_mem_newtonKernel :
    ((toExtendedPureInnerTwist (H := H)).obj P).kottwitzClass ∈
      KottwitzSet.newtonKernel E H := by
  rw [kottwitzClass_toExtendedPureInnerTwist]
  exact nonabelianH1ToKottwitzSet_mem_newtonKernel _

variable {P Q} in
/-- **Two pure inner twists are isomorphic exactly when they are isomorphic as extended pure inner
twists.** -/
theorem nonempty_iso_toExtendedPureInnerTwist_iff :
    Nonempty ((toExtendedPureInnerTwist (H := H)).obj P ≅
        (toExtendedPureInnerTwist (H := H)).obj Q) ↔
      Nonempty (P ≅ Q) := by
  rw [ExtendedPureInnerTwist.nonempty_iso_iff, kottwitzClass_toExtendedPureInnerTwist,
    kottwitzClass_toExtendedPureInnerTwist, (nonabelianH1ToKottwitzSet_injective E H).eq_iff,
    nonempty_iso_iff]

end PureInnerTwist

end TauCeti
