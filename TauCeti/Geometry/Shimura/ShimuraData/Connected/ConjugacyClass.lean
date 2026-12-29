/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ConjugacyClass
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Data.Setoid.Basic
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Conjugacy classes under the identity component of the real points

Let `G` be a real affine group. A connected Shimura datum marks a class of homomorphisms from the
Deligne torus to `G` under conjugation by the identity component `G(ℝ)⁺` of the real points, rather
than by all of `G(ℝ)`. This file gives these classes, their functoriality in `G`, and the full
conjugacy class containing such a class.

A homomorphism `G → G'` is continuous on real points, so it carries `G(ℝ)⁺` into `G'(ℝ)⁺` and
induces a map of classes.

## Main declarations

* `TauCeti.ShimuraData.ConnectedConjugacyClass`: the `G(ℝ)⁺`-conjugacy classes of homomorphisms
  from the Deligne torus to `G`.
* `TauCeti.ShimuraData.ConnectedConjugacyClass.map`: the map of classes induced by a homomorphism
  of groups, which is a bijection `mapEquiv` for an isomorphism.
* `TauCeti.ShimuraData.ConnectedConjugacyClass.toConjugacyClass`: the `G(ℝ)`-conjugacy class
  containing a `G(ℝ)⁺`-conjugacy class.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definition 4.22.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.ShimuraData

/-- Conjugacy classes, under the identity component `G(ℝ)⁺` of the real points, of algebraic
homomorphisms from the Deligne torus to the affine group `G` with coordinate Hopf algebra `H`. Use
`MulAction.orbitRel.Quotient.orbit` for the set of homomorphisms in a class. -/
abbrev ConnectedConjugacyClass (H : CommHopfAlgCat ℝ) :=
  MulAction.orbitRel.Quotient (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ)))
    (H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

namespace ConnectedConjugacyClass

variable {H K L : CommHopfAlgCat ℝ}

/-- The conjugacy class of an algebraic Deligne torus homomorphism under the identity component of
the real points. -/
noncomputable def ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) : ConnectedConjugacyClass H :=
  ⟦h⟧

/-- The members of the class of a homomorphism are its orbit under the identity component of the
real points. -/
@[simp]
theorem orbit_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    (ofHom h).orbit =
      MulAction.orbit (Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ))) h :=
  (rfl)

/-- A homomorphism belongs to a class exactly when it represents that class. -/
theorem mem_orbit_iff {h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    {X : ConnectedConjugacyClass H} : h ∈ X.orbit ↔ ofHom h = X :=
  MulAction.orbitRel.Quotient.mem_orbit

/-- Two homomorphisms define the same class exactly when an element of the identity component
conjugates one to the other. -/
theorem ofHom_eq_ofHom_iff {h h' : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} :
    ofHom h = ofHom h' ↔
      ∃ g ∈ Subgroup.connectedComponentOfOne (WithConv (H →ₐ[ℝ] ℝ)), g • h' = h := by
  rw [← mem_orbit_iff, orbit_ofHom, MulAction.mem_orbit_iff]
  simp only [Subtype.exists, Subgroup.mk_smul, exists_prop]

/-- The map of classes induced by a homomorphism of groups, by composition. -/
noncomputable def map (f : K ⟶ H) : ConnectedConjugacyClass H → ConnectedConjugacyClass K :=
  MulActionHom.orbitRelQuotientMap
    (σ := fun g ↦ ⟨BialgHom.mapDomain f.hom g.val, Subgroup.map_connectedComponentOfOne_le
      f.hom.continuous_mapDomain (Subgroup.mem_map_of_mem _ g.property)⟩)
    ⟨(f ≫ ·), fun g h ↦ f.comp_smul g.val h⟩

/-- The image class is obtained by composing any representative with the homomorphism of groups. -/
@[simp]
theorem map_ofHom (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    map f (ofHom h) = ofHom (f ≫ h) :=
  MulActionHom.orbitRelQuotientMap_mk _ h

/-- The identity homomorphism induces the identity on classes. -/
@[simp]
theorem map_id (X : ConnectedConjugacyClass H) : map (𝟙 H) X = X := by
  obtain ⟨h, hh⟩ := X.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, map_ofHom, Category.id_comp]

/-- The map on classes respects composition of homomorphisms of groups. -/
@[simp]
theorem map_comp (f : L ⟶ K) (g : K ⟶ H) (X : ConnectedConjugacyClass H) :
    map (f ≫ g) X = map f (map g X) := by
  obtain ⟨h, hh⟩ := X.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, map_ofHom, map_ofHom, map_ofHom, Category.assoc]

/-- To identify the image class, it suffices to compose one member of the source class. -/
theorem map_eq_iff_mem_orbit (f : K ⟶ H) {X : ConnectedConjugacyClass H}
    {Y : ConnectedConjugacyClass K} (h : X.orbit) : map f X = Y ↔ f ≫ h.val ∈ Y.orbit := by
  rw [mem_orbit_iff, ← map_ofHom, mem_orbit_iff.mp h.property]

/-- An isomorphism of affine groups induces a bijection between their classes. -/
noncomputable def mapEquiv (e : K ≅ H) :
    ConnectedConjugacyClass H ≃ ConnectedConjugacyClass K where
  toFun := map e.hom
  invFun := map e.inv
  left_inv X := by rw [← map_comp, e.inv_hom_id, map_id]
  right_inv X := by rw [← map_comp, e.hom_inv_id, map_id]

/-- The bijection induced by an isomorphism is the map of classes induced by its underlying
homomorphism. -/
@[simp]
theorem mapEquiv_apply (e : K ≅ H) (X : ConnectedConjugacyClass H) :
    mapEquiv e X = map e.hom X :=
  (rfl)

/-- The inverse of the bijection induced by an isomorphism is induced by the inverse
isomorphism. -/
@[simp]
theorem mapEquiv_symm (e : K ≅ H) : (mapEquiv e).symm = mapEquiv e.symm :=
  (rfl)

/-- Membership in the image class under an isomorphism of affine groups. -/
@[simp]
theorem mem_orbit_map_iso_hom_iff (e : K ≅ H) {X : ConnectedConjugacyClass H}
    {h : K ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} :
    h ∈ (map e.hom X).orbit ↔ e.inv ≫ h ∈ X.orbit := by
  rw [mem_orbit_iff, mem_orbit_iff, ← map_ofHom, ← mapEquiv_apply, ← e.symm_hom,
    ← mapEquiv_apply, ← mapEquiv_symm, Equiv.symm_apply_eq]

/-- The conjugation action on homomorphisms into a real scalar extension. This local instance lets
instance search find the existing action although the coordinate algebra is a scalar extension. -/
noncomputable local instance {A : CommHopfAlgCat.{0} ℚ} {B : CommHopfAlgCat ℝ} :
    MulAction (WithConv (CommHopfAlgCat.baseChange (K := ℝ) A →ₐ[ℝ] ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

/-- Membership in the image class under the base change of an isomorphism of rational groups. -/
@[simp]
theorem mem_orbit_map_baseChangeMap_iso_hom_iff {A B : CommHopfAlgCat.{0} ℚ} (e : B ≅ A)
    {X : ConnectedConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) A)}
    {h : CommHopfAlgCat.baseChange (K := ℝ) B ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} :
    h ∈ (map (CommHopfAlgCat.baseChangeMap e.hom) X).orbit ↔
      CommHopfAlgCat.baseChangeMap e.inv ≫ h ∈ X.orbit := by
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, CommHopfAlgCat.baseChangeFunctor_map] using
    mem_orbit_map_iso_hom_iff ((CommHopfAlgCat.baseChangeFunctor (K := ℝ)).mapIso e) (h := h)

/-- The full conjugacy class containing a conjugacy class under the identity component. -/
noncomputable def toConjugacyClass : ConnectedConjugacyClass H → ConjugacyClass H :=
  Setoid.map_of_le (MulAction.orbitRel_subgroup_le _)

/-- The full class containing the class of a homomorphism is its full conjugacy class. -/
@[simp]
theorem toConjugacyClass_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    toConjugacyClass (ofHom h) = ConjugacyClass.ofHom h :=
  (ConjugacyClass.mem_orbit_iff.mp
    (MulAction.orbitRel.Quotient.mem_orbit.mpr (Setoid.map_of_le_mk _ h).symm)).symm

/-- A class under the identity component is contained in its full conjugacy class. -/
theorem orbit_subset_orbit_toConjugacyClass (X : ConnectedConjugacyClass H) :
    X.orbit ⊆ X.toConjugacyClass.orbit := fun h hh ↦ by
  rw [ConjugacyClass.mem_orbit_iff, ← mem_orbit_iff.mp hh, toConjugacyClass_ofHom]

/-- Passing to the full conjugacy class commutes with homomorphisms of groups. -/
@[simp]
theorem toConjugacyClass_map (f : K ⟶ H) (X : ConnectedConjugacyClass H) :
    (map f X).toConjugacyClass = X.toConjugacyClass.map f := by
  obtain ⟨h, hh⟩ := X.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, map_ofHom, toConjugacyClass_ofHom, toConjugacyClass_ofHom,
    ConjugacyClass.map_ofHom]

/-- Every full conjugacy class contains a class under the identity component. -/
theorem toConjugacyClass_surjective :
    Function.Surjective (toConjugacyClass : ConnectedConjugacyClass H → ConjugacyClass H) :=
  _root_.Setoid.map_of_le_surjective _

end ConnectedConjugacyClass

end TauCeti.ShimuraData
