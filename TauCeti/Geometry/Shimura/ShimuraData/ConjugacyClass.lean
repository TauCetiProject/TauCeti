/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Basic

import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Product

/-!
# Deligne torus conjugacy classes

The point space of a pure Shimura datum is a full real conjugacy class of algebraic
homomorphisms from the Deligne torus. The orbit quotient indexes these classes, and the
orbit itself consists of the homomorphisms in the class. An algebraic group homomorphism
induces a map of classes and a map on their members. For a rational group homomorphism
these constructions apply to its scalar extension to the reals.

A conjugacy class of homomorphisms to a product group is the same as a pair of conjugacy classes
of homomorphisms to the factors (`TauCeti.ShimuraData.ConjugacyClass.prodEquiv`).

See J. S. Milne, *Introduction to Shimura Varieties*, Definitions 5.5 and 5.15.
-/

public section

open CategoryTheory

namespace TauCeti.ShimuraData

/-- Full real conjugacy classes of algebraic homomorphisms from the Deligne torus to the
affine group with coordinate Hopf algebra `H`. Use `MulAction.orbitRel.Quotient.orbit` for the
set of homomorphisms in a class. -/
abbrev ConjugacyClass (H : CommHopfAlgCat ℝ) :=
  MulAction.orbitRel.Quotient (HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ))
    (H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

namespace ConjugacyClass

variable {H K L : CommHopfAlgCat ℝ}

/-- The full real conjugacy class of an algebraic Deligne torus homomorphism. -/
noncomputable def ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) : ConjugacyClass H :=
  ⟦h⟧

/-- The members of the class of a homomorphism are its orbit under the real points. -/
@[simp]
theorem orbit_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    (ofHom h).orbit =
      MulAction.orbit (HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ)) h :=
  (rfl)

/-- A homomorphism belongs to a class exactly when it represents that class. -/
theorem mem_orbit_iff {h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} {X : ConjugacyClass H} :
    h ∈ X.orbit ↔ ofHom h = X :=
  MulAction.orbitRel.Quotient.mem_orbit

/-- The full conjugacy class containing the composites with an algebraic group homomorphism. -/
noncomputable def map (f : K ⟶ H) (X : ConjugacyClass H) : ConjugacyClass K :=
  Quotient.map (fun h ↦ f ≫ h) (by
    intro h h' hh'
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hh'
    exact MulAction.orbitRel_apply.mpr
      ⟨BialgHom.mapDomain f.hom g,
        (f.comp_smul g h').symm.trans (congrArg (f ≫ ·) hg)⟩) X

/-- The image class is obtained by composing any representative with the target map. -/
@[simp]
theorem map_ofHom (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    map f (ofHom h) = ofHom (f ≫ h) :=
  (rfl)

/-- The identity morphism preserves each conjugacy class. -/
@[simp]
theorem map_id (X : ConjugacyClass H) : map (𝟙 H) X = X := by
  induction X using Quotient.inductionOn with
  | _ h =>
    exact (map_ofHom (𝟙 H) h).trans (congrArg ofHom (Category.id_comp h))

/-- The map on conjugacy classes respects composition of group homomorphisms. -/
@[simp]
theorem map_comp (f : L ⟶ K) (g : K ⟶ H) (X : ConjugacyClass H) :
    map (f ≫ g) X = map f (map g X) := by
  induction X using Quotient.inductionOn with
  | _ h =>
    calc
      map (f ≫ g) (ofHom h) = ofHom ((f ≫ g) ≫ h) := map_ofHom (f ≫ g) h
      _ = ofHom (f ≫ g ≫ h) := congrArg ofHom (Category.assoc f g h)
      _ = map f (ofHom (g ≫ h)) := (map_ofHom f (g ≫ h)).symm
      _ = map f (map g (ofHom h)) := congrArg (map f) (map_ofHom g h).symm

/-- To identify the image class, it suffices to compose one member of the source class. -/
theorem map_eq_iff_mem_orbit (f : K ⟶ H) {X : ConjugacyClass H} {Y : ConjugacyClass K}
    (h : X.orbit) : map f X = Y ↔ f ≫ h.val ∈ Y.orbit := by
  rw [mem_orbit_iff, ← map_ofHom, mem_orbit_iff.mp h.property]

/-- Composition sends all members of `X` to `Y` exactly when the image class is `Y`. -/
theorem mapsTo_iff (f : K ⟶ H) (X : ConjugacyClass H) (Y : ConjugacyClass K) :
    Set.MapsTo (f ≫ ·) X.orbit Y.orbit ↔ map f X = Y := by
  constructor
  · intro hf
    obtain ⟨h, hh⟩ := X.nonempty_orbit
    exact (map_eq_iff_mem_orbit f ⟨h, hh⟩).mpr (hf hh)
  · exact fun hf h hh ↦ (map_eq_iff_mem_orbit f ⟨h, hh⟩).mp hf

/-- Membership in the image class under an isomorphism of target groups. -/
@[simp]
theorem mem_orbit_map_iso_hom_iff (e : K ≅ H) {X : ConjugacyClass H}
    {h : K ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} :
    h ∈ (map e.hom X).orbit ↔ e.inv ≫ h ∈ X.orbit := by
  rw [mem_orbit_iff, mem_orbit_iff, ← map_ofHom]
  constructor
  · intro hX
    rw [hX, ← map_comp, e.inv_hom_id, map_id]
  · rintro rfl
    rw [← map_comp, e.hom_inv_id, map_id]

/-- The map on actual homomorphisms in the conjugacy classes. -/
noncomputable def mapPoint (f : K ⟶ H) (X : ConjugacyClass H) : X.orbit → (map f X).orbit :=
  ((mapsTo_iff f X (map f X)).mpr rfl).restrict _ _ _

/-- On underlying homomorphisms the point map is composition. -/
@[simp]
theorem coe_mapPoint (f : K ⟶ H) (X : ConjugacyClass H) (h : X.orbit) :
    (mapPoint f X h : K ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) = f ≫ h.val :=
  (rfl)

/-- The point map is equivariant for the map on real points. -/
theorem mapPoint_smul (f : K ⟶ H) (X : ConjugacyClass H)
    (g : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ)) (h : X.orbit) :
    mapPoint f X (g • h) = BialgHom.mapDomain f.hom g • mapPoint f X h := by
  apply Subtype.ext
  simp only [coe_mapPoint, MulAction.orbitRel.Quotient.orbit.coe_smul]
  exact f.comp_smul g h.val

/-- Composition with a group immersion is injective on each class. The categorical hypothesis
also allows any target map whose coordinate homomorphism is an epimorphism. -/
theorem mapPoint_injective (f : K ⟶ H) [Epi f] (X : ConjugacyClass H) :
    Function.Injective (mapPoint f X) := by
  intro h h' heq
  apply Subtype.ext
  apply (cancel_epi f).mp
  exact congrArg Subtype.val heq

/-- The image of the point map is the orbit under the image of the real points of the source
group. The full conjugacy class in the target uses all real points of the target group. -/
theorem range_coe_mapPoint (f : K ⟶ H) (X : ConjugacyClass H) (h : X.orbit) :
    Set.range (fun x ↦ (mapPoint f X x).val) =
      MulAction.orbit (BialgHom.mapDomain (A := ℝ) f.hom).range (f ≫ h.val) := by
  have hX := mem_orbit_iff.mp h.property
  have horbit : X.orbit =
      MulAction.orbit (HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ)) h.val :=
    (congrArg MulAction.orbitRel.Quotient.orbit hX).symm.trans
      (orbit_ofHom h.val)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp ((Set.ext_iff.mp horbit x.val).mp x.property)
    exact MulAction.mem_orbit_iff.mpr ⟨⟨_, ⟨g, rfl⟩⟩,
      (f.comp_smul g h.val).symm.trans (congrArg (f ≫ ·) hg)⟩
  · rintro ⟨⟨_, g, rfl⟩, hg⟩
    exact ⟨g • h, (f.comp_smul g h.val).trans hg⟩

/-- The full conjugacy class into a commutative affine group, in particular a torus,
consists of a single homomorphism. -/
theorem subsingleton_orbit [Coalgebra.IsCocomm ℝ H] (X : ConjugacyClass H) :
    Subsingleton X.orbit := by
  obtain ⟨h, hh⟩ := X.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, orbit_ofHom, Set.subsingleton_coe,
    MulAction.subsingleton_orbit_iff_mem_fixedPoints, MulAction.mem_fixedPoints]
  exact fun g ↦ CommHopfAlgCat.smul_hom_of_isCocomm g h

section Prod

open TensorProduct
open _root_.CommHopfAlgCat (includeLeft includeRight tensorProductDesc)

/-- The conjugation action on homomorphisms into a product group. This local instance lets instance
search find the existing action although the coordinate algebra is a tensor product. -/
noncomputable local instance :
    MulAction (HopfAlgebra.points (R := ℝ) (H := H ⊗[ℝ] K) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.of ℝ (H ⊗[ℝ] K) ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.of ℝ (H ⊗[ℝ] K))
    (L := CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The conjugacy class of homomorphisms to a product group whose components lie in two given
classes. -/
noncomputable def prod (X : ConjugacyClass H) (Y : ConjugacyClass K) :
    ConjugacyClass (CommHopfAlgCat.of ℝ (H ⊗[ℝ] K)) :=
  Quotient.map₂ (fun h k ↦ tensorProductDesc h k) (by
    intro h h' hh' k k' hk'
    obtain ⟨a, rfl⟩ := MulAction.orbitRel_apply.mp hh'
    obtain ⟨b, rfl⟩ := MulAction.orbitRel_apply.mp hk'
    refine MulAction.orbitRel_apply.mpr
      ⟨AffineGroup.Product.pointsMulEquiv.symm (a, b), ?_⟩
    have hab := AffineGroup.Product.pointsMulEquiv.apply_symm_apply (a, b)
    rw [AffineGroup.Product.pointsMulEquiv_apply, Prod.mk_inj] at hab
    apply CommHopfAlgCat.tensorProduct_hom_ext
    · refine ((includeLeft H K).comp_smul _ _).trans ?_
      rw [CommHopfAlgCat.includeLeft_tensorProductDesc,
        CommHopfAlgCat.includeLeft_tensorProductDesc]
      exact congrArg (· • h') hab.1
    · refine ((includeRight H K).comp_smul _ _).trans ?_
      rw [CommHopfAlgCat.includeRight_tensorProductDesc,
        CommHopfAlgCat.includeRight_tensorProductDesc]
      exact congrArg (· • k') hab.2) X Y

/-- The product class is represented by the pair of any two representatives. -/
@[simp]
theorem prod_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)
    (k : K ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    prod (ofHom h) (ofHom k) = ofHom (tensorProductDesc h k) :=
  (rfl)

/-- The left component of a product class. -/
@[simp]
theorem map_includeLeft_prod (X : ConjugacyClass H) (Y : ConjugacyClass K) :
    map (includeLeft H K) (prod X Y) = X := by
  obtain ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ := And.intro X.nonempty_orbit Y.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, ← mem_orbit_iff.mp hk, prod_ofHom, map_ofHom,
    CommHopfAlgCat.includeLeft_tensorProductDesc]

/-- The right component of a product class. -/
@[simp]
theorem map_includeRight_prod (X : ConjugacyClass H) (Y : ConjugacyClass K) :
    map (includeRight H K) (prod X Y) = Y := by
  obtain ⟨⟨h, hh⟩, ⟨k, hk⟩⟩ := And.intro X.nonempty_orbit Y.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, ← mem_orbit_iff.mp hk, prod_ofHom, map_ofHom,
    CommHopfAlgCat.includeRight_tensorProductDesc]

/-- Every conjugacy class of homomorphisms to a product is the product of its components. -/
@[simp]
theorem prod_map_includeLeft_map_includeRight
    (Z : ConjugacyClass (CommHopfAlgCat.of ℝ (H ⊗[ℝ] K))) :
    prod (map (includeLeft H K) Z) (map (includeRight H K) Z) = Z := by
  obtain ⟨z, hz⟩ := Z.nonempty_orbit
  rw [← mem_orbit_iff.mp hz, map_ofHom, map_ofHom, prod_ofHom]
  congr 1
  apply CommHopfAlgCat.tensorProduct_hom_ext <;> simp

/-- The image of a class under the homomorphism to a product group with given components is the
product of its images under the components. -/
@[simp]
theorem map_tensorProductDesc (f : H ⟶ L) (g : K ⟶ L) (X : ConjugacyClass L) :
    map (tensorProductDesc f g) X = prod (map f X) (map g X) := by
  rw [← prod_map_includeLeft_map_includeRight (map (tensorProductDesc f g) X), ← map_comp,
    ← map_comp, CommHopfAlgCat.includeLeft_tensorProductDesc,
    CommHopfAlgCat.includeRight_tensorProductDesc]

/-- Conjugacy classes of homomorphisms to a product group are pairs of conjugacy classes. -/
noncomputable def prodEquiv :
    ConjugacyClass (CommHopfAlgCat.of ℝ (H ⊗[ℝ] K)) ≃ ConjugacyClass H × ConjugacyClass K where
  toFun Z := (map (includeLeft H K) Z, map (includeRight H K) Z)
  invFun P := prod P.1 P.2
  left_inv := prod_map_includeLeft_map_includeRight
  right_inv P := Prod.ext (map_includeLeft_prod P.1 P.2) (map_includeRight_prod P.1 P.2)

/-- The components of a class under `prodEquiv`. -/
@[simp]
theorem prodEquiv_apply (Z : ConjugacyClass (CommHopfAlgCat.of ℝ (H ⊗[ℝ] K))) :
    prodEquiv Z = (map (includeLeft H K) Z, map (includeRight H K) Z) :=
  (rfl)

/-- The inverse of `prodEquiv` is the product of classes. -/
@[simp]
theorem prodEquiv_symm_apply (P : ConjugacyClass H × ConjugacyClass K) :
    prodEquiv.symm P = prod P.1 P.2 :=
  (rfl)

/-- A homomorphism to a product group lies in a product class exactly when its two components lie
in the respective classes. -/
@[simp]
theorem mem_orbit_prod_iff {X : ConjugacyClass H} {Y : ConjugacyClass K}
    {h : CommHopfAlgCat.of ℝ (H ⊗[ℝ] K) ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} :
    h ∈ (prod X Y).orbit ↔ includeLeft H K ≫ h ∈ X.orbit ∧ includeRight H K ≫ h ∈ Y.orbit := by
  rw [mem_orbit_iff, mem_orbit_iff, mem_orbit_iff, ← map_ofHom, ← map_ofHom,
    ← prodEquiv.injective.eq_iff, prodEquiv_apply, prodEquiv_apply, map_includeLeft_prod,
    map_includeRight_prod, Prod.mk_inj]

end Prod

end ConjugacyClass

end TauCeti.ShimuraData
