/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Basic

import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Deligne torus conjugacy classes

The point space of a pure Shimura datum is a full real conjugacy class of algebraic
homomorphisms from the Deligne torus. The orbit quotient indexes these classes, and the
orbit itself consists of the homomorphisms in the class. An algebraic group homomorphism
induces a map of classes and a map on their members. For a rational group homomorphism
these constructions apply to its scalar extension to the reals.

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

/-- **An isomorphism of affine groups identifies the members of corresponding conjugacy classes**:
composition with the isomorphism is a bijection from the members of `X` to those of its image class
`Y`, with inverse composition with the inverse isomorphism. -/
noncomputable def mapPointEquiv (e : K ≅ H) {X : ConjugacyClass H} {Y : ConjugacyClass K}
    (hXY : map e.hom X = Y) : X.orbit ≃ Y.orbit where
  toFun h := ⟨e.hom ≫ h.val, (map_eq_iff_mem_orbit e.hom h).mp hXY⟩
  invFun h := ⟨e.inv ≫ h.val, (map_eq_iff_mem_orbit e.inv h).mp (by
    rw [← hXY, ← map_comp, e.inv_hom_id, map_id])⟩
  left_inv h := Subtype.ext (e.inv_hom_id_assoc h.val)
  right_inv h := Subtype.ext (e.hom_inv_id_assoc h.val)

section mapPointEquiv

variable (e : K ≅ H) {X : ConjugacyClass H} {Y : ConjugacyClass K} (hXY : map e.hom X = Y)

/-- On underlying homomorphisms the bijection is composition with the isomorphism. -/
@[simp]
theorem coe_mapPointEquiv_apply (h : X.orbit) :
    (mapPointEquiv e hXY h : K ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) = e.hom ≫ h.val :=
  (rfl)

/-- On underlying homomorphisms the inverse bijection is composition with the inverse
isomorphism. -/
@[simp]
theorem coe_mapPointEquiv_symm_apply (h : Y.orbit) :
    ((mapPointEquiv e hXY).symm h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) = e.inv ≫ h.val :=
  (rfl)

/-- The bijection is equivariant for the map on real points. -/
@[simp]
theorem mapPointEquiv_smul (g : HopfAlgebra.points (R := ℝ) (H := H) (CommAlgCat.of ℝ ℝ))
    (h : X.orbit) :
    mapPointEquiv e hXY (g • h) = BialgHom.mapDomain e.hom.hom g • mapPointEquiv e hXY h :=
  Subtype.ext (e.hom.comp_smul g h.val)

/-- The inverse bijection is equivariant for the map on real points. -/
@[simp]
theorem mapPointEquiv_symm_smul (g : HopfAlgebra.points (R := ℝ) (H := K) (CommAlgCat.of ℝ ℝ))
    (h : Y.orbit) :
    (mapPointEquiv e hXY).symm (g • h) =
      BialgHom.mapDomain e.inv.hom g • (mapPointEquiv e hXY).symm h :=
  Subtype.ext (e.inv.comp_smul g h.val)

end mapPointEquiv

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

end ConjugacyClass

end TauCeti.ShimuraData
