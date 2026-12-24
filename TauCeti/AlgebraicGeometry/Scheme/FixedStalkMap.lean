/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.CategoryTheory.Endomorphism
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra

/-!
# Stalk maps at fixed points

A scheme endomorphism fixing a point induces an endomorphism of the local ring there. These
stalk maps respect identities, composition in reverse order, and powers. Over an affine base
they preserve the induced algebra structures. Evaluation along a section over a local ring
can then detect whether an endomorphism fixes the section.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}}

/-- An endomorphism fixing `x` induces an endomorphism of the local ring at `x`. -/
noncomputable def fixedStalkMap (t : X ⟶ X) (x : X) (ht : t x = x) :
    X.presheaf.stalk x ⟶ X.presheaf.stalk x :=
  X.presheaf.stalkSpecializes (specializes_of_eq ht) ≫ t.stalkMap x

/-- The stalk endomorphism induces the given scheme endomorphism on the local spectrum. -/
@[reassoc]
theorem specMap_fixedStalkMap {t : X ⟶ X} {x : X} (ht : t x = x) :
    Spec.map (fixedStalkMap t x ht) ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ t := by
  rw [fixedStalkMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The induced stalk map is determined by the action on the spectrum of the stalk. -/
theorem fixedStalkMap_eq {t : X ⟶ X} {x : X} (ht : t x = x)
    {a : X.presheaf.stalk x ⟶ X.presheaf.stalk x}
    (ha : Spec.map a ≫ X.fromSpecStalk x = X.fromSpecStalk x ≫ t) :
    t.fixedStalkMap x ht = a :=
  Spec.map_injective ((cancel_mono (X.fromSpecStalk x)).mp
    ((specMap_fixedStalkMap ht).trans ha.symm))

/-- The identity on a scheme induces the identity map on each stalk. -/
@[simp]
theorem fixedStalkMap_id {x : X} : fixedStalkMap (𝟙 X) x rfl = 𝟙 _ :=
  fixedStalkMap_eq rfl (by simp)

/-- The stalk map of a composite of endomorphisms fixing a point composes in reverse order. -/
theorem fixedStalkMap_comp {s t : X ⟶ X} {x : X} (hs : s x = x) (ht : t x = x) :
    fixedStalkMap (s ≫ t) x (by rw [Scheme.Hom.comp_apply, hs, ht]) =
      fixedStalkMap t x ht ≫ fixedStalkMap s x hs := by
  apply fixedStalkMap_eq
  rw [Spec.map_comp, Category.assoc, specMap_fixedStalkMap, ← Category.assoc,
    specMap_fixedStalkMap, Category.assoc]

/-- An endomorphism fixing a morphism by postcomposition acts trivially after pullback
along its stalk map. -/
theorem fixedStalkMap_comp_stalkMap {t : X ⟶ X} (i : Y ⟶ X) (z : Y) (hi : i ≫ t = i) :
    fixedStalkMap t (i z) (by
      simpa only [Scheme.Hom.comp_apply] using congrArg (fun f : Y ⟶ X ↦ f z) hi) ≫
        i.stalkMap z = i.stalkMap z := by
  apply Spec.map_injective
  apply (cancel_mono (X.fromSpecStalk (i z))).mp
  rw [Spec.map_comp, Category.assoc, specMap_fixedStalkMap,
    Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hi, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- Every power of a scheme endomorphism fixes each of its fixed points. -/
theorem _root_.CategoryTheory.End.asHom_pow_apply_eq_of_fixed (t : End X) (x : X)
    (ht : t.asHom x = x) (n : ℕ) :
    (t ^ n).asHom x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, Scheme.Hom.comp_apply, ht, ih]

/-- The map on the stalk of a fixed point commutes with taking powers of an endomorphism. -/
theorem _root_.CategoryTheory.End.fixedStalkMap_pow (t : End X) (x : X)
    (ht : t.asHom x = x) (n : ℕ) :
    fixedStalkMap (t ^ n).asHom x (t.asHom_pow_apply_eq_of_fixed x ht n) =
      ((End.of (fixedStalkMap t.asHom x ht)) ^ n).asHom := by
  induction n with
  | zero => exact fixedStalkMap_id
  | succ n ih =>
    have h := fixedStalkMap_comp (s := t.asHom) (t := (t ^ n).asHom) ht
      (t.asHom_pow_apply_eq_of_fixed x ht n)
    rw [ih] at h
    convert h using 1
    · simp [pow_succ, End.mul_asHom]
    · simp [pow_succ', End.mul_asHom]

section AffineBase

variable {R : Type u} [CommRing R]

/-- The stalk endomorphism induced by a scheme endomorphism over an affine base is linear over
the base ring and preserves multiplication. It is `stalkAlgHom` for a structure morphism `f` given
explicitly. -/
noncomputable def fixedStalkAlgHom (t : X ⟶ X) (f : X ⟶ Spec (.of R)) (x : X) (ht : t x = x)
    (hbase : t ≫ f = f) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk x →ₐ[R] X.presheaf.stalk x :=
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  haveI : t.IsOver (Spec (.of R)) := ⟨hbase⟩
  t.stalkAlgHom R ht

/-- On elements, the algebra endomorphism of the stalk agrees with the induced ring map. -/
@[simp]
theorem fixedStalkAlgHom_apply (t : X ⟶ X) (f : X ⟶ Spec (.of R)) (x : X) (ht : t x = x)
    (hbase : t ≫ f = f) (y : X.presheaf.stalk x) :
    t.fixedStalkAlgHom f x ht hbase y = t.fixedStalkMap x ht y := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have : t.IsOver (Spec (.of R)) := ⟨hbase⟩
  rw [fixedStalkAlgHom, fixedStalkMap, stalkAlgHom_apply, CommRingCat.comp_apply]

/-- A power of a scheme endomorphism that is the identity induces the identity on the fixed
stalk, viewed as a linear endomorphism over the affine base. -/
theorem _root_.CategoryTheory.End.fixedStalkAlgHom_toLinearMap_pow_eq_one
    (t : End X) (f : X ⟶ Spec (.of R)) (x : X) (ht : t.asHom x = x)
    (hbase : t.asHom ≫ f = f) (n : ℕ) (hn : t ^ n = 1) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    (t.asHom.fixedStalkAlgHom f x ht hbase).toLinearMap ^ n = 1 := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  have he : fixedStalkMap (t ^ n).asHom x (t.asHom_pow_apply_eq_of_fixed x ht n) = 𝟙 _ := by
    apply fixedStalkMap_eq
    rw [hn]
    simp
  rw [t.fixedStalkMap_pow x ht] at he
  have hi (k : ℕ) (y : X.presheaf.stalk x) :
      ((t.asHom.fixedStalkAlgHom f x ht hbase).toLinearMap ^ k) y =
        (((End.of (fixedStalkMap t.asHom x ht)) ^ k).asHom) y := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, pow_succ, End.mul_asHom,
        CommRingCat.comp_apply]
      simpa only [AlgHom.toLinearMap_apply, fixedStalkAlgHom_apply] using
        ih (fixedStalkMap t.asHom x ht y)
  ext y
  simp only [hi, he, CommRingCat.id_apply, one_apply_eq_self]

variable [IsLocalRing R]

/-- Evaluation along a section over a local ring as an algebra homomorphism from the stalk
at the image of the closed point to the base ring. It is `stalkAlgHom` for the section, followed by
the identification of the stalk of `Spec R` at the closed point with `R`. -/
noncomputable def sectionStalkAlgHom (p : Spec (.of R) ⟶ X) (f : X ⟶ Spec (.of R))
    (hp : p ≫ f = 𝟙 _) :
    letI : X.Over (Spec (.of R)) := ⟨f⟩
    X.presheaf.stalk (p (IsLocalRing.closedPoint R)) →ₐ[R] R := by
  letI : X.Over (Spec (.of R)) := ⟨f⟩
  haveI : p.IsOver (Spec (.of R)) := ⟨by
    rw [specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact hp⟩
  exact (TauCeti.AlgebraicGeometry.StructureSheaf.closedPointStalkAlgEquiv R (.of R)).toAlgHom.comp
    (p.stalkAlgHom R rfl)

/-- The algebra homomorphism evaluating a section agrees with its ring map on stalk elements. -/
@[simp]
theorem sectionStalkAlgHom_apply (p : Spec (.of R) ⟶ X) (f : X ⟶ Spec (.of R))
    (hp : p ≫ f = 𝟙 _) (y : X.presheaf.stalk (p (IsLocalRing.closedPoint R))) :
    p.sectionStalkAlgHom f hp y = Scheme.stalkClosedPointTo p y := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  rw [sectionStalkAlgHom, AlgHom.comp_apply, stalkAlgHom_rfl_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.AlgebraicGeometry.StructureSheaf.closedPointStalkAlgEquiv_stalkMap]

/-- Evaluation along a section of the structure morphism is the identity on scalars. -/
theorem _root_.AlgebraicGeometry.Scheme.stalkClosedPointTo_algebraMap_of_section
    [X.Over (Spec (.of R))] {p : Spec (.of R) ⟶ X} (hp : p ≫ (X ↘ Spec (.of R)) = 𝟙 _) (r : R) :
    Scheme.stalkClosedPointTo p
      (algebraMap R (X.presheaf.stalk (p (IsLocalRing.closedPoint R))) r) = r := by
  have : p.IsOver (Spec (.of R)) := ⟨by
    rw [hp, specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]⟩
  rw [← TauCeti.AlgebraicGeometry.StructureSheaf.closedPointStalkAlgEquiv_stalkMap R,
    stalkMap_algebraMap, AlgEquiv.commutes, Algebra.algebraMap_self_apply]

/-- A section is invariant under an endomorphism over the affine base if evaluation at the
section is invariant under the induced endomorphism of the stalk at its closed point. -/
theorem section_comp_eq_of_stalk (p : Spec (.of R) ⟶ X) (f : X ⟶ Spec (.of R))
    (hp : p ≫ f = 𝟙 _) (t : X ⟶ X) (hbase : t ≫ f = f)
    (ht : t (p (IsLocalRing.closedPoint R)) = p (IsLocalRing.closedPoint R))
    (hEval : letI : X.Over (Spec (.of R)) := ⟨f⟩
      (p.sectionStalkAlgHom f hp).toLinearMap.comp
        (t.fixedStalkAlgHom f _ ht hbase).toLinearMap =
      (p.sectionStalkAlgHom f hp).toLinearMap) : p ≫ t = p := by
  let : X.Over (Spec (.of R)) := ⟨f⟩
  let a := Scheme.stalkClosedPointTo p
  let x := p (IsLocalRing.closedPoint R)
  have he : fixedStalkMap t x ht ≫ a = a := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, sectionStalkAlgHom_apply,
      fixedStalkAlgHom_apply, CategoryTheory.comp_apply, a, x] using DFunLike.congr_fun hEval y
  calc
    p ≫ t = Spec.map a ≫ X.fromSpecStalk x ≫ t :=
      (congrArg (· ≫ t) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk p).symm).trans
        (Category.assoc _ _ _)
    _ = Spec.map a ≫ Spec.map (fixedStalkMap t x ht) ≫ X.fromSpecStalk x := by
      rw [specMap_fixedStalkMap ht]
    _ = p := by
      rw [← Category.assoc, ← Spec.map_comp, he]
      exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk p

end AffineBase

end AlgebraicGeometry.Scheme.Hom
