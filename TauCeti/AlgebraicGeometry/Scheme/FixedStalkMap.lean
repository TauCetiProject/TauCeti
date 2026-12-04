/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Stalk maps at fixed points

A scheme endomorphism fixing a point induces an endomorphism of the local ring there. These
stalk maps respect identities, composition in reverse order, and powers.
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
theorem stalkMap_fixedStalkMap {t : X ⟶ X} (i : Y ⟶ X) (z : Y) (hi : i ≫ t = i) :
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

end AlgebraicGeometry.Scheme.Hom
