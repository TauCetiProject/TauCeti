/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic

import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction

/-!
# Germs of constants on locally ringed spaces over a field

A morphism `f : X ⟶ Spec K` from a locally ringed space gives, at every point `x`, a ring
homomorphism from `K` to the stalk at `x`: the germs at `x` of the constants. For `X = Spec K` with
`K` a field, every germ is the germ of a constant. A local homomorphism from a stalk of `X` to a
stalk of `Spec K` which preserves constants therefore sends a germ `t` to the unique constant `c`
for which `t - c` is not a unit. So a morphism `Spec K ⟶ X` over `Spec K` is determined by its image
in `X`. No finiteness of `X` is needed, and the residue fields of `X` may be larger than `K`.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.Hom.constantGerm`: the germs of constants, as a ring
  homomorphism from `K` to the stalk.

## Main results

* `AlgebraicGeometry.Scheme.Hom.constantGerm_toLRSHom`: on a scheme, the germ of a constant is the
  germ of its pullback to a global section.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.stalkMap_constantGerm`: morphisms over `Spec K` preserve
  the germs of constants.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.eq_of_not_isUnit_sub_constantGerm`: at most one constant
  differs from a given germ by a non-unit.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.constantGerm_id_bijective`: on `Spec K`, every germ is
  the germ of a unique constant.
* `AlgebraicGeometry.LocallyRingedSpace.over_hom_ext_of_base_eq`: morphisms from `Spec K` over
  `Spec K` are determined by their images.
-/

public noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

namespace LocallyRingedSpace.Hom

variable {K : Type u}

section CommRing

variable [CommRing K] {X Y : LocallyRingedSpace.{u}}

/-- **The germs of constants.** For a morphism `f : X ⟶ Spec K` from a locally ringed space and a
point `x` of `X`, the ring homomorphism from `K` to the stalk at `x` given by `f`. -/
def constantGerm (f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X) :
    K →+* X.presheaf.stalk x :=
  (StructureSheaf.toStalk K (f.base x) ≫ f.stalkMap x).hom

/-- The germ of a constant is its image under the stalk map of the structure morphism. -/
theorem constantGerm_apply (f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X)
    (c : K) : constantGerm f x c = f.stalkMap x (StructureSheaf.toStalk K (f.base x) c) :=
  (rfl)

/-- As a function, `constantGerm f x` is the composite of the map from `K` to a stalk of `Spec K`
with the stalk map of `f`. -/
theorem coe_constantGerm (f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X) :
    ⇑(constantGerm f x) = f.stalkMap x ∘ StructureSheaf.toStalk K (f.base x) :=
  funext (constantGerm_apply f x)

/-- Morphisms over `Spec K` pull germs of constants back to germs of constants. -/
@[simp]
theorem stalkMap_constantGerm (g : X ⟶ Y)
    (f : Y ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X) (c : K) :
    g.stalkMap x (constantGerm f (g.base x) c) = constantGerm (g ≫ f) x c := by
  rw [constantGerm_apply, constantGerm_apply]
  exact (ConcreteCategory.congr_hom (LocallyRingedSpace.stalkMap_comp g f x)
    (StructureSheaf.toStalk K (f.base (g.base x)) c)).symm

/-- The identification of the stalks at equal points preserves the germs of constants. -/
@[simp]
theorem stalkSpecializes_constantGerm (f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace)
    {x y : X} (h : x = y) (c : K) :
    X.presheaf.stalkSpecializes (specializes_of_eq h) (constantGerm f y c) =
      constantGerm f x c := by
  subst h
  simp

end CommRing

section Field

variable [Field K] {X : LocallyRingedSpace.{u}}

/-- At most one constant differs from a given germ by a non-unit. -/
theorem eq_of_not_isUnit_sub_constantGerm
    (f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X)
    {t : X.presheaf.stalk x} {c d : K} (hc : ¬ IsUnit (t - constantGerm f x c))
    (hd : ¬ IsUnit (t - constantGerm f x d)) : c = d := by
  by_contra hcd
  have h : constantGerm f x (d - c) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    have := sub_mem ((IsLocalRing.mem_maximalIdeal _).mpr hc)
      ((IsLocalRing.mem_maximalIdeal _).mpr hd)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp h ((sub_ne_zero.mpr (Ne.symm hcd)).isUnit.map _)

/-- On the spectrum of a field `K`, every germ is constant. -/
theorem constantGerm_id_bijective (x : (Spec (CommRingCat.of K)).toLocallyRingedSpace) :
    Function.Bijective (constantGerm (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace) x) := by
  have h : constantGerm (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace) x =
      (StructureSheaf.toStalk K x).hom :=
    RingHom.ext fun c ↦ (constantGerm_apply _ _ _).trans
      (ConcreteCategory.congr_hom (LocallyRingedSpace.stalkMap_id _ x)
        (StructureSheaf.toStalk K x c))
  rw [h]
  exact TauCeti.AlgebraicGeometry.StructureSheaf.toStalk_bijective x

/-- A section `p : Spec K ⟶ X` of `f : X ⟶ Spec K` pulls a germ `t` back to a constant `c`, and
`t - c` is not a unit. -/
theorem exists_stalkMap_eq_constantGerm
    {f : X ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace}
    {p : (Spec (CommRingCat.of K)).toLocallyRingedSpace ⟶ X} (hp : p ≫ f = 𝟙 _)
    (x : (Spec (CommRingCat.of K)).toLocallyRingedSpace) (t : X.presheaf.stalk (p.base x)) :
    ∃ c, p.stalkMap x t = constantGerm (𝟙 _) x c ∧ ¬ IsUnit (t - constantGerm f (p.base x) c) := by
  obtain ⟨c, hc⟩ := (constantGerm_id_bijective x).surjective (p.stalkMap x t)
  refine ⟨c, hc.symm, fun h ↦ ?_⟩
  have h0 := h.map (p.stalkMap x).hom
  rw [map_sub, stalkMap_constantGerm, hp, hc, sub_self] at h0
  exact not_isUnit_zero h0

end Field

end LocallyRingedSpace.Hom

/-- On a scheme `X` over `Spec K`, the germ of a constant `c` is the germ of the global section of
`X` obtained by pulling `c` back. -/
theorem Scheme.Hom.constantGerm_toLRSHom [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (x : X) (c : K) :
    f.toLRSHom.constantGerm x c =
      X.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial
        (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) :=
  -- The germ on the right is by definition that of a global section of the locally ringed space
  -- underlying `X`.
  (LocallyRingedSpace.Hom.constantGerm_apply _ _ _).trans
    (LocallyRingedSpace.stalkMap_toStalk_apply f.toLRSHom x c)

namespace LocallyRingedSpace

open Hom

/-- **Morphisms from `Spec K` over `Spec K` are determined by their image.** -/
theorem over_hom_ext_of_base_eq [Field K] {X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace}
    {p q : Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace) ⟶ X}
    (h : p.left.base = q.left.base) : p = q := by
  have hb (x) : p.left.base x = q.left.base x := congrArg (fun k ↦ k x) h
  -- Both morphisms send a germ `t` to the constant from which `t` differs by a non-unit.
  have key (x) (t : X.left.presheaf.stalk (p.left.base x)) : p.left.stalkMap x t =
      q.left.stalkMap x (X.left.presheaf.stalkSpecializes (specializes_of_eq (hb x).symm) t) := by
    obtain ⟨c, hc, hc'⟩ := exists_stalkMap_eq_constantGerm (Over.w p) x t
    obtain ⟨d, hd, hd'⟩ := exists_stalkMap_eq_constantGerm (Over.w q) x
      (X.left.presheaf.stalkSpecializes (specializes_of_eq (hb x).symm) t)
    have hcd : c = d := by
      refine eq_of_not_isUnit_sub_constantGerm X.hom (p.left.base x) hc' fun hu ↦ hd' ?_
      have h0 := hu.map (X.left.presheaf.stalkSpecializes (specializes_of_eq (hb x).symm)).hom
      rwa [map_sub, stalkSpecializes_constantGerm X.hom (hb x).symm] at h0
    rw [hc, hd, hcd]
  exact Over.OverMorphism.ext (LocallyRingedSpace.Hom.ext' (congrArg InducedCategory.Hom.hom
    (SheafedSpace.hom_stalk_ext p.left.toShHom q.left.toShHom h fun x ↦
      CommRingCat.hom_ext (RingHom.ext (key x)))))

end LocallyRingedSpace

end AlgebraicGeometry
