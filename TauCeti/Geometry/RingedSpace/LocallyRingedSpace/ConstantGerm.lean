/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Germs of constants on locally ringed spaces over a field

A locally ringed space `X` over `Spec K` has, at every point `x`, a ring homomorphism from `K` to
the stalk at `x`: the germs at `x` of the constants. For `X = Spec K` with `K` a field, every germ
is the germ of a constant. A local homomorphism from a stalk of `X` to a stalk of `Spec K` which
preserves constants therefore sends a germ `t` to the unique constant `c` for which `t - c` is not
a unit. So a morphism `Spec K ⟶ X` over `Spec K` is determined by its image in `X`. No finiteness
of `X` is needed, and the residue fields of `X` may be larger than `K`.

## Main definitions

* `AlgebraicGeometry.LocallyRingedSpace.constantGerm`: the germs of constants, as a ring
  homomorphism from `K` to the stalk.

## Main results

* `AlgebraicGeometry.LocallyRingedSpace.stalkMap_constantGerm`: morphisms over `Spec K` preserve
  the germs of constants.
* `AlgebraicGeometry.LocallyRingedSpace.eq_of_not_isUnit_sub_constantGerm`: at most one constant
  differs from a given germ by a non-unit.
* `AlgebraicGeometry.LocallyRingedSpace.constantGerm_id_bijective`: on `Spec K`, every germ is the
  germ of a unique constant.
* `AlgebraicGeometry.LocallyRingedSpace.over_hom_ext_of_base_eq`: morphisms from `Spec K` over
  `Spec K` are determined by their images.
-/

public noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace

variable {K : Type u}

section CommRing

variable [CommRing K]

/-- **The germs of constants.** For a locally ringed space `X` over `Spec K` and a point `x`, the
ring homomorphism from `K` to the stalk at `x` given by the structure morphism. -/
def constantGerm (X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X.left) :
    K →+* X.left.presheaf.stalk x :=
  (StructureSheaf.toStalk K (X.hom.base x) ≫ X.hom.stalkMap x).hom

/-- The germ of a constant is its image under the stalk map of the structure morphism. -/
theorem constantGerm_apply (X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X.left)
    (c : K) :
    constantGerm X x c =
      X.hom.stalkMap x (StructureSheaf.toStalk K (X.hom.base x) c) :=
  (rfl)

/-- Morphisms over `Spec K` pull germs of constants back to germs of constants. -/
@[simp]
theorem stalkMap_constantGerm {X Y : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace}
    (f : X ⟶ Y) (x : X.left) (c : K) :
    f.left.stalkMap x (constantGerm Y (f.left.base x) c) = constantGerm X x c := by
  have h := LocallyRingedSpace.stalkMap_congr_hom _ _ (Over.w f).symm x
  rw [LocallyRingedSpace.stalkMap_comp] at h
  rw [constantGerm_apply, constantGerm_apply, h]
  exact congrArg (fun t ↦ f.left.stalkMap x (Y.hom.stalkMap (f.left.base x) t))
    (StructureSheaf.toStalk_stalkSpecializes_apply (R := K)
      (specializes_of_eq (by rw [← Over.w f]; rfl)) c).symm

/-- The identification of the stalks at equal points preserves the germs of constants. -/
@[simp]
theorem stalkSpecializes_constantGerm (X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace)
    {x y : X.left} (h : x = y) (c : K) :
    X.left.presheaf.stalkSpecializes (specializes_of_eq h) (constantGerm X y c) =
      constantGerm X x c := by
  subst h
  simp

end CommRing

variable [Field K]

/-- At most one constant differs from a given germ by a non-unit. -/
theorem eq_of_not_isUnit_sub_constantGerm
    (X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace) (x : X.left)
    {t : X.left.presheaf.stalk x} {c d : K} (hc : ¬ IsUnit (t - constantGerm X x c))
    (hd : ¬ IsUnit (t - constantGerm X x d)) : c = d := by
  by_contra hcd
  have h : constantGerm X x (d - c) ∈ IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := by
    have := sub_mem ((IsLocalRing.mem_maximalIdeal _).mpr hc)
      ((IsLocalRing.mem_maximalIdeal _).mpr hd)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  exact (IsLocalRing.mem_maximalIdeal _).mp h ((sub_ne_zero.mpr (Ne.symm hcd)).isUnit.map _)

/-- The stalks of the structure sheaf of the spectrum of a field `K` are `K`. -/
theorem toStalk_bijective_of_field (y : PrimeSpectrum K) :
    Function.Bijective (StructureSheaf.toStalk K y).hom := by
  exact IsField.localization_map_bijective (M := y.asIdeal.primeCompl)
    (Rₘ := (Spec.structureSheaf K).presheaf.stalk y) (fun h ↦ h y.asIdeal.zero_mem)
    (Field.toIsField K)

/-- On the spectrum of a field `K`, every germ is constant. -/
theorem constantGerm_id_bijective
    (x : (Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace)).left) :
    Function.Bijective
      (constantGerm (Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace)) x) := by
  have h : constantGerm (Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace)) x =
      (StructureSheaf.toStalk K x).hom :=
    RingHom.ext fun c ↦ congrArg (fun k ↦ k.hom (StructureSheaf.toStalk K x c))
      (LocallyRingedSpace.stalkMap_id _ x)
  exact h ▸ toStalk_bijective_of_field x

/-- A morphism from `Spec K` over `Spec K` pulls a germ `t` back to a constant `c`, and `t - c` is
not a unit. -/
theorem exists_stalkMap_eq_constantGerm {X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace}
    (p : Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace) ⟶ X)
    (x : (Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace)).left)
    (t : X.left.presheaf.stalk (p.left.base x)) :
    ∃ c, p.left.stalkMap x t =
        constantGerm (Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace)) x c ∧
      ¬ IsUnit (t - constantGerm X (p.left.base x) c) := by
  obtain ⟨c, hc⟩ := (constantGerm_id_bijective x).surjective (p.left.stalkMap x t)
  refine ⟨c, hc.symm, fun h ↦ ?_⟩
  have h0 := h.map (p.left.stalkMap x).hom
  rw [map_sub, stalkMap_constantGerm, hc, sub_self] at h0
  exact not_isUnit_zero h0

/-- **Morphisms from `Spec K` over `Spec K` are determined by their image.** -/
theorem over_hom_ext_of_base_eq {X : Over (Spec (CommRingCat.of K)).toLocallyRingedSpace}
    {p q : Over.mk (𝟙 (Spec (CommRingCat.of K)).toLocallyRingedSpace) ⟶ X}
    (h : p.left.base = q.left.base) : p = q := by
  refine Over.OverMorphism.ext (LocallyRingedSpace.Hom.ext' (congrArg InducedCategory.Hom.hom
    (SheafedSpace.hom_stalk_ext p.left.toShHom q.left.toShHom h fun x ↦ ?_)))
  refine CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
  have hx : p.left.base x = q.left.base x := congrArg (fun k ↦ k x) h
  let t' := X.left.presheaf.stalkSpecializes (specializes_of_eq hx.symm) t
  obtain ⟨c, hc, hc'⟩ := exists_stalkMap_eq_constantGerm p x t
  obtain ⟨d, hd, hd'⟩ := exists_stalkMap_eq_constantGerm q x t'
  have hcd : c = d := by
    refine eq_of_not_isUnit_sub_constantGerm X _ hc' fun hu ↦ hd' ?_
    have h0 := hu.map (X.left.presheaf.stalkSpecializes (specializes_of_eq hx.symm)).hom
    have h1 := map_sub (X.left.presheaf.stalkSpecializes (specializes_of_eq hx.symm)).hom t
      (constantGerm X (p.left.base x) d)
    exact (h1.trans (congrArg (t' - ·) (stalkSpecializes_constantGerm X hx.symm d))) ▸ h0
  exact (hc.trans (congrArg _ hcd)).trans hd.symm

end AlgebraicGeometry.LocallyRingedSpace
