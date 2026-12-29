/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Siegel.Points
public import TauCeti.Geometry.Shimura.ShimuraData.Weight
import TauCeti.Geometry.Shimura.ShimuraData.GL2.Weight

/-!
# The weight of the Siegel datum

The weight of the datum `gl2` of the modular curves is defined over `ℚ`
(`TauCeti.Shimura.PureDatum.gl2.hasRationalWeight`). So the weight of the Siegel datum, its image
under the block-scalar homomorphism `GL₂ → GSp₂ₘ`, is defined over `ℚ` too. It is not trivial,
because the multiplier takes the value `t⁻²` on it. Hence the weight of every datum with a morphism
to a Siegel datum is not trivial.

## Main results

* `TauCeti.Shimura.PureDatum.siegel.hasRationalWeight`: the Siegel datum has rational weight.
* `TauCeti.Shimura.PureDatum.siegel.weightCocharacter_ne_trivialCocharacter`: the weight of the
  Siegel datum is not trivial.
* `TauCeti.Shimura.PureDatum.siegel.weightCocharacter_ne_trivialCocharacter_of_hom`: neither is the
  weight of a datum with a morphism to a Siegel datum.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§5–6.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus

namespace TauCeti.Shimura.PureDatum.siegel

variable (m : ℕ)

/-- **The Siegel datum has rational weight.** -/
@[simp]
theorem hasRationalWeight : (siegel m).HasRationalWeight :=
  gl2.hasRationalWeight.map (ofGL2 m)

/-- **The weight of the Siegel datum is not trivial.** -/
theorem weightCocharacter_ne_trivialCocharacter :
    (siegel m).weightCocharacter ≠ CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)) := by
  intro h
  -- The multiplier of the value of the weight at `t = 2` is `t⁻²`, which is not `1`.
  let u : ℝˣ := Units.mk0 2 two_ne_zero
  have hu : BialgHom.mapDomain (point m).val.hom (weight ℝ u) = 1 := by
    have h' := congrArg (fun l ↦ Cocharacter.pointsHom ℝ l.hom u)
      ((comp_weightCocharacter (point m)).trans h)
    rwa [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom,
      pointsHom_weightCocharacter_comp, Cocharacter.pointsHom_trivialCocharacter, one_apply] at h'
  have h2 := coe_similitude_snd (point m) (weight ℝ u)
  rw [similitude_apply, hu, map_one, coe_realPointsMulEquiv_weight] at h2
  norm_num [u] at h2

variable {m} {D : PureDatum}

/-- **The weight of a datum with a morphism to a Siegel datum is not trivial.** -/
theorem weightCocharacter_ne_trivialCocharacter_of_hom (f : D ⟶ siegel m) :
    D.weightCocharacter ≠ CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj)) := by
  intro h
  refine weightCocharacter_ne_trivialCocharacter m ?_
  rw [← f.map_weightCocharacter, h]
  apply CommHopfAlgCat.hom_ext
  ext x
  simp

/-- The center of the group of a datum with a morphism to a Siegel datum is not trivial. -/
theorem centerDefiningIdeal_ne_augmentation_of_hom (f : D ⟶ siegel m) :
    CommHopfAlgCat.centerDefiningIdeal D.G.obj.obj ≠ HopfIdeal.augmentation ℚ D.G.obj.obj :=
  fun h ↦ weightCocharacter_ne_trivialCocharacter_of_hom f
    (D.weightCocharacter_eq_trivialCocharacter h)

end TauCeti.Shimura.PureDatum.siegel
