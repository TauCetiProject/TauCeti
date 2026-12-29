/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Siegel.Points
public import TauCeti.Geometry.Shimura.ShimuraData.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points

/-!
# The weight of the Siegel datum

The weight of the datum `gl2` of the modular curves is the cocharacter `t ↦ t⁻¹ • 1` of `GL₂`, which
is defined over `ℚ`. So the weight of the Siegel datum, its image under the block-scalar
homomorphism `GL₂ → GSp₂ₘ`, is defined over `ℚ` too. It is not trivial, because the multiplier
takes the value `t⁻²` on it.

## Main results

* `TauCeti.Shimura.PureDatum.gl2.hasRationalWeight`: the datum of the modular curves has rational
  weight.
* `TauCeti.Shimura.PureDatum.siegel.hasRationalWeight`: the Siegel datum has rational weight.
* `TauCeti.Shimura.PureDatum.siegel.weightCocharacter_ne_trivialCocharacter`: the weight of the
  Siegel datum is not trivial.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§5–6.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus

namespace TauCeti.Shimura.PureDatum

/-- The real number `2` is a unit of infinite order, so it separates cocharacters. -/
private theorem not_isOfFinOrder_two : ¬IsOfFinOrder (Units.mk0 (2 : ℝ) two_ne_zero) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hn.ne').ne' (by simpa using congrArg Units.val h)

/-- **The datum of the modular curves has rational weight**: its weight is `t ↦ t⁻¹ • 1`. -/
@[simp]
theorem gl2.hasRationalWeight : gl2.HasRationalWeight := by
  let w := GeneralLinear.weightCocharacter (R := ℚ) (N := 2) fun _ ↦ -1
  let e := (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm
  refine (hasRationalWeight_iff gl2.point).2 ⟨w, ?_⟩
  -- Both sides are `t⁻¹ • 1` at the real point `t = 2`.
  let u : ℝˣ := Units.mk0 2 two_ne_zero
  refine BialgHom.eq_of_pointsHom_eq (u := u) (algebraMap ℝ ℝ).injective not_isOfFinOrder_two <|
    e.injective <| (GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) 2).injective ?_
  have hw : e (Cocharacter.pointsHom ℝ (w.baseChangeCocharacter ℝ) u) =
      Cocharacter.pointsHom ℝ w u := by
    rw [← Cocharacter.baseChangePointsMulEquiv_pointsHom, MulEquiv.symm_apply_apply]
  have hh : Cocharacter.pointsHom ℝ (DeligneTorus.weightCocharacter.comp gl2.point.val.hom) u =
      BialgHom.mapDomain standardHomRat.hom (weight ℝ u) := by
    rw [gl2.coe_point, Cocharacter.pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      ← Cocharacter.pointsHom_apply, pointsHom_weightCocharacter]
    -- The group of `gl2` is `GL₂` only by definition (`gl2_G`).
    rfl
  refine (congrArg _ hw).trans
    (Eq.trans ?_ (congrArg (fun p ↦ GeneralLinear.pointsMulEquiv (R := ℚ) 2 (e p)) hh).symm)
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat]
  ext i j
  rw [GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter_const, coe_standardMatrix_real,
    coe_realPointsMulEquiv_weight]
  fin_cases i <;> fin_cases j <;> simp [← Complex.ofReal_inv]

namespace siegel

variable (m : ℕ)

/-- **The Siegel datum has rational weight.** -/
@[simp]
theorem hasRationalWeight : (siegel m).HasRationalWeight :=
  gl2.hasRationalWeight.map (ofGL2 m)

/-- **The weight of the Siegel datum is not trivial**: the multiplier of its value at `t` is
`t⁻²`. -/
theorem weightCocharacter_ne_trivialCocharacter :
    (siegel m).weightCocharacter ≠ CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)) := by
  intro h
  let u : ℝˣ := Units.mk0 2 two_ne_zero
  have hu : BialgHom.mapDomain (point m).val.hom (weight ℝ u) = 1 := by
    have h' := congrArg (fun l ↦ Cocharacter.pointsHom ℝ l.hom u)
      ((comp_weightCocharacter (point m)).trans h)
    rwa [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom,
      Cocharacter.pointsHom_trivialCocharacter, Cocharacter.pointsHom_apply,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← Cocharacter.pointsHom_apply,
      pointsHom_weightCocharacter] at h'
  have h2 := coe_similitude_snd (point m) (weight ℝ u)
  rw [similitude_apply, hu, map_one, coe_realPointsMulEquiv_weight] at h2
  norm_num [u] at h2

end siegel

end TauCeti.Shimura.PureDatum
