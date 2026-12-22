/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Ray classes of integral ideles

The inverse ray class of an integral unit idele is the class of its finite reduction
with trivial signs. A totally positive lift gives the required principal ideal
even when the modulus contains real places.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

private theorem inv_integralUnitIdele_mul_unitEmbedding_mem_ideleCongrOneSubgroup
    (x : (integralAdeles (𝓞 K) K)ˣ) (a : 𝓞 K)
    (ha : Ideal.Quotient.mk 𝔪.finitePart a =
      integralAdelesToQuotient K 𝔪.finitePart_ne_bot x.val)
    (b : Kˣ) (hb : b.val = a) (hs : modulusSignHom 𝔪 b = 1) :
    (integralUnitIdele (𝓞 K) K x)⁻¹ * IdeleGroup.unitEmbedding (𝓞 K) K b ∈
      ideleCongrOneSubgroup 𝔪 := by
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun w hw ↦ ?positive⟩
  case positive =>
    simpa [InfinitePlace.ideleInfiniteCoord_unitEmbedding,
      InfinitePlace.Completion.algebraMap_apply_eq_coe] using
      (modulusSignHom_eq_one_iff b).mp hs w hw
  have hx := (toFractionalIdeal_toFiniteIdele_eq_one_iff
    (x := integralUnitIdele (𝓞 K) K x)).mp (by
      rw [toFiniteIdele_integralUnitIdele, toFractionalIdeal_unitsMap_val]) v
  rw [coe_ideleFiniteCoord_integralUnitIdele] at hx
  have hd : algebraMap (𝓞 K) (integralAdeles (𝓞 K) K) a - x.val ∈
      completedIdeal K 𝔪.finitePart := by
    rw [← integralAdelesToQuotient_eq_iff 𝔪.finitePart_ne_bot,
      integralAdelesToQuotient_algebraMap, ha]
  have hv := valued_le_of_mem_completedIdeal
    (Ideal.le_of_dvd (𝔪.pow_exponent_dvd_finitePart v)) hd
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [inv_mul_eq_div, div_sub_one (v.ideleFiniteCoord (integralUnitIdele (𝓞 K) K x)).ne_zero,
    Valuation.map_div]
  simpa only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, coe_algebraMap_integralAdeles,
    algebraMap_apply_eq_algebraMap, coe_ideleFiniteCoord_integralUnitIdele, hx, div_one,
    HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hb] using hv

/-- The inverse ray class of an integral unit idele is its residue class with trivial signs. -/
theorem inv_rayClassQuotient_integralUnitIdele (𝔪 : Modulus K)
    (x : (integralAdeles (𝓞 K) K)ˣ) :
    (rayClassQuotient 𝔪 (integralUnitIdele (𝓞 K) K x))⁻¹ =
      residueRayClass 𝔪 (Units.map
        (integralAdelesToQuotient K 𝔪.finitePart_ne_bot).toMonoidHom x) := by
  let u := Units.map (integralAdelesToQuotient K 𝔪.finitePart_ne_bot).toMonoidHom x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective u.val
  obtain ⟨a, ha, haz, hpos⟩ := exists_isTotallyPositive_sub_mem 𝔪.finitePart_ne_bot z
  have hu := (Ideal.Quotient.eq.mpr haz).trans hz
  have hJ : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪 :=
    (span_singleton_mem_integralIdealsPrimeTo_iff ha).mpr (hu.symm ▸ u.isUnit)
  obtain ⟨b, hb, hJb⟩ := exists_idealClass_eq_principalRayClass (J := ⟨_, hJ⟩) (β := a) rfl
  have hp (w) (_ : w ∈ 𝔪.infinitePart) := isTotallyPositive_iff.mp hpos w.val w.property
  have hm := inv_integralUnitIdele_mul_unitEmbedding_mem_ideleCongrOneSubgroup (𝔪 := 𝔪) x a (by
    simpa only [u, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hu)
    b hb (by rwa [modulusSignHom_eq_one_iff, hb])
  have hclass := rayClassQuotient_mk_of_mem hm
  rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.mpr ⟨b.val, rfl⟩),
    QuotientGroup.mk_inv, map_inv] at hclass
  refine hclass.trans ?_
  rw [← idealClass_eq_residueRayClass_of_pos (J := ⟨_, hJ⟩) rfl hu hp, hJb, principalRayClass_apply]
  refine congrArg (rayClassMk 𝔪) (Subtype.ext ?_)
  simp only [map_mul, map_inv, toFiniteIdele_integralUnitIdele, toFractionalIdeal_unitsMap_val,
    inv_one, one_mul, IdeleGroup.toFiniteIdele_unitEmbedding, toFractionalIdeal_unitEmbedding,
    NumberFieldArithmetic.coe_principalIdealAway]

end TauCeti.GlobalNumberFields
