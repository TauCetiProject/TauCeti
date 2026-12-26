/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence.IntegralUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Product

/-!
# Ray classes of integral adelic units

The residue of an integral adelic unit, with trivial signs, gives the inverse ray class
of its extension by one at infinity.

## References

* J. S. Milne, *Class Field Theory*, V, Theorem 1.7, p. 150.
-/

public section

open IsDedekindDomain FiniteAdeleRing NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] (𝔪 : Modulus K)

/-- The principal ray class of the reduction of an integral adelic unit is the inverse
of the class of its extension by one at the infinite places. -/
theorem residueRayClass_unitsMap_integralAdelesToQuotient (u : (integralAdeles (𝓞 K) K)ˣ) :
    residueRayClass 𝔪 (Units.map (integralAdelesToQuotient K 𝔪.finitePart_ne_bot).toMonoidHom u) =
      (rayClassQuotient 𝔪 (integralUnitIdele (𝓞 K) K u))⁻¹ := by
  let r := Units.map (integralAdelesToQuotient K 𝔪.finitePart_ne_bot).toMonoidHom u
  -- Lift the residue with trivial signs, taking the second modulus to be trivial.
  have hlift :=
    IsCoprime.exists_coe_eq_span_singleton_and_isTotallyPositive_and_sub_one_mem_and_mk_eq
      (𝔮 := 𝔪) (𝔣 := Modulus.one K) (by simp [Ideal.isCoprime_iff_sup_eq]) r
  rw [Modulus.mul_one] at hlift
  obtain ⟨J, a, hJa, hpos, -, har⟩ := hlift
  obtain ⟨x, hx, hJ⟩ := exists_idealClass_eq_principalRayClass hJa
  have hpos' (w) (_ : w ∈ 𝔪.infinitePart) := isTotallyPositive_iff.mp hpos w.val w.property
  rw [idealClass_eq_residueRayClass hJa hpos' har] at hJ
  -- Dividing x by the unit idele gives a representative congruent to one.
  have hz := unitEmbedding_div_integralUnitIdele_mem_ideleCongrOneSubgroup 𝔪 hx
    (u := u) (har.trans (by simp [r])) hpos'
  have hx₁ : (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 K) K x) :
      IdeleClassGroup (𝓞 K) K) = 1 :=
    IdeleClassGroup.mk_principal ((IdeleGroup.unitEmbedding (𝓞 K) K).rangeRestrict (x : Kˣ))
  have hquot := rayClassQuotient_mk_of_mem hz
  simp only [QuotientGroup.mk_div, hx₁, one_div, map_inv] at hquot
  rw [hJ, principalRayClass_apply, hquot]
  exact congrArg _ (Subtype.ext (by simp [NumberFieldArithmetic.coe_principalIdealAway,
    toFiniteIdele_integralUnitIdele, toFractionalIdeal_unitsMap_val]))

end TauCeti.GlobalNumberFields
