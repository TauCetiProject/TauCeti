/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield.Basic

/-!
# The finite conductor of a real dyadic cyclotomic field

The maximal real subfield at dyadic level `2 ^ (n + 3)` has that same finite conductor.
An embedding at a smaller dyadic level would land in the maximal real subfield there, whose
degree is too small. This uses the least-level characterization of the conductor from
`nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd` and the real degree formula
`IsCyclotomicExtension.Rat.finrank_rat_maximalRealSubfield_two_pow`.
-/

public section

open IntermediateField NumberField

namespace TauCeti.ClassFieldTheory

open TauCeti.IsCyclotomicExtension.Rat

/-- The real cyclotomic subfield at level `2 ^ (n + 3)`, in any ambient rational cyclotomic
field of divisible level, has finite conductor `2 ^ (n + 3)`. -/
theorem absNorm_abelianConductor_finitePart_realCyclotomicSubfield_two_pow
    {N n : ℕ} [NeZero N] {L : Type} [Field L] [NumberField L]
    [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L] (h : 2 ^ (n + 3) ∣ N) :
    Ideal.absNorm (abelianConductor ℚ (realCyclotomicSubfield (L := L) h)).finitePart =
      2 ^ (n + 3) := by
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ L).pow (NeZero.pos N)
    (Nat.div_mul_cancel h).symm
  let K := ℚ⟮IsCyclotomicExtension.zeta N ℚ L ^ (N / 2 ^ (n + 3))⟯
  have : IsCyclotomicExtension {2 ^ (n + 3)} ℚ K :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  -- `Subfield.toIntermediateField` keeps the carrier and the field operations, so the type of `R`
  -- is definitionally that of `maximalRealSubfield K`; this transfers total reality to `R`, and
  -- below compares degrees of `R` and `S` with those of the maximal real subfields.
  let R := (maximalRealSubfield K).toIntermediateField (K := ℚ)
    fun x ↦ SubfieldClass.ratCast_mem _ x
  have : IsTotallyReal R := inferInstanceAs (IsTotallyReal (maximalRealSubfield K))
  rw [realCyclotomicSubfield_eq_map_maximalRealSubfield h K,
    ← abelianConductor_eq_of_algEquiv (R.equivMap (IsScalarTower.toAlgHom ℚ K L))]
  let f := Ideal.absNorm (abelianConductor ℚ R).finitePart
  have hf : f ∣ 2 ^ (n + 3) :=
    (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd R _ K).mp ⟨R.val⟩
  by_contra hne
  have hhalf : f ∣ 2 ^ (n + 2) := by
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hf
    exact he ▸ pow_dvd_pow _ (by
      have hkn : k ≠ n + 3 := fun e ↦ hne (he.trans (congrArg (2 ^ ·) e))
      omega)
  let K' := CyclotomicField (2 ^ (n + 2)) ℚ
  have : IsCyclotomicExtension {2 ^ (n + 2)} ℚ K' :=
    CyclotomicField.isCyclotomicExtension _ ℚ
  obtain ⟨g⟩ := (nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd R _ K').mpr hhalf
  let S := (maximalRealSubfield K').toIntermediateField (K := ℚ)
    fun x ↦ SubfieldClass.ratCast_mem _ x
  have hreal : g.fieldRange.toSubfield ≤ maximalRealSubfield K' := by
    have : IsTotallyReal g.fieldRange.toSubfield :=
      IsTotallyReal.ofRingEquiv g.equivFieldRange.toRingEquiv
    exact IsTotallyReal.le_maximalRealSubfield _
  let r := g.codRestrict S.toSubalgebra fun x ↦ hreal (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  -- The degrees of `R` and `S` are those of the maximal real subfields, as noted above.
  have hdim : Module.finrank ℚ (maximalRealSubfield K) ≤
      Module.finrank ℚ (maximalRealSubfield K') :=
    r.toLinearMap.finrank_le_finrank_of_injective r.injective
  rw [finrank_rat_maximalRealSubfield_two_pow (n + 1) K,
    finrank_rat_maximalRealSubfield_two_pow n K'] at hdim
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)).not_ge hdim

end TauCeti.ClassFieldTheory
