/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Frobenius action on radicals

The arithmetic Frobenius at a prime away from `n a` acts on an integral `n`-th root of `a`
by multiplication by the power residue symbol `(a / P)_n`. This is the prime-level
interpretation of the power residue symbol through Artin reciprocity.

## References

* J. S. Milne, *Class Field Theory*, Chapter VIII, §§5.3 and 5.5.
* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*, Lemma 4.1.
-/

public section

noncomputable section

open NumberField Ideal

namespace IsArithFrobAt

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity (𝓞 K) n]

/-- An arithmetic Frobenius acts on an integral radical by the power residue symbol at the
underlying prime, provided the prime is away from the exponent and radicand. -/
theorem apply_eq_powerResidueSymbol_mul {P : Ideal (𝓞 K)} [P.IsMaximal]
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver P] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (hP : (absNorm P).Coprime n)
    {a : 𝓞 K} (ha : a ∉ P) {β : 𝓞 L}
    (hβ : β ^ n = algebraMap (𝓞 K) (𝓞 L) a) :
    σ (β : L) =
      algebraMap (𝓞 K) L (powerResidueSymbol P n (Ideal.Quotient.mk P a)) * (β : L) := by
  have hβL : (β : L) ^ n = algebraMap (𝓞 K) L a := by
    simpa [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (𝓞 L) L) hβ
  have hβ0 : (β : L) ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n), eq_comm,
      FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) L] at hβL
    exact ha (hβL ▸ P.zero_mem)
  -- The radical moves by a root of unity from the base field.
  obtain ⟨u, hu⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := 𝓞 K)
    (x := σ (β : L)) (y := (β : L)) (by rw [← map_pow, hβL,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, σ.commutes])
  have huPow : (u : 𝓞 K) ^ n = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) L
    rw [map_pow, map_one]
    apply mul_right_cancel₀ (pow_ne_zero n hβ0)
    rw [one_mul, ← mul_pow, ← hu, ← map_pow, hβL,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, σ.commutes]
  have huInt : σ • β = algebraMap (𝓞 K) (𝓞 L) (u : 𝓞 K) * β := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_smul', AlgEquiv.smul_def, ← RingOfIntegers.coe_eq_algebraMap]
    exact hu
  have hβQ : Ideal.Quotient.mk Q β ≠ 0 := by
    intro h
    have h' := congrArg (Ideal.Quotient.mk Q) hβ
    rw [map_pow, h, zero_pow (NeZero.ne n), eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h'
    exact ha ((Ideal.mem_of_liesOver Q P _).mpr h')
  -- Reduce the Frobenius action modulo Q and cancel the nonzero reduction of β.
  have hfrob := hσ.mk_apply β
  rw [MulSemiringAction.toAlgHom_apply, huInt, map_mul,
    ← (Ideal.LiesOver.over (P := Q) (p := P)), ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at hfrob
  have hqpos : 0 < absNorm P :=
    pos_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
  have hpow : n * ((absNorm P - 1) / n) + 1 = absNorm P := by
    rw [Nat.mul_div_cancel' (NumberField.dvd_absNorm_sub_one hP)]
    omega
  rw [← hpow, pow_add, pow_mul, ← map_pow, hβ, pow_one] at hfrob
  have hquot := mul_right_cancel₀ hβQ hfrob
  have heq : powerResidueSymbol P n (Ideal.Quotient.mk P a) = (u : 𝓞 K) := by
    apply (powerResidueSymbol_eq_iff hP huPow).2
    apply Ideal.quotientMap_injective' (I := Q) (f := algebraMap (𝓞 K) (𝓞 L))
      (H := (Ideal.LiesOver.over (P := Q) (p := P)).le)
      (Ideal.LiesOver.over (P := Q) (p := P)).ge
    simpa only [map_pow, Ideal.quotientMap_mk] using hquot
  rw [heq, hu]

end IsArithFrobAt
