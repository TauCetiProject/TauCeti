/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.RingTheory.DedekindDomain.Ideal.RootsOfUnity
import TauCeti.RingTheory.Frobenius.PowerResidue
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RootsOfUnity.Basic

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
  {n : ℕ} [HasEnoughRootsOfUnity (𝓞 K) n]

/-- An arithmetic Frobenius acts on an integral radical by the power residue symbol at the
underlying prime, provided the prime is away from the exponent and radicand. -/
theorem apply_eq_powerResidueSymbol_mul {P : Ideal (𝓞 K)} [P.IsMaximal]
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver P] {σ : Gal(L/K)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (hP : (absNorm P).Coprime n)
    {a : 𝓞 K} (ha : a ∉ P) {β : 𝓞 L}
    (hβ : β ^ n = algebraMap (𝓞 K) (𝓞 L) a) :
    σ (β : L) =
      algebraMap (𝓞 K) L (powerResidueSymbol P n (Ideal.Quotient.mk P a)) * (β : L) := by
  have : NeZero n := ⟨ne_zero_of_coprime_absNorm IsPrime.ne_top' hP⟩
  have hβK : (β : L) ^ n = algebraMap K L (a : K) := by
    simpa [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (𝓞 L) L) hβ
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ P.zero_mem)
  have hβ0 := TauCeti.ne_zero_of_pow_eq_algebraMap
    (a := Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha0)) hβK
  -- The radical moves by a root of unity from the base field.
  let : HasEnoughRootsOfUnity K n := HasEnoughRootsOfUnity.of_injective
    (n := n) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  let e := rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective (𝓞 K) L)
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty (𝓞 K) n)
  let u := e.symm (TauCeti.kummerCharacterOfPowEq hβ0 hβK σ)
  have huPow : ((u : (𝓞 K)ˣ) : 𝓞 K) ^ n = 1 := (mem_rootsOfUnity' n _).mp u.property
  have hu : σ (β : L) = algebraMap (𝓞 K) L (u : (𝓞 K)ˣ) * (β : L) := by
    simp only [u, e, rootsOfUnityEquivOfPrimitiveRoots_symm_apply,
      TauCeti.coe_kummerCharacterOfPowEq_apply, div_mul_cancel₀ _ hβ0]
  have huInt : σ • β = algebraMap (𝓞 K) (𝓞 L) (u : (𝓞 K)ˣ) * β := by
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
  have hdvd : n ∣ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) - 1 := by
    rw [← (Ideal.LiesOver.over (P := Q) (p := P)), ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply]
    exact Ideal.dvd_absNorm_sub_one hP
  have hfrob := Ideal.Quotient.eq.mpr (hσ.sub_pow_mul_mem hdvd hβ)
  rw [MulSemiringAction.toAlgHom_apply, huInt, map_mul, map_mul, map_pow,
    ← (Ideal.LiesOver.over (P := Q) (p := P)), ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at hfrob
  have hquot := mul_right_cancel₀ hβQ hfrob
  have heq : powerResidueSymbol P n (Ideal.Quotient.mk P a) = ((u : (𝓞 K)ˣ) : 𝓞 K) := by
    apply (powerResidueSymbol_eq_iff hP huPow).2
    apply Ideal.quotientMap_injective' (I := Q) (f := algebraMap (𝓞 K) (𝓞 L))
      (H := (Ideal.LiesOver.over (P := Q) (p := P)).le)
      (Ideal.LiesOver.over (P := Q) (p := P)).ge
    simpa only [map_pow, Ideal.quotientMap_mk] using hquot
  rw [heq, hu]

end IsArithFrobAt
