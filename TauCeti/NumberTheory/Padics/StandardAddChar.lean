/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# The standard additive character of `ℚ_p`

The standard character `ψ_p` of `ℚ_p` is the standard character
`TauCeti.GlobalNumberFields.adicCompletionAddChar ℚ v` of the completion of `ℚ` at the place `v`
of `p`, transported to `ℚ_p` along Mathlib's `Padic.adicCompletionEquiv`. It follows Tate's sign
convention: on a rational number `a / p ^ k` it is `exp (2πi a / p ^ k)`, so `ψ_p (x)` is
`exp (2πi {x})` for the class `{x}` of `x` in `ℚ_p/ℤ_p`. The opposite convention
`exp (-2πi {x})` is `(padicAddChar p)⁻¹`.

## Main definitions

* `TauCeti.padicAddChar p`: the standard additive character of `ℚ_p`.

## Main results

* `TauCeti.continuous_padicAddChar`, `TauCeti.padicAddChar_ne_one`: `ψ_p` is continuous and
  nontrivial.
* `TauCeti.padicAddChar_apply_of_norm_le_one`: `ψ_p` is trivial on `ℤ_p`.
* `TauCeti.forall_padicAddChar_mul_eq_one_iff`: the annihilator of `ℤ_p` under
  `(x, y) ↦ ψ_p (x y)` is `ℤ_p`.
* `TauCeti.padicAddChar_intCast_div_pow`: `ψ_p (a / p ^ k) = exp (2πi a / p ^ k)`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Rat.HeightOneSpectrum
open TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **The standard additive character `ψ_p` of `ℚ_p`**: the standard character of the completion
of `ℚ` at the place of `p`, transported to `ℚ_p`. Its value at `a / p ^ k` is
`exp (2πi a / p ^ k)` (`padicAddChar_intCast_div_pow`). -/
def padicAddChar : AddChar ℚ_[p] Circle :=
  (adicCompletionAddChar ℚ (primesEquiv.symm ⟨p, Fact.out⟩)).compAddMonoidHom
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ : ℚ_[p] →+ _)

/-- `ψ_p` is the standard character of the completion of `ℚ` at `p`, through the transport. -/
theorem padicAddChar_apply (x : ℚ_[p]) :
    padicAddChar p x = adicCompletionAddChar ℚ (primesEquiv.symm ⟨p, Fact.out⟩)
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) :=
  (rfl)

variable {p}

/-- The transport of `ℚ_p` to the completion of `ℚ` at `p` matches their integers. -/
private theorem adicCompletionEquiv_mem_iff {x : ℚ_[p]} :
    Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x ∈
        (primesEquiv.symm ⟨p, Fact.out⟩).adicCompletionIntegers ℚ ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm ⟨_, h⟩).norm_le_one
    rw [PadicInt.norm_def] at this
    simpa [PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) ⟨p, Fact.out⟩ ⟨_, h⟩]
      using this
  · exact PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) ⟨p, Fact.out⟩ ⟨x, h⟩ ▸
      ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p, Fact.out⟩) ⟨x, h⟩).property

/-- `ψ_p` is trivial on `ℤ_p`. -/
theorem padicAddChar_apply_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : padicAddChar p x = 1 := by
  rw [padicAddChar_apply]
  exact adicCompletionAddChar_apply_of_mem (adicCompletionEquiv_mem_iff.mpr hx)

/-- `ψ_p` is continuous. -/
theorem continuous_padicAddChar : Continuous (padicAddChar p) :=
  continuous_adicCompletionAddChar.comp (map_continuous (Padic.adicCompletionEquiv (𝓞 ℚ) _))

/-- **The annihilator of `ℤ_p` is `ℤ_p`.** For `y ∈ ℚ_p`, `ψ_p (x y) = 1` for every `x ∈ ℤ_p`
exactly when `y ∈ ℤ_p`, because the different of `ℚ` is trivial. -/
theorem forall_padicAddChar_mul_eq_one_iff (y : ℚ_[p]) :
    (∀ x : ℚ_[p], ‖x‖ ≤ 1 → padicAddChar p (x * y) = 1) ↔ ‖y‖ ≤ 1 := by
  set e := Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩
  have hd : differentIdeal ℤ (𝓞 ℚ) = ⊤ :=
    differentIdeal_ringOfIntegers_rat_eq_int.symm.trans differentIdeal_self
  have hc : FractionalIdeal.count ℚ (primesEquiv.symm ⟨p, Fact.out⟩)
      (differentIdeal ℤ (𝓞 ℚ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 0 := by
    rw [hd, FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  have key := forall_adicCompletionAddChar_mul_eq_one_iff (e y)
  rw [hc, WithZero.exp_zero, ← HeightOneSpectrum.mem_adicCompletionIntegers,
    adicCompletionEquiv_mem_iff] at key
  rw [← key]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    have := h x (adicCompletionEquiv_mem_iff.mp hx)
    rwa [padicAddChar_apply, map_mul] at this
  · rw [padicAddChar_apply, map_mul]
    exact h _ (adicCompletionEquiv_mem_iff.mpr hx)

/-- `ψ_p` is nontrivial: it is not trivial on `p⁻¹ ℤ_p`. -/
theorem padicAddChar_ne_one : padicAddChar p ≠ 1 := fun h ↦ by
  have := (forall_padicAddChar_mul_eq_one_iff (p := p) (p : ℚ_[p])⁻¹).mp fun _ _ ↦ by
    rw [h, _root_.one_apply]
  rw [norm_inv, Padic.norm_p, inv_inv] at this
  exact absurd this (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- **`ψ_p (a / p ^ k) = exp (2πi a / p ^ k)`** for `a ∈ ℤ`: the rational number `a / p ^ k` is
integral at every other prime, so the standard character of the finite adeles takes the value
`exp (2πi a / p ^ k)` on it. -/
theorem padicAddChar_intCast_div_pow (a : ℤ) (k : ℕ) :
    padicAddChar p (a / p ^ k) = Real.fourierChar (a / p ^ k : ℝ) := by
  set q : ℚ := a / p ^ k
  have hq : (a / p ^ k : ℚ_[p]) = algebraMap ℚ ℚ_[p] q := by simp [q]
  rw [hq, padicAddChar_apply, AlgEquivClass.commutes, adicCompletionAddChar_apply,
    finiteAdeleAddChar_apply_of_sub_mem (x := q)]
  · simp [numberFieldTraceChar_apply, q]
  refine mem_integralAdeles.mpr fun w ↦ ?_
  set P : Nat.Primes := ⟨p, Fact.out⟩
  rw [FiniteAdeleRing.sub_apply]
  by_cases hw : w = primesEquiv.symm P
  · rw [hw, single_apply_self]
    -- the two images of `q` in the completion agree definitionally
    convert zero_mem ((primesEquiv.symm P).adicCompletionIntegers ℚ)
    exact sub_self _
  · have : Fact (primesEquiv w : ℕ).Prime := ⟨(primesEquiv w).property⟩
    rw [single_apply_of_ne hw, zero_sub]
    refine neg_mem ?_
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.mem_adicCompletionIntegers,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      (valuation_equiv_padicValuation w).le_one_iff_le_one]
    -- the prime `ℓ` of `w` is not `p`, so `p` is an `ℓ`-adic unit
    have hp : ¬((primesEquiv w : ℕ) : ℤ) ∣ p := fun h ↦ hw <|
      (Equiv.eq_symm_apply _).mpr <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq (primesEquiv w).property Fact.out).mp
          (Int.natCast_dvd_natCast.mp h)
    simp only [q, map_div₀, map_pow]
    rw [← Int.cast_natCast (R := ℚ) p, Rat.padicValuation_cast, Rat.padicValuation_cast,
      Int.padicValuation_eq_one_iff.mpr hp, one_pow, div_one]
    exact Int.padicValuation_le_one _ _

end TauCeti
