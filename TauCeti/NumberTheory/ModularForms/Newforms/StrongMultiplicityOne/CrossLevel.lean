/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.ArithmeticFunction.SmoothCoprime
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Shift
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.LSeries.DilateSq
import TauCeti.NumberTheory.LSeries.SmoothFactor
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

/-!
# Strong multiplicity one across levels from the coefficients at the primes

Let `f` and `g` be newforms of the same weight `k` and of levels `N` and `M`, whose Fourier
coefficients `a_p` agree at every prime `p ∤ N M` outside a finite set. Nothing is assumed about
their nebentypes `χ` and `χ'`. Then `N = M`, `χ = χ'`, and `f = g` as functions on `ℍ` (Miyake,
Theorem 4.6.19). By
`HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq` it suffices to
show that `χ` and `χ'` induce the same character modulo `lcm N M`.

The value of a nebentypus at a good prime `ℓ` is not determined by `a_ℓ`. It is recovered from the
nebentypus identity `Newform.smoothFactor_mul_LFunction_eq`. For a nonzero common multiple `Q` of
`N` and `M` such that `a_p(f) = a_p(g)` at every prime `p ∤ Q`, write `χ` and `χ'` also for the
nebentypes raised to level `Q`. On `Re s > k / 2 + 1` the identity has the shape
`A_f(s) B_f(s) = A_g(s) B_g(s)`, where

`B_f(s) = L(2s - k, χ⁻¹) L(4s - 2k - 1, χ'⁻²) L(2s - k + 1, χ'⁻¹) L(4s - 2k + 2, χ⁻²)`

is a product of Dirichlet L-functions of characters modulo `Q`, `B_g` is the same with `χ` and
`χ'` exchanged, and `A_f`, `A_g` (`Newform.smoothFactor`) are finite products of constants, powers
`n^s` and Euler factors at the primes dividing `Q`. So `A_f(s) = D^s ∑ α(n) n^(-s)` for some `D`
and some nonzero `α` supported on the `Q`-smooth numbers `Nat.factoredNumbers Q.primeFactors`, the
positive integers all of whose prime factors divide `Q` (`LSeries.IsSmoothFactor`). The
coefficients `b_f` of `B_f` are supported on the integers prime to `Q`, with `b_f(1) = 1`.
Clearing the powers `D^s` and comparing coefficients, the `Q`-smooth and the coprime parts
separate, so `b_f = b_g` (`LSeries.IsSmoothFactor.eq_of_mul_eq_mul`). At the square of a prime
`ℓ ∤ Q`,

`b_f(ℓ²) = χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` and `b_g(ℓ²) = χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)`,

so `(χ(ℓ)⁻¹ - χ'(ℓ)⁻¹) (ℓ^k - ℓ^(k-1)) = 0`, and `χ(ℓ) = χ'(ℓ)`.

## Main results

All in the namespace `HeckeRing.GL2.Newform`:

* `χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq`: if `a_p(f) = a_p(g)` at every
  prime `p ∤ Q` outside a finite set, for a common multiple `Q` of the levels, the nebentypes
  induce the same character modulo `Q`.
* `exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq`: **strong
  multiplicity one across levels**, from the coefficients at the primes alone: `N = M`, the
  nebentypes agree, and `f = g` as functions on `ℍ`.

## References

* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.6.19.
-/

public section

open UpperHalfPlane LSeries DirichletCharacter ArithmeticFunction
open scoped LSeries.notation

namespace HeckeRing.GL2.Newform

variable {Q : ℕ}

/-! ### The Dirichlet L-functions of the nebentypus identity as one Dirichlet series -/

/-- The coefficients of `L(2s - k, ψ₁) L(4s - 2k - 1, ψ₂) L(2s - k + 1, ψ₃) L(4s - 2k + 2, ψ₄)`. -/
private noncomputable def bCoeff (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    ArithmeticFunction ℂ :=
  (ψ₁.twistCoeff k * (ψ₂.twistCoeff (2 * k + 1)).dilateSq * ψ₃.twistCoeff (k - 1) *
    (ψ₄.twistCoeff (2 * k - 2)).dilateSq).dilateSq

private theorem LSeriesHasSum_bCoeff [NeZero Q] (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    LSeriesHasSum ↗(bCoeff k ψ₁ ψ₂ ψ₃ ψ₄) s (LFunction ψ₁ (2 * s - k) *
      LFunction ψ₂ (4 * s - 2 * k - 1) * LFunction ψ₃ (2 * s - k + 1) *
        LFunction ψ₄ (2 * (2 * s - k + 1))) := by
  -- the arguments of the L-functions of `ψ₂`, `ψ₃`, `ψ₄`, as dilation and twisting produce them
  have e₂ : 2 * (2 * s) - (2 * (k : ℂ) + 1) = 4 * s - 2 * k - 1 := by ring
  have e₃ : 2 * s - ((k : ℂ) - 1) = 2 * s - k + 1 := by ring
  have e₄ : 2 * (2 * s) - (2 * (k : ℂ) - 2) = 2 * (2 * s - k + 1) := by ring
  have h₁ : 1 < (2 * s - (k : ℂ)).re := by
    norm_num
    linarith
  have h₂ : 1 < (2 * (2 * s) - (2 * (k : ℂ) + 1)).re := by
    norm_num
    linarith
  have h₃ : 1 < (2 * s - ((k : ℂ) - 1)).re := by
    norm_num
    linarith
  have h₄ : 1 < (2 * (2 * s) - (2 * (k : ℂ) - 2)).re := by
    norm_num
    linarith
  rw [bCoeff, LSeriesHasSum_dilateSq_iff, ← e₂, ← e₄, ← e₃]
  exact LSeriesHasSum_mul (LSeriesHasSum_mul (LSeriesHasSum_mul
    (ψ₁.LSeriesHasSum_twistCoeff _ h₁)
    ((LSeriesHasSum_dilateSq_iff _ _).mpr (ψ₂.LSeriesHasSum_twistCoeff _ h₂)))
    (ψ₃.LSeriesHasSum_twistCoeff _ h₃))
    ((LSeriesHasSum_dilateSq_iff _ _).mpr (ψ₄.LSeriesHasSum_twistCoeff _ h₄))

/-- Like the characters, the coefficients of their L-functions are supported on the integers
coprime to `Q`. -/
private theorem support_bCoeff_subset (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    Function.support (bCoeff k ψ₁ ψ₂ ψ₃ ψ₄) ⊆ {n | n.Coprime Q} := by
  have hmul : ∀ a ∈ {n : ℕ | n.Coprime Q}, ∀ b ∈ {n : ℕ | n.Coprime Q},
      a * b ∈ {n : ℕ | n.Coprime Q} :=
    fun _ ha _ hb ↦ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩
  have hsq : ∀ m ∈ {n : ℕ | n.Coprime Q}, m ^ 2 ∈ {n : ℕ | n.Coprime Q} :=
    fun _ hm ↦ Nat.Coprime.pow_left 2 hm
  exact support_dilateSq_subset hsq <| support_mul_subset hmul
    (support_mul_subset hmul (support_mul_subset hmul (ψ₁.support_twistCoeff_subset _)
      (support_dilateSq_subset hsq (ψ₂.support_twistCoeff_subset _)))
      (ψ₃.support_twistCoeff_subset _))
    (support_dilateSq_subset hsq (ψ₄.support_twistCoeff_subset _))

private theorem bCoeff_apply_one (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ 1 = 1 := by
  -- a dilation by squares keeps its value at `1 = 1²`
  have hone (F : ArithmeticFunction ℂ) : F.dilateSq 1 = F 1 := by
    simpa only [one_pow] using F.dilateSq_apply_sq 1
  simp only [bCoeff, hone, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one, mul_one]

/-- At the square of a prime `ℓ` only `L(2s - k, ψ₁)` and `L(2s - k + 1, ψ₃)` contribute. -/
private theorem bCoeff_apply_sq (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) {ℓ : ℕ}
    (hℓ : ℓ.Prime) :
    bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ (ℓ ^ 2) = ψ₁ ℓ * (ℓ : ℂ) ^ (k : ℂ) + ψ₃ ℓ * (ℓ : ℂ) ^ ((k : ℂ) - 1) := by
  -- a convolution at `ℓ = ℓ¹` has the two terms at `(1, ℓ)` and `(ℓ, 1)`
  have hmul (F G : ArithmeticFunction ℂ) : (F * G) ℓ = F 1 * G ℓ + F ℓ * G 1 := by
    simpa [Finset.Nat.antidiagonal_succ, add_comm] using mul_apply_prime_pow F G hℓ 1
  -- a dilation by squares vanishes at `ℓ` and keeps its value at `1 = 1²`
  have hsq (F : ArithmeticFunction ℂ) : F.dilateSq ℓ = 0 :=
    F.dilateSq_apply_of_not_isSquare hℓ.prime.not_isSquare
  have hone (F : ArithmeticFunction ℂ) : F.dilateSq 1 = F 1 := by
    simpa only [one_pow] using F.dilateSq_apply_sq 1
  rw [bCoeff, dilateSq_apply_sq, hmul, hmul, hmul, hsq, hsq, twistCoeff_apply _ _ hℓ.ne_zero,
    twistCoeff_apply _ _ hℓ.ne_zero]
  simp only [hone, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one]
  ring

/-! ### Comparing the coefficients of the nebentypus identity -/

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- The factor in front of the Dirichlet L-functions is `D^s` times a nonzero Dirichlet series
supported on the `Q`-smooth numbers: a product of nonzero constants, powers of divisors of `Q` and
Euler factors at the primes dividing `Q`. -/
private theorem isSmoothFactor_smoothFactor [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) : IsSmoothFactor Q (smoothFactor f g hN hM) := by
  have hdvd {n : ℕ} (hn : n ∣ Q) : n ∈ Nat.factoredNumbers Q.primeFactors :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hn, Nat.primeFactors_mono hn (NeZero.ne Q)⟩
  have hsm {p : ℕ} (hp : p ∈ Q.primeFactors) := hdvd (Nat.dvd_of_mem_primeFactors hp)
  have hgt {p : ℕ} (hp : p ∈ Q.primeFactors) := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hε (ψ : DirichletCharacter ℂ Q) : ψ.primitiveCharacter.rootNumber ≠ 0 :=
    rootNumber_ne_zero ψ.primitiveCharacter_isPrimitive
  unfold smoothFactor
  refine .mul (.mul (.mul (.mul (.mul ?_ ?_) ?_) ?_) (.mul (.mul (.mul ?_ ?_) ?_) ?_))
    (.mul (.mul (.mul ?_ ?_) ?_) ?_)
  · exact isSmoothFactor_const f.frickePseudoEigenvalue_ne_zero
  · exact isSmoothFactor_cpow (hdvd hN) 1 (-((k : ℂ) / 2)) fun s ↦ by push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_eulerFactor_sub (hsm hp) (hgt hp) _ _ _
  · exact .prod fun p hp ↦ isSmoothFactor_eulerFactor (hsm hp) (hgt hp) _ _
  · exact isSmoothFactor_const (hε _)
  · exact isSmoothFactor_cpow (hdvd (conductor_dvd_level _)) 2 (-(k : ℂ) - 1 / 2) fun s ↦ by
      push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow (hsm hp) (hgt hp) _ (-(k : ℂ) - 1)
      two_ne_zero fun s ↦ by push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow_sub (hsm hp) (hgt hp) _ (k : ℂ)
      two_ne_zero fun s ↦ by push_cast; ring
  · exact isSmoothFactor_const (hε _)
  · exact isSmoothFactor_cpow (hdvd (conductor_dvd_level _)) 4 (-2 * (k : ℂ) - 3 / 2) fun s ↦ by
      push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow (hsm hp) (hgt hp) _ (-2 * (k : ℂ) - 2)
      four_ne_zero fun s ↦ by push_cast; ring
  · exact .prod fun p hp ↦ isSmoothFactor_one_sub_cpow_sub (hsm hp) (hgt hp) _ (2 * (k : ℂ) + 1)
      four_ne_zero fun s ↦ by push_cast; ring

/-- The coefficients of the product of Dirichlet L-functions on the left side of the nebentypus
identity. -/
private noncomputable def lFunctionCoeff (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : ArithmeticFunction ℂ :=
  bCoeff k (changeLevel hN f.dirichletLift)⁻¹ (changeLevel hM g.dirichletLift ^ 2)⁻¹
    (changeLevel hM g.conj.dirichletLift) (changeLevel hN f.conj.dirichletLift ^ 2)

private theorem LSeriesHasSum_lFunctionCoeff [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    LSeriesHasSum ↗(lFunctionCoeff f g hN hM) s
      (LFunction (changeLevel hN f.dirichletLift)⁻¹ (2 * s - k) *
        LFunction (changeLevel hM g.dirichletLift ^ 2)⁻¹ (4 * s - 2 * k - 1) *
        LFunction (changeLevel hM g.conj.dirichletLift) (2 * s - k + 1) *
        LFunction (changeLevel hN f.conj.dirichletLift ^ 2) (2 * (2 * s - k + 1))) := by
  rw [lFunctionCoeff]
  exact LSeriesHasSum_bCoeff k _ _ _ _ hs

private theorem support_lFunctionCoeff_subset (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : Function.support (lFunctionCoeff f g hN hM) ⊆ {n | n.Coprime Q} := by
  rw [lFunctionCoeff]
  exact support_bCoeff_subset _ _ _ _ _

private theorem lFunctionCoeff_apply_one (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : lFunctionCoeff f g hN hM 1 = 1 := by
  rw [lFunctionCoeff, bCoeff_apply_one]

/-- Cancelling the smooth factors from the nebentypus identity
(`LSeries.IsSmoothFactor.eq_of_mul_eq_mul`): the coefficients of the Dirichlet L-functions on its
two sides are equal. (For `Q = 0` both are supported on `{1}`, where they take the value `1`.) -/
private theorem lFunctionCoeff_eq (f : Newform N k) (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    lFunctionCoeff f g hN hM = lFunctionCoeff g f hM hN := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · ext n
    rcases eq_or_ne n 1 with rfl | hn
    · rw [lFunctionCoeff_apply_one, lFunctionCoeff_apply_one]
    have h0 {F : ArithmeticFunction ℂ} (hF : Function.support F ⊆ {n | n.Coprime 0}) : F n = 0 :=
      Function.notMem_support.mp fun hFn ↦ hn ((Nat.coprime_zero_right n).mp (hF hFn))
    rw [h0 (support_lFunctionCoeff_subset f g hN hM), h0 (support_lFunctionCoeff_subset g f hM hN)]
  have : NeZero Q := ⟨hQ⟩
  exact (isSmoothFactor_smoothFactor f g hN hM).eq_of_mul_eq_mul
    (isSmoothFactor_smoothFactor g f hM hN)
    (support_lFunctionCoeff_subset f g hN hM) (support_lFunctionCoeff_subset g f hM hN)
    (lFunctionCoeff_apply_one f g hN hM) (lFunctionCoeff_apply_one g f hM hN)
    (fun _ hs ↦ LSeriesHasSum_lFunctionCoeff f g hN hM hs)
    (fun _ hs ↦ LSeriesHasSum_lFunctionCoeff g f hM hN hs)
    fun _ hs ↦ by simpa only [mul_assoc] using smoothFactor_mul_LFunction_eq f g hN hM h hs

/-- The nebentypes of newforms whose coefficients agree at every prime `p ∤ Q` induce the same
Dirichlet character modulo `Q`. At the square of a prime `ℓ`, the coefficients of the nebentypus
identity are `χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` and `χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)`, and these agree
only if `χ(ℓ) = χ'(ℓ)`. (For `Q = 0` no prime is prime to `Q`, and the conclusion holds because
both nebentypes take the value `(-1)^k` at `-1`.) -/
private theorem changeLevel_dirichletLift_eq (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q)
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    changeLevel hN f.dirichletLift = changeLevel hM g.dirichletLift := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · -- the units of `ZMod 0 = ℤ` are `±1`
    refine MulChar.ext fun u ↦ ?_
    obtain hu | hu : (u : ZMod 0) = 1 ∨ (u : ZMod 0) = -1 := Int.isUnit_iff.mp u.isUnit
    · rw [hu, MulChar.map_one, MulChar.map_one]
    · rw [hu, changeLevel_apply_neg_one, changeLevel_apply_neg_one, dirichletLift_apply_neg_one,
        dirichletLift_apply_neg_one]
  have : NeZero Q := ⟨hQ⟩
  refine eq_iff_eventually_apply_prime_eq.mpr (.of_forall fun ℓ hℓ ↦ ?_)
  -- the coefficients at `ℓ ^ 2`
  have H := congr($(lFunctionCoeff_eq f g hN hM h) (ℓ ^ 2))
  simp only [lFunctionCoeff, bCoeff_apply_sq _ _ _ _ _ hℓ, dirichletLift_conj, map_inv,
    MulChar.inv_apply_eq_inv'] at H
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hX : (ℓ : ℂ) ^ ((k : ℂ) - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hℓ0)
  have hℓ1 : (ℓ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hℓ.ne_one)
  have hk : (ℓ : ℂ) ^ (k : ℂ) = (ℓ : ℂ) ^ ((k : ℂ) - 1) * ℓ := by
    conv_lhs => rw [← sub_add_cancel (k : ℂ) 1, Complex.cpow_add _ _ hℓ0, Complex.cpow_one]
  rw [hk] at H
  have H' : ((changeLevel hN f.dirichletLift ℓ)⁻¹ - (changeLevel hM g.dirichletLift ℓ)⁻¹) *
      ((ℓ : ℂ) ^ ((k : ℂ) - 1) * ((ℓ : ℂ) - 1)) = 0 := by
    linear_combination H
  exact inv_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_right (mul_ne_zero hX hℓ1)))

/-! ### Strong multiplicity one across levels -/

/-- **The coefficients at the primes determine the nebentypus across levels.** If newforms `f`
and `g` of the same weight and of levels `N` and `M` dividing `Q` have the same Fourier
coefficient `a_p` at every prime `p ∤ Q` outside a finite set, their nebentypes induce the same
character modulo `Q`. (For `Q = 0` no prime is prime to `Q`, and the conclusion holds because
both nebentypes take the value `(-1)^k` at `-1`.)

Unlike `Newform.χ_comp_unitsMap_eq_of_forall_notMem_qExpansion_coeff_eq`, nothing is assumed at
the composite indices. The proof compares the coefficients of the two sides of the nebentypus
identity `Newform.smoothFactor_mul_LFunction_eq` at a multiple of `Q` divisible by the exceptional
primes. -/
theorem χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq (f : Newform N k)
    (g : Newform M k) (hN : N ∣ Q) (hM : M ∣ Q) {S : Finset ℕ}
    (h : ∀ p : ℕ, p.Prime → p.Coprime Q → p ∉ S →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    f.χ.comp (ZMod.unitsMap hN) = g.χ.comp (ZMod.unitsMap hM) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · -- no prime is prime to `0`
    rw [← changeLevel_dirichletLift_toUnitHom, ← changeLevel_dirichletLift_toUnitHom,
      changeLevel_dirichletLift_eq f g hN hM fun p hp hp0 ↦
        (hp.ne_one ((Nat.coprime_zero_right p).mp hp0)).elim]
  -- a multiple of `Q` divisible by the primes of `S`
  have hL : Q ∣ Q * ∏ p ∈ S with p.Prime, p := dvd_mul_right _ _
  have : NeZero (Q * ∏ p ∈ S with p.Prime, p) := ⟨mul_ne_zero hQ
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Finset.mem_filter.mp hp).2.ne_zero)⟩
  have hχQ := congrArg MulChar.toUnitHom (changeLevel_dirichletLift_eq f g (hN.trans hL)
    (hM.trans hL) fun p hp hpQ ↦ h p hp (hpQ.coprime_dvd_right hL) fun hpS ↦
      hp.ne_one (hpQ.eq_one_of_dvd (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS, hp⟩)) _)))
  rw [changeLevel_dirichletLift_toUnitHom, changeLevel_dirichletLift_toUnitHom] at hχQ
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hL)).mp ?_
  rwa [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.unitsMap_comp, ZMod.unitsMap_comp]

/-- **Strong multiplicity one across levels, from the coefficients at the primes** (Miyake,
Theorem 4.6.19, for newforms). Let `f` and `g` be newforms of the same weight `k` and of levels
`N` and `M`, whose Fourier coefficients `a_p` agree at every prime `p ∤ N M` outside a finite set
`S`. Then `N = M`, the nebentypes of `f` and `g` are equal, and `f` and `g` are the same function
on `ℍ`.

Nothing is assumed about the nebentypes, nor at the composite indices; compare
`Newform.level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq`, which assumes that the
nebentypes induce the same character modulo `lcm N M`, and
`Newform.level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq`, which assumes that the
coefficients agree at all indices prime to `N M` outside `S`. -/
theorem exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq
    (f : Newform N k) (g : Newform M k) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → Nat.Coprime p (N * M) →
      (qExpansion 1 f.toCuspForm).coeff p = (qExpansion 1 g.toCuspForm).coeff p) :
    ∃ hNM : N = M, (hNM ▸ f.χ) = g.χ ∧ ⇑f.toCuspForm = ⇑g.toCuspForm := by
  have : NeZero (Nat.lcm N M) := ⟨Nat.lcm_ne_zero (NeZero.ne N) (NeZero.ne M)⟩
  have hχ := χ_comp_unitsMap_eq_of_forall_notMem_prime_qExpansion_coeff_eq f g
    (Nat.dvd_lcm_left N M) (Nat.dvd_lcm_right N M) (S := S) fun p hp hpL hpS ↦ h p hp hpS
      ((hpL.coprime_dvd_right (Nat.dvd_lcm_left N M)).mul_right
        (hpL.coprime_dvd_right (Nat.dvd_lcm_right N M)))
  obtain ⟨rfl, hfg⟩ := level_eq_and_coe_eq_of_forall_notMem_prime_eigenvalue_eq f g hχ (S := S)
    fun p hp hpN hpM hpS ↦ by
      rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN,
        ← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpM]
      exact h p hp hpS (hpN.mul_right hpM)
  exact ⟨rfl, (MonoidHom.cancel_right (ZMod.unitsMap_surjective _)).mp hχ, hfg⟩

end HeckeRing.GL2.Newform
