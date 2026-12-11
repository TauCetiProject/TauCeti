/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import TauCeti.NumberTheory.ArithmeticFunction.Defs
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Shift
import TauCeti.NumberTheory.DirichletCharacter.PrimeValues
import TauCeti.NumberTheory.LSeries.DilateSq
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor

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
positive integers all of whose prime factors divide `Q` (`TauCeti.LSeries.IsSmoothFactor`,
`Newform.isSmoothFactor_smoothFactor`). The coefficients `b_f` of `B_f` are supported on the
integers prime to `Q`, with `b_f(1) = 1`. Clearing the powers `D^s` and comparing coefficients,
the `Q`-smooth and the coprime parts separate, so `b_f = b_g`
(`TauCeti.LSeries.IsSmoothFactor.eq_of_mul_eq_mul`). At the square of a prime `ℓ ∤ Q`,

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

open UpperHalfPlane DirichletCharacter ArithmeticFunction
open scoped LSeries.notation

namespace HeckeRing.GL2.Newform

variable {Q : ℕ}

/-! ### The Dirichlet L-functions of the nebentypus identity as one Dirichlet series -/

/-- The Dirichlet coefficients of the product of the L-series of `ψ₁` at `2s - k`, of `ψ₂` at
`4s - 2k - 1`, of `ψ₃` at `2s - k + 1` and of `ψ₄` at `4s - 2k + 2`. For `Q ≠ 0` and
`Re s > k / 2 + 1 / 2` its L-series sums to the product of the Dirichlet L-functions `LFunction`
at these points (`LSeriesHasSum_bCoeff`). -/
private noncomputable def bCoeff (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) :
    ArithmeticFunction ℂ :=
  (ψ₁.twistCoeff k * (ψ₂.twistCoeff (2 * k + 1)).dilateSq * ψ₃.twistCoeff (k - 1) *
    (ψ₄.twistCoeff (2 * k - 2)).dilateSq).dilateSq

private theorem LSeriesHasSum_bCoeff [NeZero Q] (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : (k : ℝ) / 2 + 1 / 2 < s.re) :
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
  simp only [bCoeff, dilateSq_apply_one, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one,
    mul_one]

/-- At the square of a prime `ℓ` only the L-series of `ψ₁` and `ψ₃` contribute. -/
private theorem bCoeff_apply_sq (k : ℤ) (ψ₁ ψ₂ ψ₃ ψ₄ : DirichletCharacter ℂ Q) {ℓ : ℕ}
    (hℓ : ℓ.Prime) :
    bCoeff k ψ₁ ψ₂ ψ₃ ψ₄ (ℓ ^ 2) = ψ₁ ℓ * (ℓ : ℂ) ^ (k : ℂ) + ψ₃ ℓ * (ℓ : ℂ) ^ ((k : ℂ) - 1) := by
  -- a dilation by squares vanishes at `ℓ`
  have hsq (F : ArithmeticFunction ℂ) : F.dilateSq ℓ = 0 :=
    F.dilateSq_apply_of_not_isSquare hℓ.prime.not_isSquare
  rw [bCoeff, dilateSq_apply_sq, mul_apply_prime _ _ hℓ, mul_apply_prime _ _ hℓ,
    mul_apply_prime _ _ hℓ, hsq, hsq, twistCoeff_apply _ _ hℓ.ne_zero,
    twistCoeff_apply _ _ hℓ.ne_zero]
  simp only [dilateSq_apply_one, ArithmeticFunction.mul_apply_one, twistCoeff_apply_one]
  ring

/-! ### Comparing the coefficients of the nebentypus identity -/

variable {N M : ℕ} [NeZero N] [NeZero M] {k : ℤ}

/-- The Dirichlet coefficients of the four Dirichlet L-functions on the left side of the
nebentypus identity. For `Q ≠ 0` and `Re s > k / 2 + 1 / 2` its L-series sums to their product
(`LSeriesHasSum_lFunctionCoeff`). -/
private noncomputable def lFunctionCoeff (f : Newform N k) (g : Newform M k) (hN : N ∣ Q)
    (hM : M ∣ Q) : ArithmeticFunction ℂ :=
  bCoeff k (changeLevel hN f.dirichletLift)⁻¹ (changeLevel hM g.dirichletLift ^ 2)⁻¹
    (changeLevel hM g.conj.dirichletLift) (changeLevel hN f.conj.dirichletLift ^ 2)

private theorem LSeriesHasSum_lFunctionCoeff [NeZero Q] (f : Newform N k) (g : Newform M k)
    (hN : N ∣ Q) (hM : M ∣ Q) {s : ℂ} (hs : (k : ℝ) / 2 + 1 / 2 < s.re) :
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

/-- The nebentypes of newforms whose coefficients agree at every prime `p ∤ Q` induce the same
Dirichlet character modulo `Q`. For `Q ≠ 0`, cancelling the smooth factors from the nebentypus
identity (`TauCeti.LSeries.IsSmoothFactor.eq_of_mul_eq_mul`) shows that the coefficients of the
Dirichlet L-functions on its two sides are equal. At the square of a prime `ℓ ∤ Q` they are
`χ(ℓ)⁻¹ ℓ^k + χ'(ℓ)⁻¹ ℓ^(k-1)` and `χ'(ℓ)⁻¹ ℓ^k + χ(ℓ)⁻¹ ℓ^(k-1)`, and these agree only if
`χ(ℓ) = χ'(ℓ)`. (For `Q = 0` no prime is prime to `Q`, and the conclusion holds because both
nebentypes take the value `(-1)^k` at `-1`.) -/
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
  -- cancelling the smooth factors, the coefficients of the Dirichlet L-functions agree
  have hb : lFunctionCoeff f g hN hM = lFunctionCoeff g f hM hN :=
    (isSmoothFactor_smoothFactor f g hN hM).eq_of_mul_eq_mul (x := (k : ℝ) / 2 + 1)
      (isSmoothFactor_smoothFactor g f hM hN)
      (support_lFunctionCoeff_subset f g hN hM) (support_lFunctionCoeff_subset g f hM hN)
      (lFunctionCoeff_apply_one f g hN hM) (lFunctionCoeff_apply_one g f hM hN)
      (fun _ hs ↦ LSeriesHasSum_lFunctionCoeff f g hN hM (by linarith))
      (fun _ hs ↦ LSeriesHasSum_lFunctionCoeff g f hM hN (by linarith))
      fun _ hs ↦ by simpa only [mul_assoc] using smoothFactor_mul_LFunction_eq f g hN hM h hs
  refine eq_iff_eventually_apply_prime_eq.mpr (.of_forall fun ℓ hℓ ↦ ?_)
  -- the coefficients at `ℓ ^ 2`
  have H := congr($hb (ℓ ^ 2))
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
the composite indices. For `Q ≠ 0` the proof compares the coefficients of the two sides of the
nebentypus identity `Newform.smoothFactor_mul_LFunction_eq` at a multiple of `Q` divisible by the
exceptional primes. -/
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

/-! ### Checks -/

/-- `f = Δ`, `N = 1` and `S = {2, 3}`: a newform of weight twelve whose `aₚ` agree with those of `Δ`
at the primes `p ≥ 5` prime to its level has level one, the function `Δ` and trivial nebentypus.
For `g = Δ` this gives equal functions and the same trivial character. -/
example {M : ℕ} [NeZero M] (g : Newform M 12)
    (h : ∀ p : ℕ, p.Prime → p ∉ ({2, 3} : Finset ℕ) → p.Coprime M →
      (qExpansion 1 g.toCuspForm).coeff p = (qExpansion 1 ModularForm.discriminant).coeff p) :
    M = 1 ∧ ⇑g.toCuspForm = ModularForm.discriminant ∧ g.χ = 1 := by
  obtain ⟨rfl, -, hg⟩ :=
    exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq
      TauCeti.discriminantNewform g {2, 3} fun p hp hpS hpM ↦ by
        rw [TauCeti.coe_discriminantNewform, h p hp hpS (by rwa [one_mul] at hpM)]
  refine ⟨rfl, by rw [← hg, TauCeti.coe_discriminantNewform], ?_⟩
  rw [TauCeti.eq_discriminantNewform g, TauCeti.discriminantNewform_χ]

/-- `Δ` viewed at level two, the eigenform `V₁ Δ`, has the Fourier coefficients of `Δ`, but it is
old and not new: it is no newform of level two, so it cannot force `2 = 1`. -/
example (h : 1 * 1 ∣ 2) :
    (∀ n, (qExpansion 1 (TauCeti.discriminantNewform.toEigenformAwayFromLevel.levelRaise 1
        h).toCuspForm).coeff n = (qExpansion 1 ModularForm.discriminant).coeff n) ∧
      (TauCeti.discriminantNewform.toEigenformAwayFromLevel.levelRaise 1 h).toCuspForm ∈
        TauCeti.cuspFormsOld 2 12 ∧
      (TauCeti.discriminantNewform.toEigenformAwayFromLevel.levelRaise 1 h).toCuspForm ∉
        TauCeti.cuspFormsNew 2 12 := by
  have hc : (TauCeti.discriminantNewform.toEigenformAwayFromLevel.levelRaise 1 h).conductor =
      1 := by
    rw [EigenformAwayFromLevel.conductor_levelRaise, conductor_toEigenformAwayFromLevel]
  refine ⟨fun n ↦ ?_,
    (EigenformAwayFromLevel.conductor_ne_self_iff_mem_cuspFormsOld _).mp (by omega),
    fun hnew ↦ absurd ((EigenformAwayFromLevel.conductor_eq_self_iff_mem_cuspFormsNew _).mpr hnew)
      (by omega)⟩
  rw [EigenformAwayFromLevel.levelRaise_toCuspForm,
    TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map 1),
    ite_eq_left (one_dvd n), Nat.div_one, TauCeti.coe_discriminantNewform]

end HeckeRing.GL2.Newform
