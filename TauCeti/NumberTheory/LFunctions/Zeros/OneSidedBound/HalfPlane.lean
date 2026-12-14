/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.HalfPlane
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroFree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CharacterSum

/-!
# The signed prime remainder in a zero-free half-plane

Let `d` be an odd prime, `χ_K = (· / d)` and `q ≥ 1` prime to `d`. If no `L(s, ψ)` and no
`L(s, ψ χ_K)`, for `ψ` modulo `q`, vanishes in `Re s > β`, then the signed prime remainder
`R_q = TauCeti.OneSidedBound.primeRemainder d q` satisfies
`|R_q(y)| ≤ C y ^ (max β (1 / 2) - 1)` for every `y ≥ 1`, with `C` depending on `q`, `d` and
`β`; for `β ≥ 1 / 2` the exponent is `β - 1`.

The proof writes `φ(q) y R_q(y)` as the real part of the sum over `ψ` of the differences of the
first Riesz remainders of `ψ` and of `ψ χ_K`
(`TauCeti.OneSidedBound.mul_primeRemainder_eq_re_signed_rieszSum`): the main term `y log y - y`
belongs to the principal `ψ` alone, as no `ψ χ_K` is principal
(`DirichletCharacter.legendreTwist_ne_one`). Each Riesz remainder is at most a constant times
`y ^ max β (1 / 2)` by
`DirichletCharacter.exists_norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_le_rpow`.

## Main results

* `TauCeti.OneSidedBound.exists_abs_primeRemainder_le_rpow_of_zeroFreeRightOf`: the bound
  `|R_q(y)| ≤ C y ^ (max β (1 / 2) - 1)` for `y ≥ 1` under zero-free half-planes `Re s > β` for
  the L-functions of the characters `ψ` modulo `q` and of their twists `ψ χ_K`.
* `TauCeti.OneSidedBound.exists_abs_primeRemainder_le_rpow_neg_one_half`: the case `β = 1 / 2`,
  `|R_q(y)| ≤ C y ^ (-1 / 2)`, when no Dirichlet L-function modulo `q d` vanishes in
  `Re s > 1 / 2`.

## References

* The remainder `R_q` is that of the formal proof in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207; that
  proof does not state the bound proved here.
-/

public section

open ArithmeticFunction Complex DirichletCharacter

namespace TauCeti.OneSidedBound

/-- **The signed prime remainder in a zero-free half-plane.** Let `d` be an odd prime and `q ≥ 1`
prime to `d`. If, for every Dirichlet character `ψ` modulo `q`, neither `L(s, ψ)` nor
`L(s, ψ χ_K)`, `χ_K = (· / d)`, vanishes in `Re s > β`, then there is `C` with
`|R_q(y)| ≤ C y ^ (max β (1 / 2) - 1)` for every `y ≥ 1`. -/
theorem exists_abs_primeRemainder_le_rpow_of_zeroFreeRightOf {d q : ℕ} [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hc : q.Coprime d) {β : ℝ}
    (hψ : ∀ ψ : DirichletCharacter ℂ q, ZeroFreeRightOf β ψ.LFunction)
    (hψK : ∀ ψ : DirichletCharacter ℂ q, ZeroFreeRightOf β (quadraticTwist d ψ).LFunction) :
    ∃ C : ℝ, ∀ y ≥ 1, |primeRemainder d q y| ≤ C * y ^ (max β (1 / 2) - 1) := by
  classical
  have htw (ψ : DirichletCharacter ℂ q) : quadraticTwist d ψ ≠ 1 := by
    rw [quadraticTwist_eq_legendreTwist]
    exact ψ.legendreTwist_ne_one d hd hc
  choose C₁ hC₁ using fun ψ : DirichletCharacter ℂ q ↦
    ψ.exists_norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_le_rpow (hψ ψ)
  choose C₂ hC₂ using fun ψ : DirichletCharacter ℂ q ↦
    (quadraticTwist d ψ).exists_norm_rieszSum_add_mul_logDeriv_entireLFunction_sub_le_rpow (hψK ψ)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  set S := ∑ ψ : DirichletCharacter ℂ q, (C₁ ψ + C₂ ψ)
  refine ⟨S / q.totient, fun y hy ↦ ?_⟩
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  -- the main term `y log y - y` is the Riesz-remainder correction of the principal `ψ` alone
  have hsplit : (∑ ψ : DirichletCharacter ℂ q,
      (rieszSum (fun n ↦ ψ n * (Λ n : ℂ)) y -
        rieszSum (fun n ↦ quadraticTwist d ψ n * (Λ n : ℂ)) y +
        (y : ℂ) * (logDeriv ψ.entireLFunction 1 -
          logDeriv (quadraticTwist d ψ).entireLFunction 1))) -
      (y : ℂ) * ((Real.log y : ℂ) - 1) =
      ∑ ψ : DirichletCharacter ℂ q,
        ((rieszSum (fun n ↦ ψ n * (Λ n : ℂ)) y + y * logDeriv ψ.entireLFunction 1 -
          if ψ = 1 then (y : ℂ) * Real.log y - y else 0) -
        (rieszSum (fun n ↦ quadraticTwist d ψ n * (Λ n : ℂ)) y +
            y * logDeriv (quadraticTwist d ψ).entireLFunction 1 -
          if quadraticTwist d ψ = 1 then (y : ℂ) * Real.log y - y else 0)) := by
    simp only [htw, ite_false, sub_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Fintype.sum_ite_eq']
    ring
  have key : |(q.totient : ℝ) * (y * primeRemainder d q y)| ≤ S * y ^ max β (1 / 2) := by
    rw [mul_primeRemainder_eq_re_signed_rieszSum, hsplit, Finset.sum_mul]
    refine (abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ ↦ ?_))
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hC₁ ψ y hy) (hC₂ ψ y hy))
  rw [abs_mul, abs_mul, abs_of_pos hφ, abs_of_pos hy₀] at key
  rw [Real.rpow_sub_one hy₀.ne', div_mul_div_comm, le_div_iff₀ (mul_pos hφ hy₀)]
  linarith [show |primeRemainder d q y| * (q.totient * y) =
    q.totient * (y * |primeRemainder d q y|) by ring]

/-- **The signed prime remainder under the Riemann hypothesis at level `q d`.** Let `d` be an odd
prime and `q ≥ 1` prime to `d`. If no Dirichlet L-function modulo `q d` vanishes in `Re s > 1 / 2`,
then there is `C` with `|R_q(y)| ≤ C y ^ (-1 / 2)` for every `y ≥ 1`. The characters modulo `q`
need no hypothesis of their own: raising the level to `q d` keeps their zeros in `Re s > 0`. -/
theorem exists_abs_primeRemainder_le_rpow_neg_one_half {d q : ℕ} [Fact d.Prime] [NeZero q]
    (hd : d ≠ 2) (hc : q.Coprime d)
    (hqd : ∀ χ : DirichletCharacter ℂ (q * d), ZeroFreeRightOf (1 / 2) χ.LFunction) :
    ∃ C : ℝ, ∀ y ≥ 1, |primeRemainder d q y| ≤ C * y ^ (-(1 / 2) : ℝ) := by
  have hψ (ψ : DirichletCharacter ℂ q) : ZeroFreeRightOf (1 / 2) ψ.LFunction :=
    (ψ.zeroFreeRightOf_LFunction_changeLevel_iff (dvd_mul_right q d) (by norm_num)).mp (hqd _)
  obtain ⟨C, hC⟩ := exists_abs_primeRemainder_le_rpow_of_zeroFreeRightOf hd hc hψ fun _ ↦ hqd _
  have hexp : max (1 / 2 : ℝ) (1 / 2) - 1 = -(1 / 2) := by norm_num
  exact ⟨C, fun y hy ↦ by simpa only [hexp] using hC y hy⟩

end TauCeti.OneSidedBound
