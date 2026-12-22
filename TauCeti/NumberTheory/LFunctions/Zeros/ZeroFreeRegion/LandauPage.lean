/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Principal
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# The Landau–Page inequality for two Dirichlet L-functions

The positivity of the four-character logarithmic derivative at a common level lets us retain
one real zero of each of two L-functions against a single principal pole. In particular, for
distinct primitive quadratic characters, the two real zeros cannot both lie in a window about
`1` of width inversely proportional to the logarithm of the product of their conductors.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Proposition 7.1(i), especially (23).
* `DirichletCharacter.re_add_negLogDerivTaylorCoeff_nonneg` for the four-character positivity
  in the form used here at Taylor index zero.
-/

public section

open DirichletCharacter

namespace TauCeti.LFunctions

private theorem exists_inv_sub_add_inv_sub_le_of_pos_real_zeros :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q},
      χ ≠ ψ → ψ.IsQuadratic → ∀ {β γ σ : ℝ}, 0 < β → 0 < γ →
      0 < meromorphicOrderAt χ.LFunction (β : ℂ) →
      0 < meromorphicOrderAt ψ.LFunction (γ : ℂ) → 1 < σ → σ ≤ 2 →
      (σ - β)⁻¹ + (σ - γ)⁻¹ ≤ (σ - 1)⁻¹ + C * Real.log q := by
  obtain ⟨A, hA, hzero⟩ := TauCeti.exists_neg_re_logDeriv_LFunction_add_sub_inv_le
  obtain ⟨B, hB, hfree⟩ := TauCeti.exists_neg_re_logDeriv_LFunction_le
  obtain ⟨D, hD, hpole⟩ :=
    TauCeti.exists_neg_re_logDeriv_riemannZeta_one_add_le_inv_add_mul
      (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  refine ⟨4 * A + 2 * B + D + 1, by positivity,
    fun {q} _ {χ ψ} hne hψ {β γ σ} hβ hγ hzχ hzψ hσ hσ₂ ↦ ?_⟩
  have hχ₁ := χ.ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal hβ hzχ
  have hψ₁ := ψ.ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal hγ hzψ
  have hinv : ψ⁻¹ = ψ := inv_eq_of_mul_eq_one_left
    (by simpa only [sq] using MulChar.isQuadratic_iff_sq_eq_one.mp hψ)
  have hprod : χ * ψ ≠ 1 := fun h ↦ hne ((mul_eq_one_iff_eq_inv.mp h).trans hinv)
  have hq : (3 : ℝ) ≤ q := by
    exact_mod_cast (χ.three_le_conductor_of_ne_one hχ₁).trans χ.conductor_le_level
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hq
  have hlogq : Real.log ((q : ℝ) * 3) ≤ 2 * Real.log q := by
    rw [Real.log_mul (by positivity) (by norm_num)]
    linarith
  have hχzero := ((χ.meromorphicOrderAt_LFunction_pos_iff).mp hzχ).1
  have hψzero := ((ψ.meromorphicOrderAt_LFunction_pos_iff).mp hzψ).1
  have h₁ := hzero χ hχ₁ hσ.le hχzero
  have h₂ := hzero ψ hψ₁ hσ.le hψzero
  have h₃ := hfree (χ * ψ) hprod (s := (σ : ℂ)) (by simpa using hσ.le)
  have h₀ := hpole (η := σ - 1) (by linarith) (by linarith) hlog
  have hprincipal := (Complex.abs_re_le_norm _).trans
    (TauCeti.norm_logDeriv_LFunctionTrivChar_sub_logDeriv_riemannZeta_le (N := q)
      (s := (σ : ℂ)) (by simpa using hσ.le))
  have hpos := χ.re_add_negLogDerivTaylorCoeff_nonneg ψ
    (fun a ↦ by rcases hψ a with h | h | h <;> simp [h])
    (s := (σ : ℂ)) (by simpa using hσ) 0
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul, add_zero,
    abs_zero, zero_add] at h₁ h₂ h₃
  simp only [Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel] at h₀
  simp only [Complex.sub_re, LFunctionTrivChar] at hprincipal
  simp only [negLogDerivTaylorCoeff_zero, Complex.ofReal_re, Complex.add_re, Complex.neg_re] at hpos
  linarith [(abs_le.mp hprincipal).1, mul_le_mul_of_nonneg_left hlogq hA.le,
    mul_le_mul_of_nonneg_left hlogq hB.le]

/-- At a common level `q`, the reciprocals of the distances from `σ > 1` to two real zeros,
one from each of two distinct characters, sum to at most the reciprocal of the distance to
`1` plus `C log q` for an absolute `C`. Only the second character needs to be quadratic. -/
theorem exists_inv_sub_add_inv_sub_le_of_real_zeros :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q},
      χ ≠ ψ → ψ.IsQuadratic → ∀ {β γ σ : ℝ},
      0 < meromorphicOrderAt χ.LFunction (β : ℂ) →
      0 < meromorphicOrderAt ψ.LFunction (γ : ℂ) → 1 < σ →
      (σ - β)⁻¹ + (σ - γ)⁻¹ ≤ (σ - 1)⁻¹ + C * Real.log q := by
  obtain ⟨C, hC, hlocal⟩ := exists_inv_sub_add_inv_sub_le_of_pos_real_zeros
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max C (2 / Real.log 2), hC.trans_le (le_max_left _ _),
    fun {q} _ {χ ψ} hne hψ {β γ σ} hzβ hzγ hσ ↦ ?_⟩
  have hq : 2 ≤ q := by
    by_contra! h
    have hq₁ : q = 1 := by have := NeZero.ne q; omega
    subst q
    exact hne (Subsingleton.elim _ _)
  have hlog : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have herror : 2 ≤ max C (2 / Real.log 2) * Real.log q := by
    calc 2 = (2 / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
         _ ≤ _ := mul_le_mul (le_max_right _ _) hlog hlog₂.le (by positivity)
  have hlt {u : ℝ} {η : DirichletCharacter ℂ q}
      (hz : 0 < meromorphicOrderAt η.LFunction (u : ℂ)) : u < 1 := by
    obtain ⟨hz', hp⟩ := (η.meromorphicOrderAt_LFunction_pos_iff).mp hz
    simpa using η.re_lt_one_of_LFunction_eq_zero hp hz'
  have hinv {u : ℝ} (hu : u < 1) : (σ - u)⁻¹ ≤ (σ - 1)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hsmall {u : ℝ} (hu : u ≤ 0 ∨ 2 < σ ∧ u < 1) : (σ - u)⁻¹ ≤ 1 := by
    rw [← inv_one]
    exact inv_anti₀ zero_lt_one (by rcases hu with h | ⟨h, h'⟩ <;> linarith)
  by_cases hσ₂ : σ ≤ 2
  · by_cases hβ : 0 < β
    · by_cases hγ : 0 < γ
      · exact (hlocal hne hψ hβ hγ hzβ hzγ hσ hσ₂).trans
          (by gcongr; exact le_max_left _ _)
      · linarith [hinv (hlt hzβ), hsmall (.inl (le_of_not_gt hγ) : γ ≤ 0 ∨ _)]
    · linarith [hinv (hlt hzγ), hsmall (.inl (le_of_not_gt hβ) : β ≤ 0 ∨ _)]
  · linarith [hsmall (.inr ⟨lt_of_not_ge hσ₂, hlt hzβ⟩),
      hsmall (.inr ⟨lt_of_not_ge hσ₂, hlt hzγ⟩), inv_pos.mpr (sub_pos.mpr hσ)]

-- At the Landau–Page test point `1 + t`, two zeros this close would each contribute
-- at least `4 / (5 * t)`, more in total than the pole `1 / t` and the allowed error.
private theorem landauPage_contradiction {t β γ E : ℝ} (ht : 0 < t)
    (hβ : 1 - t / 4 ≤ β) (hγ : 1 - t / 4 ≤ γ) (hβ₁ : β < 1) (hγ₁ : γ < 1)
    (hE : E * t ≤ 1 / 4)
    (hsum : (1 + t - β)⁻¹ + (1 + t - γ)⁻¹ ≤ t⁻¹ + E) : False := by
  have hinvχ : (5 * t / 4)⁻¹ ≤ (1 + t - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hinvψ : (5 * t / 4)⁻¹ ≤ (1 + t - γ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hscale : (5 * t / 4)⁻¹ = 4 / 5 * t⁻¹ := by field_simp
  rw [hscale] at hinvχ hinvψ
  have hupper := (le_div_iff₀ ht).mpr hE
  rw [div_eq_mul_inv] at hupper
  linarith [inv_pos.mpr ht]

/-- At a common modulus `q`, two distinct Dirichlet characters, the second quadratic, cannot
both have real zeros at or above `1 - c / log q` for one absolute `c > 0`. The characters need
not be primitive. -/
theorem exists_min_lt_one_sub_div_log_level_of_real_zeros :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}, χ ≠ ψ →
      ψ.IsQuadratic → ∀ {β γ : ℝ},
      0 < meromorphicOrderAt χ.LFunction (β : ℂ) →
      0 < meromorphicOrderAt ψ.LFunction (γ : ℂ) →
      min β γ < 1 - c / Real.log q := by
  obtain ⟨C, hC, hbound⟩ := exists_inv_sub_add_inv_sub_le_of_real_zeros
  let a : ℝ := 1 / (4 * (C + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a / 4, by positivity, fun {q} _ {χ ψ} hne hψ {β γ} hzχ hzψ ↦ ?_⟩
  have hq : 1 < q := by
    by_contra! h
    have he : q = 1 := Nat.le_antisymm h (NeZero.pos q)
    subst q
    exact hne (Subsingleton.elim _ _)
  let L := Real.log (q : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hq)
  let t := a / L
  have ht : 0 < t := div_pos ha hL
  by_contra! h
  have hs : a / 4 / Real.log q = t / 4 := by dsimp [t, L]; ring
  rw [hs, le_min_iff] at h
  obtain ⟨hβ, hγ⟩ := h
  have hsum := hbound hne hψ hzχ hzψ (σ := 1 + t) (by linarith)
  obtain ⟨hzβ, hpβ⟩ := (χ.meromorphicOrderAt_LFunction_pos_iff).mp hzχ
  obtain ⟨hzγ, hpγ⟩ := (ψ.meromorphicOrderAt_LFunction_pos_iff).mp hzψ
  rw [add_sub_cancel_left] at hsum
  refine landauPage_contradiction ht hβ hγ
    (by simpa using χ.re_lt_one_of_LFunction_eq_zero hpβ hzβ)
    (by simpa using ψ.re_lt_one_of_LFunction_eq_zero hpγ hzγ) ?_ hsum
  have hta : t * L = a := div_mul_cancel₀ a hL.ne'
  have ha' : a * (4 * (C + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  calc C * L * t = C * a := by rw [← hta]; ring
       _ ≤ 1 / 4 := by nlinarith

/-- **Landau–Page two-real-zero inequality.** Two distinct primitive characters, the second
quadratic, cannot both have real zeros at or above `1 - c / log (q₁ q₂)`, for one absolute
`c > 0`. Here `q₁` and `q₂` are their conductors, and a pole is not counted as a zero. -/
theorem exists_min_lt_one_sub_div_log_of_real_zeros :
    ∃ c : ℝ, 0 < c ∧ ∀ {χ ψ : PrimitiveDirichletCharacter}, χ ≠ ψ →
      ψ.character.IsQuadratic → ∀ {β γ : ℝ},
      0 < meromorphicOrderAt χ.character.LFunction (β : ℂ) →
      0 < meromorphicOrderAt ψ.character.LFunction (γ : ℂ) →
      min β γ < 1 - c / Real.log ((χ.level : ℝ) * (ψ.level : ℝ)) := by
  obtain ⟨c₀, hc₀, hlevel⟩ := exists_min_lt_one_sub_div_log_level_of_real_zeros
  let c := min c₀ (Real.log 2 / 2)
  refine ⟨c, lt_min hc₀ (by positivity), fun {χ ψ} hne hψ {β γ} hzχ hzψ ↦ ?_⟩
  let q : ℕ := (χ.level : ℕ) * (ψ.level : ℕ)
  have : NeZero q := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let dχ : (χ.level : ℕ) ∣ q := dvd_mul_right _ _
  let dψ : (ψ.level : ℕ) ∣ q := dvd_mul_left _ _
  have hlifts : changeLevel dχ χ.character ≠ changeLevel dψ ψ.character :=
    fun he ↦ hne (PrimitiveDirichletCharacter.eq_of_changeLevel_eq dχ dψ he)
  have hq : 2 ≤ q := by
    by_contra! h
    have he : q = 1 := by have := NeZero.ne q; omega
    have : Subsingleton (DirichletCharacter ℂ q) := he ▸ inferInstanceAs
      (Subsingleton (DirichletCharacter ℂ 1))
    exact hlifts (Subsingleton.elim _ _)
  have hlog₂ : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlog : 0 < Real.log (q : ℝ) := (Real.log_pos (by norm_num)).trans_le hlog₂
  have hc : c / Real.log (q : ℝ) ≤ 1 / 2 := (div_le_iff₀ hlog).mpr (by
    linarith [min_le_right c₀ (Real.log 2 / 2)])
  have hcast : Real.log ((χ.level : ℝ) * (ψ.level : ℝ)) = Real.log (q : ℝ) := by simp [q]
  rw [hcast]
  by_contra! h
  rw [le_min_iff] at h
  have hβ : 0 < β := by linarith [h.1]
  have hγ : 0 < γ := by linarith [h.2]
  have hχz : 0 < meromorphicOrderAt (changeLevel dχ χ.character).LFunction (β : ℂ) := by
    rwa [χ.character.meromorphicOrderAt_LFunction_changeLevel dχ (by simpa using hβ.ne')]
  have hψz : 0 < meromorphicOrderAt (changeLevel dψ ψ.character).LFunction (γ : ℂ) := by
    rwa [ψ.character.meromorphicOrderAt_LFunction_changeLevel dψ (by simpa using hγ.ne')]
  have hwidth : c / Real.log (q : ℝ) ≤ c₀ / Real.log (q : ℝ) :=
    div_le_div_of_nonneg_right (min_le_left _ _) hlog.le
  have hmin : 1 - c₀ / Real.log (q : ℝ) ≤ min β γ :=
    (sub_le_sub_left hwidth 1).trans (le_min h.1 h.2)
  exact (not_lt_of_ge hmin) (hlevel hlifts (hψ.changeLevel dψ) hχz hψz)

end TauCeti.LFunctions
