/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.NumberTheory.ExplicitBounds.VerifiedZeros.Platt
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel

/-!
# Numerical Landau–Siegel gaps

`TauCeti.HasLandauSiegelGap c Q` bounds the normalized distance `(1 - β) log q` of a real
zero in `(0, 1)` of a nonprincipal quadratic character, uniformly up to conductor `Q`.
It also bounds the distance measured with the logarithm of any ambient modulus. This lets
a conductor bound rule out the possible exception in a zero-free region stated for all
characters of a given modulus.

The gap excludes an **open** interval. The computation of Lu, Zaman and Zhao excludes
its lower endpoint too. For the finite family of characters in their range, continuity
makes this equivalent to a uniform gap strictly larger than `1 / 5`. The computation itself
remains a hypothesis, `TauCeti.LuZamanZhaoRecord`.

## References

* R. F. Lu, A. Zaman and H. Zhao, *Numerical computations concerning Landau-Siegel zeros*
  (2026), Theorem 1.1.
* K. S. McCurley, *Explicit zero-free regions for Dirichlet L-functions* (1984), Theorem 1.
* J. Thorner and A. Zaman, *An explicit version of Bombieri's log-free density estimate
  and Sárközy's theorem for shifted primes* (2024), Lemma 2.3.
-/

public section

open DirichletCharacter Filter Set
open scoped Topology

namespace TauCeti

/-- Every real zero `β ∈ (0, 1)` of a primitive nonprincipal quadratic character of
conductor `q ≤ Q` satisfies `c ≤ (1 - β) log q`. Nonprincipality forces `3 ≤ q`.
The cap `Q = ⊤` allows all conductors. -/
def HasLandauSiegelGap (c : ℝ) (Q : ℕ∞) : Prop :=
  ∀ (q : ℕ) [NeZero q], (q : ℕ∞) ≤ Q → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ β : ℝ, β ∈ Ioo 0 1 →
      χ.LFunction β = 0 → c ≤ (1 - β) * Real.log q

theorem hasLandauSiegelGap_def (c : ℝ) (Q : ℕ∞) :
    HasLandauSiegelGap c Q =
      (∀ (q : ℕ) [NeZero q], (q : ℕ∞) ≤ Q → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ β : ℝ, β ∈ Ioo 0 1 →
          χ.LFunction β = 0 → c ≤ (1 - β) * Real.log q) :=
  (rfl)

variable {c c' : ℝ} {Q Q' : ℕ∞}

/-- A gap persists on decreasing the width or the conductor cap. -/
theorem HasLandauSiegelGap.mono (h : HasLandauSiegelGap c Q) (hc : c' ≤ c) (hQ : Q' ≤ Q) :
    HasLandauSiegelGap c' Q' :=
  fun q _ hq χ hp hχ hn β hβ hz ↦ hc.trans (h q (hq.trans hQ) χ hp hχ hn β hβ hz)

/-- Any nonpositive width works for every cap. -/
theorem hasLandauSiegelGap_of_nonpos (hc : c ≤ 0) : HasLandauSiegelGap c Q :=
  fun _ _ _ _ _ _ hn _ hβ _ ↦ hc.trans <| mul_nonneg (sub_nonneg.mpr hβ.2.le)
    (zero_le_one.trans (one_lt_log_level_of_ne_one hn).le)

/-- Platt's two records exclude all real zeros in the strip up to conductor `400000`,
so the width can be arbitrary in that range. -/
theorem hasLandauSiegelGap_of_platt (hP : PlattRecord) (hC : PlattCentralRecord)
    (hQ : Q ≤ 400000) : HasLandauSiegelGap c Q := by
  intro q _ hq χ hp _ _ β hβ hz
  have hq' : q ≤ 400000 := by exact_mod_cast hq.trans hQ
  exact (LFunction_ne_zero_of_platt hP hC hq' χ hp β hβ.1 hβ.2 hz).elim

/-- An absolute positive gap exists unconditionally when no numerical width is prescribed. -/
theorem exists_pos_hasLandauSiegelGap : ∃ c : ℝ, 0 < c ∧ HasLandauSiegelGap c ⊤ := by
  obtain ⟨c, hc, h⟩ := landau_siegel_exclusion
  exact ⟨c, hc, fun q _ _ χ hp hχ hn β _ ↦ h q χ hp hχ hn β⟩

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {β : ℝ}

/-- At an imprimitive character the gap still holds with the logarithm of the
conductor, even if the ambient modulus exceeds the cap. -/
theorem HasLandauSiegelGap.le_one_sub_mul_log_conductor (h : HasLandauSiegelGap c Q)
    (hq : (χ.conductor : ℕ∞) ≤ Q) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hβ : 0 < β) (hz : χ.LFunction β = 0) :
    c ≤ (1 - β) * Real.log χ.conductor := by
  have hn' := (primitiveCharacter_eq_one_iff χ).not.mpr hn
  exact h χ.conductor hq χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    hχ.primitiveCharacter hn' β ⟨hβ, χ.re_lt_one_of_LFunction_eq_zero (.inr hn) hz⟩
    ((χ.LFunction_primitiveCharacter_eq_zero_iff hβ (.inl hn')).mpr hz)

/-- Measuring the gap with the larger modulus preserves the lower bound. -/
theorem HasLandauSiegelGap.le_one_sub_mul_log (h : HasLandauSiegelGap c Q)
    (hq : (χ.conductor : ℕ∞) ≤ Q) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hβ : 0 < β) (hz : χ.LFunction β = 0) :
    c ≤ (1 - β) * Real.log q := by
  have h₁ : β < 1 := χ.re_lt_one_of_LFunction_eq_zero (.inr hn) hz
  exact (h.le_one_sub_mul_log_conductor hq hχ hn hβ hz).trans <|
    mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _))
      (Nat.cast_le.mpr χ.conductor_le_level)) (sub_nonneg.mpr h₁.le)

/-- Nonvanishing in the open window measured at the ambient modulus. -/
theorem HasLandauSiegelGap.LFunction_ne_zero (h : HasLandauSiegelGap c Q)
    (hq : (χ.conductor : ℕ∞) ≤ Q) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hβ : 0 < β) (hcut : 1 - c / Real.log q < β) : χ.LFunction β ≠ 0 := by
  rw [sub_lt_comm, lt_div_iff₀ (zero_lt_one.trans (one_lt_log_level_of_ne_one hn))] at hcut
  exact fun hz ↦ hcut.not_ge (h.le_one_sub_mul_log hq hχ hn hβ hz)

/-- The equivalent zero-free interval for primitive characters. The lower endpoint
is open because the inequality defining the gap allows equality. -/
theorem hasLandauSiegelGap_iff_LFunction_ne_zero :
    HasLandauSiegelGap c Q ↔
      ∀ (q : ℕ) [NeZero q], (q : ℕ∞) ≤ Q → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ σ : ℝ, σ ∈ Ioo 0 1 →
          1 - c / Real.log q < σ → χ.LFunction σ ≠ 0 := by
  constructor
  · intro h q _ hq χ _ hχ hn σ hσ hcut
    exact h.LFunction_ne_zero ((ENat.natCast_le_natCast.mpr χ.conductor_le_level).trans hq)
      hχ hn hσ.1 hcut
  · intro h q _ hq χ hp hχ hn β hβ hz
    rw [← div_le_iff₀ (zero_lt_one.trans (one_lt_log_level_of_ne_one hn)), le_sub_comm]
    exact le_of_not_gt fun hcut ↦ h q hq χ hp hχ hn β hβ hcut hz

/-- A gap is equivalent to the absence of positive exceptional pairs at that width,
even when the characters are allowed to be imprimitive. -/
theorem hasLandauSiegelGap_iff_not_isExceptionalPair :
    HasLandauSiegelGap c Q ↔
      ∀ (q : ℕ) [NeZero q], (q : ℕ∞) ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (β : ℝ),
        0 < β → ¬ χ.IsExceptionalPair c β := by
  constructor
  · intro h q _ hq χ β hβ hp
    exact h.LFunction_ne_zero ((ENat.natCast_le_natCast.mpr χ.conductor_le_level).trans hq)
      (MulChar.isQuadratic_iff_sq_eq_one.mpr hp.sq_eq_one) hp.ne_one hβ hp.cutoff_lt
      hp.LFunction_eq_zero
  · rw [hasLandauSiegelGap_iff_LFunction_ne_zero]
    exact fun h q _ hq χ _ hχ hn β hβ hcut hz ↦
      h q hq χ β hβ.1 ⟨hn, MulChar.isQuadratic_iff_sq_eq_one.mp hχ, hcut, hz⟩

/-- The closed window of any narrower width below `log q` also contains no zero.
The restriction on the width keeps the window away from possible trivial zeros. -/
theorem HasLandauSiegelGap.LFunction_ne_zero_of_le (h : HasLandauSiegelGap c Q)
    (hq : (χ.conductor : ℕ∞) ≤ Q) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hc : c' < c) (hc' : c' < Real.log q) (hβ : 1 - c' / Real.log q ≤ β) :
    χ.LFunction β ≠ 0 := by
  have hlog := zero_lt_one.trans (one_lt_log_level_of_ne_one hn)
  exact h.LFunction_ne_zero hq hχ hn
    ((sub_pos.mpr ((div_lt_one hlog).mpr hc')).trans_le hβ)
    ((sub_lt_sub_left (div_lt_div_of_pos_right hc hlog) 1).trans_le hβ)

/-- A gap wider than `1 / 9.645908801` excludes the possible real quadratic exception
in McCurley's closed region, including for imprimitive characters. -/
theorem HasLandauSiegelGap.LFunction_ne_zero_in_mcCurley_region (h : HasLandauSiegelGap c Q)
    (hc : 1 / 9.645908801 < c) (hq : (χ.conductor : ℕ∞) ≤ Q)
    (hχ : χ.IsQuadratic) (hn : χ ≠ 1) (hβ : 1 - 1 / (9.645908801 * Real.log q) ≤ β) :
    χ.LFunction β ≠ 0 := by
  rw [← div_div] at hβ
  exact h.LFunction_ne_zero_of_le hq hχ hn hc
    (lt_trans (by norm_num) (one_lt_log_level_of_ne_one hn)) hβ

/-! ### Lu, Zaman and Zhao's finite verification -/

/-- Lu, Zaman and Zhao, Theorem 1.1. For every nonprincipal quadratic character
of modulus up to `10¹⁰`, including imprimitive characters, the L-function does not
vanish on the real ray starting at `1 - 1 / (5 log q)`. -/
def LuZamanZhaoRecord : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ 10 ^ 10 → ∀ χ : DirichletCharacter ℂ q,
    χ.IsQuadratic → χ ≠ 1 → ∀ σ : ℝ, 1 - 1 / (5 * Real.log q) ≤ σ → χ.LFunction σ ≠ 0

theorem luZamanZhaoRecord_def :
    LuZamanZhaoRecord =
      (∀ (q : ℕ) [NeZero q], q ≤ 10 ^ 10 → ∀ χ : DirichletCharacter ℂ q,
        χ.IsQuadratic → χ ≠ 1 → ∀ σ : ℝ, 1 - 1 / (5 * Real.log q) ≤ σ → χ.LFunction σ ≠ 0) :=
  (rfl)

/-- Apply the verification at a specified real point, including the boundary. -/
theorem LuZamanZhaoRecord.LFunction_ne_zero (h : LuZamanZhaoRecord)
    (hq : q ≤ 10 ^ 10) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hβ : 1 - 1 / (5 * Real.log q) ≤ β) : χ.LFunction β ≠ 0 :=
  h q hq χ hχ hn β hβ

/-- The record gives a strict gap for every real zero at a covered modulus. -/
theorem LuZamanZhaoRecord.lt_one_sub_mul_log (h : LuZamanZhaoRecord)
    (hq : q ≤ 10 ^ 10) (hχ : χ.IsQuadratic) (hn : χ ≠ 1) (hz : χ.LFunction β = 0) :
    1 / 5 < (1 - β) * Real.log q := by
  rw [← div_lt_iff₀ (zero_lt_one.trans (one_lt_log_level_of_ne_one hn)), div_div, lt_sub_comm]
  exact lt_of_not_ge fun hβ ↦ h.LFunction_ne_zero hq hχ hn hβ hz

/-- All the finitely many boundary values remain nonzero on a common
neighborhood of the normalized width `1 / 5`. -/
private theorem LuZamanZhaoRecord.eventually_ne_zero (h : LuZamanZhaoRecord) :
    ∀ᶠ t : ℝ in 𝓝 (1 / 5 : ℝ), ∀ q ∈ Iic (10 ^ 10 : ℕ), ∀ [NeZero q],
      ∀ χ : DirichletCharacter ℂ q, χ.IsQuadratic → χ ≠ 1 →
        χ.LFunction (↑(1 - t / Real.log q : ℝ)) ≠ 0 := by
  apply (finite_Iic _).eventually_all.mpr
  intro q hq
  apply eventually_all.mpr
  intro inst
  apply eventually_all.mpr
  intro χ
  by_cases hχ : χ.IsQuadratic ∧ χ ≠ 1
  · have hcont : Continuous (fun t : ℝ ↦ χ.LFunction (↑(1 - t / Real.log q : ℝ))) :=
      (differentiable_LFunction hχ.2).continuous.comp (by fun_prop)
    have hne := h.LFunction_ne_zero (β := 1 - (1 / 5) / Real.log q) hq hχ.1 hχ.2 (by rw [div_div])
    exact (hcont.continuousAt.eventually_ne hne).mono fun _ ht _ _ ↦ ht
  · exact Eventually.of_forall fun _ hquad hn ↦ (hχ ⟨hquad, hn⟩).elim

/-- The closed endpoint in Lu, Zaman and Zhao's record is equivalent to a
uniform improvement over `1 / 5` for primitive conductors up to `10¹⁰`. -/
theorem luZamanZhaoRecord_iff_exists_hasLandauSiegelGap :
    LuZamanZhaoRecord ↔ ∃ c : ℝ, 1 / 5 < c ∧ HasLandauSiegelGap c (10 ^ 10) := by
  constructor
  · intro h
    obtain ⟨c, hc, hne⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (mem_nhdsWithin_of_mem_nhds h.eventually_ne_zero)
    refine ⟨c, hc, ?_⟩
    intro q _ hq χ _ hχ hn β _ hz
    have hq' : q ≤ 10 ^ 10 := by exact_mod_cast hq
    have hlt := h.lt_one_sub_mul_log hq' hχ hn hz
    by_contra! hβ
    -- A zero in the improvement interval would occur at one of the moving endpoints.
    have hbound := hne ⟨hlt.le, hβ.le⟩ q hq' χ hχ hn
    rw [mul_div_cancel_right₀ _ (zero_lt_one.trans (one_lt_log_level_of_ne_one hn)).ne',
      sub_sub_cancel] at hbound
    exact hbound hz
  · rintro ⟨c, hc, h⟩ q _ hq χ hχ hn σ hσ
    have hcond : (χ.conductor : ℕ∞) ≤ 10 ^ 10 := by
      exact_mod_cast χ.conductor_le_level.trans hq
    rw [← div_div] at hσ
    exact h.LFunction_ne_zero_of_le hcond hχ hn hc
      (lt_trans (by norm_num) (one_lt_log_level_of_ne_one hn)) hσ

/-- The numerical Landau–Siegel gap through conductor `10¹⁰`, conditional on
Lu, Zaman and Zhao's verification. -/
theorem LuZamanZhaoRecord.hasLandauSiegelGap (h : LuZamanZhaoRecord) :
    HasLandauSiegelGap (1 / 5) (10 ^ 10) := by
  obtain ⟨_, hc, hgap⟩ := luZamanZhaoRecord_iff_exists_hasLandauSiegelGap.mp h
  exact hgap.mono hc.le le_rfl

end TauCeti
