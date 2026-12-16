/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Rademacher type from power growth on the unit ball

A dimension bound `R₂(x) ≤ C n^γ` for unit-ball vectors implies type `s` whenever
`1 < s` and `s γ < 1`. The type constant is independent of the number of vectors.
No completeness assumption is needed.

Decomposing a family of unit `ℓ^s` norm into dyadic norm bands bounds the size of
band `k` by `2 ^ ((k + 1) s)`. Its Rademacher second moment is therefore at most
`C 2 ^ (s γ) (2 ^ (s γ - 1)) ^ k`. The geometric series converges precisely when
`s γ < 1`. This converts an improvement of the unit-ball growth exponent below one
into nontrivial Rademacher type.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public noncomputable section

open Finset
open scoped ENNReal NNReal

namespace TauCeti

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C γ s : ℝ}

private theorem powerGrowth_scaled
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) {a : ℝ}
    (ha : 0 < a) (hx : ∀ i, ‖x i‖ ≤ a) :
    rademacherSecondMoment x ≤ C * (Fintype.card ι : ℝ) ^ γ * a := by
  let e := Fintype.equivFin ι
  have ht := h (Fintype.card ι) (fun i ↦ a⁻¹ • x (e.symm i)) (fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (inv_mul_le_iff₀ ha).mpr (by simpa using hx (e.symm i)))
  rw [← Function.comp_def (fun i ↦ a⁻¹ • x i) e.symm,
    rademacherSecondMoment_comp_equiv, rademacherSecondMoment_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at ht
  exact (inv_mul_le_iff₀ ha).mp ht |>.trans_eq (by ring)

private theorem powerGrowth_band_le
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hs : 0 < s)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E)
    (hx : ∑ i, ‖x i‖ ^ s ≤ 1) (t : Finset ι) (k : ℕ)
    (hlo : ∀ i ∈ t, (1 / 2 : ℝ) ^ (k + 1) < ‖x i‖)
    (hhi : ∀ i ∈ t, ‖x i‖ ≤ (1 / 2 : ℝ) ^ k) :
    rademacherSecondMoment (fun i : t ↦ x i) ≤
      C * (1 / 2 : ℝ) ^ (-s * γ) * ((1 / 2 : ℝ) ^ (1 - s * γ)) ^ k := by
  have hcard : (t.card : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ s ≤ 1 := by
    calc
      _ = ∑ _i ∈ t, ((1 / 2 : ℝ) ^ (k + 1)) ^ s := by simp
      _ ≤ ∑ i ∈ t, ‖x i‖ ^ s := sum_le_sum fun i hi ↦
        Real.rpow_le_rpow (by positivity) (hlo i hi).le hs.le
      _ ≤ ∑ i, ‖x i‖ ^ s := sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
      _ ≤ 1 := hx
  have hcard' : (t.card : ℝ) ^ γ ≤ (1 / 2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * s * γ) := by
    have hb : (t.card : ℝ) ≤ (((1 / 2 : ℝ) ^ (k + 1)) ^ s)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using hcard)
    refine (Real.rpow_le_rpow (Nat.cast_nonneg t.card) hb hγ).trans_eq ?_
    rw [← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    congr 1
    ring
  calc
    _ ≤ C * (t.card : ℝ) ^ γ * (1 / 2 : ℝ) ^ k := by
      simpa only [Fintype.card_coe] using powerGrowth_scaled h (fun i : t ↦ x i)
        (by positivity : 0 < (1 / 2 : ℝ) ^ k) (fun i ↦ hhi i i.property)
    _ ≤ C * (1 / 2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * s * γ) * (1 / 2 : ℝ) ^ k := by
      gcongr
    _ = _ := by
      simp only [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_natCast, mul_assoc,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 / 2)]
      congr 2
      push_cast
      ring

private theorem powerGrowth_sum_bands
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hs : 0 < s) (hγs : s * γ < 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E)
    (hx : ∑ i, ‖x i‖ ^ s ≤ 1) (κ : ι → ℕ)
    (hκ : ∀ i, x i ≠ 0 →
      (1 / 2 : ℝ) ^ (κ i + 1) < ‖x i‖ ∧ ‖x i‖ ≤ (1 / 2 : ℝ) ^ κ i) :
    rademacherSecondMoment x ≤
      C * (1 / 2 : ℝ) ^ (-s * γ) / (1 - (1 / 2 : ℝ) ^ (1 - s * γ)) := by
  classical
  let N := univ.sup κ + 1
  let t (k : ℕ) := univ.filter (fun i ↦ x i ≠ 0 ∧ κ i = k)
  let y (k : ℕ) (i : ι) := if i ∈ t k then x i else 0
  have hy : ∑ k ∈ range N, y k = x := by
    ext i
    by_cases hi : x i = 0
    · simp [y, hi]
    · have hκN : κ i ∈ range N := mem_range.mpr
        ((le_sup (f := κ) (mem_univ i)).trans_lt (Nat.lt_succ_self _))
      simp [y, t, hi, eq_comm, hκN]
  have hblock (k : ℕ) : rademacherMoment 2 (y k) ≤
      C * (1 / 2 : ℝ) ^ (-s * γ) * ((1 / 2 : ℝ) ^ (1 - s * γ)) ^ k := by
    rw [rademacherMoment_ite_mem, rademacherMoment_two]
    apply powerGrowth_band_le h hC hγ hs x hx (t k) k
    · intro i hi
      obtain ⟨hi0, hik⟩ := (mem_filter.mp hi).2
      simpa only [hik] using (hκ i hi0).1
    · intro i hi
      obtain ⟨hi0, hik⟩ := (mem_filter.mp hi).2
      simpa only [hik] using (hκ i hi0).2
  have hr : (1 / 2 : ℝ) ^ (1 - s * γ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hγs)
  calc
    _ = rademacherMoment 2 (∑ k ∈ range N, y k) := by rw [hy, rademacherMoment_two]
    _ ≤ ∑ k ∈ range N, rademacherMoment 2 (y k) :=
      le_sum_of_subadditive (rademacherMoment 2) (by simp [rademacherMoment_zero])
        (rademacherMoment_add_le (by norm_num)) _ _
    _ ≤ ∑ k ∈ range N, C * (1 / 2 : ℝ) ^ (-s * γ) *
        ((1 / 2 : ℝ) ^ (1 - s * γ)) ^ k := sum_le_sum fun k _ ↦ hblock k
    _ = C * (1 / 2 : ℝ) ^ (-s * γ) *
        ∑ k ∈ range N, ((1 / 2 : ℝ) ^ (1 - s * γ)) ^ k := by rw [mul_sum]
    _ ≤ _ := by
      have hg := geom_sum_Ico_le_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - s * γ)) hr
        (m := 0) (n := N)
      simp only [pow_zero, Nat.Ico_zero_eq_range] at hg
      simpa only [div_eq_mul_inv, mul_one, one_mul, mul_assoc] using mul_le_mul_of_nonneg_left hg
        (mul_nonneg hC (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (-s * γ)))

private theorem powerGrowth_unit_ball
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ)
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hs : 1 < s) (hγs : s * γ < 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E)
    (hx : ‖WithLp.toLp (.ofReal s) x‖ ≤ 1) :
    rademacherSecondMoment x ≤
      C * (1 / 2 : ℝ) ^ (-s * γ) / (1 - (1 / 2 : ℝ) ^ (1 - s * γ)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsp : 0 < (ENNReal.ofReal s).toReal := by simpa only [ENNReal.toReal_ofReal hs0.le] using hs0
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using hs.le⟩
  have hxsum : ∑ i, ‖x i‖ ^ s ≤ 1 := by
    have hb := Real.rpow_le_rpow (norm_nonneg _) hx hs0.le
    have heq := PiLp.norm_rpow_eq_sum hsp (WithLp.toLp (.ofReal s) x)
    simp only [ENNReal.toReal_ofReal hs0.le] at heq
    simpa only [heq, Real.one_rpow] using hb
  have hex (i : ι) : ∃ k : ℕ, x i ≠ 0 →
      (1 / 2 : ℝ) ^ (k + 1) < ‖x i‖ ∧ ‖x i‖ ≤ (1 / 2 : ℝ) ^ k := by
    by_cases hi : x i = 0
    · exact ⟨0, fun h ↦ False.elim (h hi)⟩
    · obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.mpr hi)
        ((PiLp.norm_apply_le (WithLp.toLp (.ofReal s) x) i).trans hx)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      exact ⟨k, fun _ ↦ hk⟩
  choose κ hκ using hex
  exact powerGrowth_sum_bands h hC hγ hs0 hγs x hxsum κ hκ

private theorem powerGrowth_type (hγ : 0 ≤ γ) (hs : 1 < s) (hγs : s * γ < 1)
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ) :
    ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  have hC : 0 ≤ C := by
    have ht := h 1 0 (by simp)
    simpa only [rademacherSecondMoment_zero, Nat.cast_one, Real.one_rpow, mul_one] using ht
  have hr : (1 / 2 : ℝ) ^ (1 - s * γ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hγs)
  let T : ℝ≥0 := ⟨C * (1 / 2 : ℝ) ^ (-s * γ) / (1 - (1 / 2 : ℝ) ^ (1 - s * γ)),
    div_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) (sub_pos.mpr hr).le⟩
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using hs.le⟩
  refine ⟨T, hasType_iff.mpr ?_⟩
  intro n x
  let a := ‖WithLp.toLp (.ofReal s) x‖
  by_cases ha : a = 0
  · have hx : x = 0 := by
      ext i
      exact norm_eq_zero.mp (le_antisymm
        ((PiLp.norm_apply_le (WithLp.toLp (.ofReal s) x) i).trans_eq ha) (norm_nonneg _))
    simp [hx, rademacherSecondMoment_zero]
  have ha0 : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  have ht := powerGrowth_unit_ball h hC hγ hs hγs (fun i ↦ a⁻¹ • x i) (by
    rw [← Pi.smul_def, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha0.le), inv_mul_cancel₀ ha])
  rw [rademacherSecondMoment_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha0.le)] at ht
  exact ((inv_mul_le_iff₀ ha0).mp ht).trans_eq (mul_comm a (T : ℝ))

end Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {C γ s : ℝ}

/-- A power-growth bound for Rademacher sums of unit-ball vectors gives type `s` whenever
`1 < s` and `s γ < 1`. The resulting constant is uniform over all finite families.
The space need not be complete or separated. -/
theorem exists_hasType_of_power_growth (hγ : 0 ≤ γ) (hs : 1 < s) (hγs : s * γ < 1)
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ) :
    ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  have hquot (n : ℕ) (z : Fin n → SeparationQuotient E) (hz : ∀ i, ‖z i‖ ≤ 1) :
      rademacherSecondMoment z ≤ C * (n : ℝ) ^ γ := by
    choose x hx using fun i ↦ SeparationQuotient.surjective_mk (z i)
    have heq : z = fun i ↦ SeparationQuotient.mk (x i) := funext fun i ↦ (hx i).symm
    rw [heq, rademacherSecondMoment_comp_separationQuotient]
    exact h n x (fun i ↦ by
      rw [← SeparationQuotient.norm_mk, hx i]
      exact hz i)
  obtain ⟨T, hT⟩ := powerGrowth_type hγ hs hγs hquot
  refine ⟨T, hasType_iff.mpr fun n x ↦ ?_⟩
  have ht := hT.rademacherSecondMoment_le (fun i ↦ SeparationQuotient.mk (x i))
  rwa [rademacherSecondMoment_comp_separationQuotient,
    PiLp.norm_toLp_comp_separationQuotient] at ht

/-- Unit-ball Rademacher sums growing with an exponent strictly below one force
Rademacher type strictly above one, with type exponent at most two. This includes
zero-seminorm spaces and does not assume completeness. -/
theorem exists_nontrivialType_of_power_growth (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  have hden : 0 < 1 + γ := by positivity
  have hs : 1 < 2 / (1 + γ) := (lt_div_iff₀ hden).mpr (by linarith)
  have hs2 : 2 / (1 + γ) ≤ 2 := (div_le_iff₀ hden).mpr (by nlinarith)
  have hγs : 2 / (1 + γ) * γ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    linarith
  exact ⟨_, hs, hs2, exists_hasType_of_power_growth hγ hs hγs h⟩

end TauCeti
