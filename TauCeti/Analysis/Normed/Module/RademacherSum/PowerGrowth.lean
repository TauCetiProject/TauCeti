/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Rademacher type and cotype from power growth

A dimension bound `R₂(x) ≤ C n^γ` for unit-ball vectors implies type `s` whenever
`0 ≤ γ`, `1 < s` and `s γ < 1`. The type constant is independent of the number of vectors.
No completeness assumption is needed.

Decomposing a family of unit `ℓ^s` norm into dyadic norm bands bounds the size of
band `k` by `2 ^ ((k + 1) s)`. Its Rademacher second moment is therefore at most
`C 2 ^ (s γ) (2 ^ (s γ - 1)) ^ k`. The geometric series converges precisely when
`s γ < 1`. This converts an improvement of the unit-ball growth exponent below one
into nontrivial Rademacher type when `0 ≤ γ`.

Dually, a bound `‖x‖₂ ≤ C n ^ (1 / 2 - δ) R₂(x)` for families of `n` vectors, with `0 < δ`,
implies cotype `q` whenever `1 < q δ`. In a family with `R₂(x) ≤ 1`, every vector has norm at
most one. The vectors with norm in `(2 ^ -(k + 1), 2 ^ -k]` form a subfamily of Rademacher
second moment at most one, so the bound limits their number to `(2 C 2 ^ k) ^ (1 / δ)`.
Their `q`-th powers therefore sum to a geometric term with ratio `2 ^ (1 / δ - q) < 1`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8 and §7.3, Theorems 7.3.19–7.3.20.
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
  · have hx : x = 0 := (WithLp.toLp_eq_zero _).mp (norm_eq_zero.mp ha)
    simp [hx, rademacherSecondMoment_zero]
  have ha0 : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  have ht := powerGrowth_unit_ball h hC hγ hs hγs (fun i ↦ a⁻¹ • x i) (by
    rw [← Pi.smul_def, WithLp.toLp_smul]
    exact norm_inv_norm_smul_le_one (WithLp.toLp (.ofReal s) x))
  rw [rademacherSecondMoment_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha0.le)] at ht
  exact ((inv_mul_le_iff₀ ha0).mp ht).trans_eq (mul_comm a (T : ℝ))

end Normed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {C γ s : ℝ}

/-- A power-growth bound for Rademacher sums of unit-ball vectors gives type `s` whenever
`0 ≤ γ`, `1 < s` and `s γ < 1`. The resulting constant is uniform over all finite families.
The space need not be complete or separated. -/
theorem exists_hasType_of_power_growth (hγ : 0 ≤ γ) (hs : 1 < s) (hγs : s * γ < 1)
    (h : ∀ (n : ℕ) (x : Fin n → E), (∀ i, ‖x i‖ ≤ 1) →
      rademacherSecondMoment x ≤ C * (n : ℝ) ^ γ) :
    ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  have hquot (n : ℕ) (z : Fin n → SeparationQuotient E) (hz : ∀ i, ‖z i‖ ≤ 1) :
      rademacherSecondMoment z ≤ C * (n : ℝ) ^ γ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk.comp_left z
    simp only [Function.comp_def, SeparationQuotient.norm_mk] at hz ⊢
    rw [rademacherSecondMoment_comp_separationQuotient]
    exact h n x hz
  obtain ⟨T, hT⟩ := powerGrowth_type hγ hs hγs hquot
  refine ⟨T, hasType_iff.mpr fun n x ↦ ?_⟩
  have ht := hT.rademacherSecondMoment_le (fun i ↦ SeparationQuotient.mk (x i))
  rwa [rademacherSecondMoment_comp_separationQuotient,
    PiLp.norm_toLp_comp_separationQuotient] at ht

/-- Unit-ball Rademacher sums growing with an exponent `0 ≤ γ < 1` force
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

/-! ### Cotype from power growth -/

section Cotype

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C δ q : ℝ}

omit [NormedSpace ℝ E] in
private theorem cotypeGrowth_fintype
    (h : ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 2 x‖ ≤ C * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    ‖WithLp.toLp 2 x‖ ≤ C * (Fintype.card ι : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x := by
  have hx := h _ (x ∘ (Fintype.equivFin ι).symm)
  rwa [rademacherSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] at hx

/-- A band of vectors with norms above `2 ^ -(k + 1)` in a family of Rademacher second moment
at most one has at most `(2 C) ^ δ⁻¹ (2 ^ δ⁻¹) ^ k` members. -/
private theorem cotypeGrowth_card_le (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 2 x‖ ≤ C * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → E) (hy : rademacherSecondMoment y ≤ 1)
    (t : Finset ι) (k : ℕ) (hlo : ∀ i ∈ t, (1 / 2 : ℝ) ^ (k + 1) < ‖y i‖) :
    (t.card : ℝ) ≤ (2 * C) ^ δ⁻¹ * ((2 : ℝ) ^ δ⁻¹) ^ k := by
  rcases Nat.eq_zero_or_pos t.card with ht | ht
  · rw [ht, Nat.cast_zero]
    positivity
  set m : ℝ := (t.card : ℝ) with hm_def
  have hm : 0 < m := Nat.cast_pos.mpr ht
  set a : ℝ := (1 / 2 : ℝ) ^ (k + 1) with ha_def
  have ha : 0 < a := by positivity
  have hR : rademacherSecondMoment (fun i : t ↦ y i) ≤ 1 := by
    simpa only [rademacherMoment_two] using
      (rademacherMoment_subtype_le one_le_two t y).trans (by rwa [rademacherMoment_two])
  have hup : ‖WithLp.toLp 2 (fun i : t ↦ y i)‖ ≤ C * m ^ (1 / 2 - δ) := by
    have := cotypeGrowth_fintype h (fun i : t ↦ y i)
    rw [Fintype.card_coe] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) hR)
  have hlow : m * a ^ 2 ≤ ‖WithLp.toLp 2 (fun i : t ↦ y i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      m * a ^ 2 = ∑ _i : t, a ^ 2 := by simp [hm_def]
      _ ≤ ∑ i : t, ‖y i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ ha.le (hlo i i.property).le 2
  have hsplit : m = (m ^ δ) ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 := by
    rw [← mul_pow, ← Real.rpow_add hm, add_sub_cancel, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hm.le]
  have hpow : m ^ δ * a ≤ C := by
    have hsq : (m ^ δ * a) ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 ≤ C ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 := by
      calc
        (m ^ δ * a) ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 =
            (m ^ δ) ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 * a ^ 2 := by ring
        _ = m * a ^ 2 := by rw [← hsplit]
        _ ≤ (C * m ^ (1 / 2 - δ)) ^ 2 :=
          hlow.trans (pow_le_pow_left₀ (norm_nonneg _) hup 2)
        _ = C ^ 2 * (m ^ (1 / 2 - δ)) ^ 2 := mul_pow _ _ _
    exact (pow_le_pow_iff_left₀ (by positivity) hC two_ne_zero).mp
      (le_of_mul_le_mul_right hsq (by positivity))
  have hmδ : m ^ δ ≤ 2 * C * 2 ^ k := by
    rw [← le_div_iff₀ ha] at hpow
    refine hpow.trans_eq ?_
    rw [ha_def, one_div, inv_pow, div_inv_eq_mul, pow_succ]
    ring
  calc
    m = (m ^ δ) ^ δ⁻¹ := (Real.rpow_rpow_inv hm.le hδ.ne').symm
    _ ≤ (2 * C * 2 ^ k) ^ δ⁻¹ := by gcongr
    _ = (2 * C) ^ δ⁻¹ * ((2 : ℝ) ^ δ⁻¹) ^ k := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_pow_comm zero_le_two]

/-- The `q`-th powers of the norms in one band sum to at most a geometric term. -/
private theorem cotypeGrowth_band_le (hC : 0 ≤ C) (hδ : 0 < δ) (hq : 0 < q)
    (h : ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 2 x‖ ≤ C * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → E) (hy : rademacherSecondMoment y ≤ 1)
    (t : Finset ι) (k : ℕ) (hlo : ∀ i ∈ t, (1 / 2 : ℝ) ^ (k + 1) < ‖y i‖)
    (hhi : ∀ i ∈ t, ‖y i‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∑ i ∈ t, ‖y i‖ ^ q ≤ (2 * C) ^ δ⁻¹ * ((2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q) ^ k := by
  calc
    ∑ i ∈ t, ‖y i‖ ^ q ≤ ∑ _i ∈ t, ((1 / 2 : ℝ) ^ k) ^ q :=
      Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (norm_nonneg _) (hhi i hi) hq.le
    _ = t.card * ((1 / 2 : ℝ) ^ q) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_pow_comm (by norm_num)]
    _ ≤ (2 * C) ^ δ⁻¹ * ((2 : ℝ) ^ δ⁻¹) ^ k * ((1 / 2 : ℝ) ^ q) ^ k := by
      gcongr
      exact cotypeGrowth_card_le hC hδ h y hy t k hlo
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Summing the bands bounds the `q`-th powers of the norms of a family of Rademacher second
moment at most one. -/
private theorem cotypeGrowth_sum_le (hC : 0 ≤ C) (hδ : 0 < δ) (hq : 0 < q)
    (hr : (2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q < 1)
    (h : ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 2 x‖ ≤ C * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → E) (hy : rademacherSecondMoment y ≤ 1) :
    ∑ i, ‖y i‖ ^ q ≤ (2 * C) ^ δ⁻¹ / (1 - (2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q) := by
  classical
  set ρ : ℝ := (2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q
  have hex (i : ι) : ∃ k : ℕ, ‖y i‖ ≠ 0 →
      (1 / 2 : ℝ) ^ (k + 1) < ‖y i‖ ∧ ‖y i‖ ≤ (1 / 2 : ℝ) ^ k := by
    by_cases hi : ‖y i‖ = 0
    · exact ⟨0, fun h ↦ (h hi).elim⟩
    · obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi))
        ((norm_le_rademacherSecondMoment y i).trans hy) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      exact ⟨k, fun _ ↦ hk⟩
  choose κ hκ using hex
  let s := univ.filter fun i ↦ ‖y i‖ ≠ 0
  let N := univ.sup κ + 1
  have hs : ∑ i ∈ s, ‖y i‖ ^ q = ∑ i, ‖y i‖ ^ q :=
    sum_filter_of_ne fun i _ hi h0 ↦ hi (by rw [h0, Real.zero_rpow hq.ne'])
  have hmaps : ∀ i ∈ s, κ i ∈ range N := fun i _ ↦
    mem_range.mpr ((le_sup (f := κ) (mem_univ i)).trans_lt (Nat.lt_succ_self _))
  have hρ0 : 0 ≤ ρ := by positivity
  calc
    ∑ i, ‖y i‖ ^ q = ∑ k ∈ range N, ∑ i ∈ s with κ i = k, ‖y i‖ ^ q := by
      rw [← hs, sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ k ∈ range N, (2 * C) ^ δ⁻¹ * ρ ^ k := by
      refine sum_le_sum fun k _ ↦ cotypeGrowth_band_le hC hδ hq h y hy _ k ?_ ?_
      · intro i hi
        obtain ⟨hi0, hik⟩ := mem_filter.mp hi
        simpa only [hik] using (hκ i (mem_filter.mp hi0).2).1
      · intro i hi
        obtain ⟨hi0, hik⟩ := mem_filter.mp hi
        simpa only [hik] using (hκ i (mem_filter.mp hi0).2).2
    _ = (2 * C) ^ δ⁻¹ * ∑ k ∈ range N, ρ ^ k := by rw [mul_sum]
    _ ≤ (2 * C) ^ δ⁻¹ * (1 - ρ)⁻¹ := by
      have hg := geom_sum_Ico_le_of_lt_one hρ0 hr (m := 0) (n := N)
      simp only [pow_zero, Nat.Ico_zero_eq_range] at hg
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hg) (by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm

/-- A power-growth bound `‖x‖₂ ≤ C n ^ (1 / 2 - δ) R₂(x)` for all families of `n` vectors,
with `0 < δ`, gives Rademacher cotype `q` for every `q` with `1 < q δ`. The resulting
constant is uniform over all finite families, and the space need not be complete or
separated. -/
theorem exists_hasCotype_of_power_growth (hδ : 0 < δ) (hqδ : 1 < q * δ)
    (h : ∀ (n : ℕ) (x : Fin n → E),
      ‖WithLp.toLp 2 x‖ ≤ C * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x) :
    ∃ K : ℝ≥0, HasCotype E (.ofReal q) K := by
  have hq : 0 < q := pos_of_mul_pos_left (one_pos.trans hqδ) hδ.le
  have h' (n : ℕ) (x : Fin n → E) :
      ‖WithLp.toLp 2 x‖ ≤ max C 0 * (n : ℝ) ^ (1 / 2 - δ) * rademacherSecondMoment x :=
    (h n x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      (rademacherSecondMoment_nonneg x))
  have hr : (2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q < 1 := by
    rw [one_div, Real.inv_rpow zero_le_two, ← div_eq_mul_inv,
      div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by rwa [inv_lt_iff_one_lt_mul₀ hδ])
  set B : ℝ := (2 * max C 0) ^ δ⁻¹ / (1 - (2 : ℝ) ^ δ⁻¹ * (1 / 2 : ℝ) ^ q)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_pos.mpr hr).le
  refine ⟨⟨B ^ q⁻¹, by positivity⟩, hasCotype_iff.mpr fun n y ↦ ?_⟩
  have hqr : 0 < (ENNReal.ofReal q).toReal := by rwa [ENNReal.toReal_ofReal hq.le]
  rcases (rademacherSecondMoment_nonneg y).eq_or_lt with hr0 | hr0
  · rw [← hr0, mul_zero]
    exact (PiLp.norm_eq_zero_of_forall_norm_eq_zero fun i ↦
      le_antisymm ((norm_le_rademacherSecondMoment y i).trans_eq hr0.symm)
        (norm_nonneg _)).le
  set r := rademacherSecondMoment y
  have hy : rademacherSecondMoment (fun i ↦ r⁻¹ • y i) ≤ 1 := by
    rw [rademacherSecondMoment_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
      inv_mul_cancel₀ hr0.ne']
  have hsum := cotypeGrowth_sum_le (le_max_right C 0) hδ hq hr h' _ hy
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),
    Real.mul_rpow (inv_nonneg.mpr hr0.le) (norm_nonneg _), ← mul_sum,
    Real.inv_rpow hr0.le] at hsum
  have hpow : ‖WithLp.toLp (.ofReal q) y‖ ^ q ≤ (B ^ q⁻¹ * r) ^ q := by
    have heq := PiLp.norm_rpow_eq_sum hqr (WithLp.toLp (.ofReal q) y)
    rw [ENNReal.toReal_ofReal hq.le] at heq
    rw [heq, Real.mul_rpow (by positivity) hr0.le, Real.rpow_inv_rpow hB hq.ne', mul_comm]
    simpa only [WithLp.ofLp_toLp] using (inv_mul_le_iff₀ (by positivity)).mp hsum
  exact (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
    (mul_nonneg (Real.rpow_nonneg hB _) hr0.le) hq).mp hpow

end Cotype

end TauCeti
