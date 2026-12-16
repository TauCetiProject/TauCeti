/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

/-!
# Finite type-two constants

The finite type-two constant of a seminormed additive group is the least constant in the
Rademacher type-two inequality for families of a prescribed length. These constants are
bounded by the square root of the length. They are submultiplicative: grouping a family
of length `m * n` into `m` blocks of length `n` costs at most the product of the two
finite constants. Independent signs within blocks and on the blocks give this estimate
without any scalar or completeness assumptions on the group.

Submultiplicativity lets a strict improvement over the square-root bound at one length
propagate to its powers. This is the blocking step in the passage from failure of finite
representability of a finite dimensional ℓ¹ space to nontrivial Rademacher type.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public section

noncomputable section

open Finset
open scoped BigOperators NNReal Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (E) in
/-- The least type-two bound for families of length `n`. The zero denominator contributes
zero, so the constant is also defined for zero-seminorm groups and for `n = 0`. -/
def finiteTypeTwoConstant (n : ℕ) : ℝ :=
  sSup (Set.range fun y : Fin n → E ↦ rademacherSecondMoment y / ‖WithLp.toLp 2 y‖)

/-- The supremum formula defining the finite type-two constant. -/
theorem finiteTypeTwoConstant_def (n : ℕ) :
    finiteTypeTwoConstant E n =
      sSup (Set.range fun y : Fin n → E ↦ rademacherSecondMoment y / ‖WithLp.toLp 2 y‖) :=
  (rfl)

private theorem ratio_le_sqrt (y : ι → E) :
    rademacherSecondMoment y / ‖WithLp.toLp 2 y‖ ≤ √(Fintype.card ι : ℝ) := by
  by_cases hy : ‖WithLp.toLp 2 y‖ = 0
  · simp [hy]
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))).2
      (rademacherSecondMoment_le_sqrt_card_mul y)

private theorem ratios_bddAbove (n : ℕ) :
    BddAbove (Set.range fun y : Fin n → E ↦
      rademacherSecondMoment y / ‖WithLp.toLp 2 y‖) :=
  ⟨√(n : ℝ), by rintro _ ⟨y, rfl⟩; simpa using ratio_le_sqrt y⟩

/-- Finite type-two constants are nonnegative. -/
theorem finiteTypeTwoConstant_nonneg (n : ℕ) : 0 ≤ finiteTypeTwoConstant E n := by
  have h := le_csSup (ratios_bddAbove (E := E) n)
    (Set.mem_range_self (0 : Fin n → E))
  simpa [finiteTypeTwoConstant] using h

/-- Every finite type-two constant is at most the square root of its length. -/
theorem finiteTypeTwoConstant_le_sqrt (n : ℕ) : finiteTypeTwoConstant E n ≤ √(n : ℝ) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  simpa using ratio_le_sqrt y

/-- The optimal finite constant bounds every family of the prescribed length. -/
theorem rademacherSecondMoment_le_finiteTypeTwoConstant_mul (y : Fin n → E) :
    rademacherSecondMoment y ≤ finiteTypeTwoConstant E n * ‖WithLp.toLp 2 y‖ := by
  by_cases hy : ‖WithLp.toLp 2 y‖ = 0
  · have h := rademacherSecondMoment_le_sqrt_card_mul y
    simpa [hy] using h
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))).1
      (le_csSup (ratios_bddAbove (E := E) n) (Set.mem_range_self y))

/-- A nonnegative number bounds the optimal finite constant exactly when it bounds all
Rademacher sums of that length relative to their quadratic coefficient norm. -/
theorem finiteTypeTwoConstant_le_iff {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    finiteTypeTwoConstant E n ≤ C ↔ ∀ y : Fin n → E,
      rademacherSecondMoment y ≤ C * ‖WithLp.toLp 2 y‖ := by
  refine ⟨fun h y ↦ (rademacherSecondMoment_le_finiteTypeTwoConstant_mul y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : ‖WithLp.toLp 2 y‖ = 0
  · simpa [hy] using hC
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))).2 (h y)

/-- There are no nonzero sums at length zero. -/
@[simp]
theorem finiteTypeTwoConstant_zero : finiteTypeTwoConstant E 0 = 0 := by
  exact le_antisymm (by simpa using finiteTypeTwoConstant_le_sqrt (E := E) 0)
    (finiteTypeTwoConstant_nonneg 0)

/-- All finite type-two constants vanish on a group whose seminorm is identically zero. -/
@[simp]
theorem finiteTypeTwoConstant_of_indiscreteTopology [IndiscreteTopology E] (n : ℕ) :
    finiteTypeTwoConstant E n = 0 := by
  apply le_antisymm ((finiteTypeTwoConstant_le_iff le_rfl).2 fun y ↦ ?_)
    (finiteTypeTwoConstant_nonneg n)
  simpa only [IndiscreteTopology.norm_eq_zero, sum_const_zero, zero_mul] using
    rademacherSecondMoment_le_sum_norm y

/-- The finite type-two inequality is independent of the chosen enumeration. -/
theorem rademacherSecondMoment_le_finiteTypeTwoConstant_card_mul (y : ι → E) :
    rademacherSecondMoment y ≤
      finiteTypeTwoConstant E (Fintype.card ι) * ‖WithLp.toLp 2 y‖ := by
  let e := (Fintype.equivFin ι).symm
  have h := rademacherSecondMoment_le_finiteTypeTwoConstant_mul (y ∘ e)
  rwa [rademacherSecondMoment_comp_equiv e y, PiLp.norm_toLp_comp_equiv e y] at h

/-- Padding a family with zeros shows that finite type-two constants increase with length. -/
theorem finiteTypeTwoConstant_mono : Monotone (finiteTypeTwoConstant E) := by
  intro m n hmn
  apply (finiteTypeTwoConstant_le_iff (finiteTypeTwoConstant_nonneg n)).2
  intro y
  let f : Fin m → Fin n := Fin.castLE hmn
  have hf : Function.Injective f := Fin.castLE_injective hmn
  have he : ‖WithLp.toLp 2 (Function.extend f y 0)‖ = ‖WithLp.toLp 2 y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2,
      Function.apply_extend (fun z : E ↦ ‖z‖ ^ 2)]
    simpa only [Function.comp_def, Pi.zero_def, norm_zero, zero_pow two_ne_zero] using
      sum_extend_zero_of_injective (fun i ↦ ‖y i‖ ^ 2) hf (fun _ ↦ mem_univ _)
  have h := rademacherSecondMoment_le_finiteTypeTwoConstant_mul (Function.extend f y 0)
  rwa [rademacherSecondMoment_extend_zero hf y, he] at h

/-- The constant at length one is exactly one when the seminorm is nonzero. -/
@[simp]
theorem finiteTypeTwoConstant_one [NontrivialTopology E] : finiteTypeTwoConstant E 1 = 1 := by
  apply le_antisymm (by simpa using finiteTypeTwoConstant_le_sqrt (E := E) 1)
  obtain ⟨x, hx⟩ := exists_nnNorm_ne_zero E
  have h := rademacherSecondMoment_le_finiteTypeTwoConstant_mul
    (Pi.single (0 : Fin 1) x)
  simp only [rademacherSecondMoment_single, PiLp.toLp_single, PiLp.norm_single] at h
  have hx' : 0 < ‖x‖ := by exact_mod_cast (pos_iff_ne_zero.mpr hx)
  nlinarith

/-- Type two with a fixed constant is equivalent to a uniform bound on the finite
optimal constants. -/
theorem hasType_two_iff {C : ℝ≥0} :
    HasType E 2 C ↔ ∀ n, finiteTypeTwoConstant E n ≤ C := by
  simp only [hasType_iff, finiteTypeTwoConstant_le_iff C.coe_nonneg]

/-- In a real seminormed space, the finite constant is the supremum of second moments
on the quadratic unit ball, equivalently the best bound on that ball. -/
theorem finiteTypeTwoConstant_le_iff_forall_norm_le_one [NormedSpace ℝ E]
    {n : ℕ} {C : ℝ} : finiteTypeTwoConstant E n ≤ C ↔
      ∀ y : Fin n → E, ‖WithLp.toLp 2 y‖ ≤ 1 → rademacherSecondMoment y ≤ C := by
  constructor
  · intro h y hy
    have hC := (finiteTypeTwoConstant_nonneg (E := E) n).trans h
    exact ((finiteTypeTwoConstant_le_iff hC).1 h y).trans
      (by simpa using mul_le_mul_of_nonneg_left hy hC)
  · intro h
    have hC : 0 ≤ C := by simpa using h 0 (by simp)
    apply (finiteTypeTwoConstant_le_iff hC).2
    intro y
    by_cases hy : ‖WithLp.toLp 2 y‖ = 0
    · simpa [hy] using rademacherSecondMoment_le_sqrt_card_mul y
    have hypos : 0 < ‖WithLp.toLp 2 y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have hnorm : ‖WithLp.toLp 2 (fun i ↦ ‖WithLp.toLp 2 y‖⁻¹ • y i)‖ ≤ 1 := by
      rw [← Pi.smul_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hy]
    have hb := h _ hnorm
    rw [rademacherSecondMoment_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
    simpa only [mul_comm] using (inv_mul_le_iff₀ hypos).1 hb

/-- The block estimate for finite Rademacher type-two constants. The index types may
be empty, and no normed-space or completeness hypothesis is needed. -/
theorem rademacherSecondMoment_uncurry_le (y : ι → κ → E) :
    rademacherSecondMoment (Function.uncurry y) ≤
      (finiteTypeTwoConstant E (Fintype.card ι) *
        finiteTypeTwoConstant E (Fintype.card κ)) *
          ‖WithLp.toLp 2 (Function.uncurry y)‖ := by
  have h0 := finiteTypeTwoConstant_nonneg (E := E) (Fintype.card ι)
  have h1 := finiteTypeTwoConstant_nonneg (E := E) (Fintype.card κ)
  apply (sq_le_sq₀ (rademacherSecondMoment_nonneg _)
    (mul_nonneg (mul_nonneg h0 h1) (norm_nonneg _))).mp
  rw [rademacherSecondMoment_uncurry_sq]
  calc
    _ ≤ 𝔼 δ : ι × κ → ℤˣ, finiteTypeTwoConstant E (Fintype.card ι) ^ 2 *
        ∑ i, ‖∑ j, δ (i, j) • y i j‖ ^ 2 := by
      apply expect_le_expect fun δ _ ↦ ?_
      have h := rademacherSecondMoment_le_finiteTypeTwoConstant_card_mul
        (fun i ↦ ∑ j, δ (i, j) • y i j)
      simpa only [mul_pow, PiLp.norm_sq_eq_of_L2] using
        (sq_le_sq₀ (rademacherSecondMoment_nonneg _)
          (mul_nonneg h0 (norm_nonneg _))).2 h
    _ = finiteTypeTwoConstant E (Fintype.card ι) ^ 2 *
        ∑ i, rademacherSecondMoment (y i) ^ 2 := by
      rw [← mul_expect, expect_sum_comm]
      simp_rw [expect_norm_sum_units_smul_row_sq]
    _ ≤ finiteTypeTwoConstant E (Fintype.card ι) ^ 2 *
        ∑ i, finiteTypeTwoConstant E (Fintype.card κ) ^ 2 * ∑ j, ‖y i j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum fun i _ ↦ ?_
      have h := rademacherSecondMoment_le_finiteTypeTwoConstant_card_mul (y i)
      simpa only [mul_pow, PiLp.norm_sq_eq_of_L2] using
        (sq_le_sq₀ (rademacherSecondMoment_nonneg _)
          (mul_nonneg h1 (norm_nonneg _))).2 h
    _ = _ := by
      rw [mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      simp only [Function.uncurry_apply_pair, ← mul_sum, mul_assoc]

/-- Optimal finite type-two constants are submultiplicative under multiplication of
family lengths. -/
theorem finiteTypeTwoConstant_mul_le (m n : ℕ) :
    finiteTypeTwoConstant E (m * n) ≤ finiteTypeTwoConstant E m * finiteTypeTwoConstant E n := by
  apply (finiteTypeTwoConstant_le_iff (mul_nonneg (finiteTypeTwoConstant_nonneg m)
    (finiteTypeTwoConstant_nonneg n))).2
  intro y
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  have h := rademacherSecondMoment_uncurry_le (fun i j ↦ y (e (i, j)))
  have hy : Function.uncurry (fun i j ↦ y (e (i, j))) = y ∘ e := rfl
  rw [hy, rademacherSecondMoment_comp_equiv e y, PiLp.norm_toLp_comp_equiv e y] at h
  simpa only [Fintype.card_fin] using h

/-- Submultiplicativity iterates along powers of a fixed block length. -/
theorem finiteTypeTwoConstant_pow_le (m k : ℕ) :
    finiteTypeTwoConstant E (m ^ k) ≤ finiteTypeTwoConstant E m ^ k := by
  induction k with
  | zero => simpa using finiteTypeTwoConstant_le_sqrt (E := E) 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (finiteTypeTwoConstant_mul_le (m ^ k) m).trans
      (mul_le_mul_of_nonneg_right ih (finiteTypeTwoConstant_nonneg m))

/-- A strict improvement on the square-root bound at one length gives asymptotically
vanishing normalized constants along its powers. -/
theorem tendsto_finiteTypeTwoConstant_pow_div_sqrt {m : ℕ}
    (hm : finiteTypeTwoConstant E m < √(m : ℝ)) :
    Filter.Tendsto (fun k : ℕ ↦ finiteTypeTwoConstant E (m ^ k) / √((m ^ k : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
  have hpos : 0 < √(m : ℝ) := (finiteTypeTwoConstant_nonneg m).trans_lt hm
  have hratio : finiteTypeTwoConstant E m / √(m : ℝ) < 1 :=
    (div_lt_one hpos).2 hm
  apply squeeze_zero (fun k ↦ div_nonneg (finiteTypeTwoConstant_nonneg _) (Real.sqrt_nonneg _))
    (fun k ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (finiteTypeTwoConstant_nonneg m) hpos.le) hratio)
  have hsqrt : √((m ^ k : ℕ) : ℝ) = √(m : ℝ) ^ k := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_pow_comm (Nat.cast_nonneg m)]
  rw [hsqrt, div_pow]
  exact div_le_div_of_nonneg_right (finiteTypeTwoConstant_pow_le m k) (pow_nonneg hpos.le k)

end TauCeti
