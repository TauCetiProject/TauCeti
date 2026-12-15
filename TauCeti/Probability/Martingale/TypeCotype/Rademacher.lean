/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.TypeCotype
public import TauCeti.Probability.Distributions.Rademacher.Moment
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

/-!
# Rademacher bounds from martingale type and cotype

Every martingale type or cotype estimate implies the corresponding Rademacher moment
estimate, with exactly the same constant and outer moment. Test the estimate on a finite
Paley–Walsh martingale with deterministic amplitudes: its terminal value is a Rademacher
sum and its jump norm is constant.

For the second-moment definitions, martingale type with outer moment at least two implies
Rademacher type, and martingale cotype with positive outer moment at most two implies
Rademacher cotype, without changing the constant. These implications complement the
passage from Rademacher geometry to martingale geometry under randomized UMD bounds.
Complex Banach spaces are covered through their underlying real structure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.3, especially Theorems 4.3.12–4.3.13.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_rademacher_test {n : ℕ} (x : Fin n → E)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin n → Bool)))
      (f : ℕ → (Fin n → Bool) → E),
      Martingale f F (uniformOn Set.univ) ∧
      eLpNorm (f n) (.ofReal r) (uniformOn Set.univ) =
        ENNReal.ofReal (rademacherMoment r x) ∧
      eLpNorm (jumpNorm f n s) (.ofReal r) (uniformOn Set.univ) =
        ENNReal.ofReal ‖WithLp.toLp (.ofReal s) x‖ := by
  let a : ℕ → E := Function.extend Fin.val x 0
  let v (k : ℕ) (_ : Fin k → Bool) := a k
  let f (j : ℕ) := paleyWalshProcess (finiteWordBits n) (0 : E) v ((min j n : ℕ) : ℤ)
  have ha (i : Fin n) : a i = x i := Fin.val_injective.extend_apply x 0 i
  have hf := martingale_paleyWalshProcess_min (fun _ ↦ Measurable.of_discrete)
    (iIndepFun_finiteWordBits n)
    (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) (0 : E) v
  refine ⟨_, f, hf, ?_, ?_⟩
  · have hterminal : f n = fun ε ↦ ∑ i : Fin n, if ε i then x i else -x i := by
      ext ε
      simp only [f, Nat.min_self, paleyWalshProcess_finiteWordBits, paleyWalshCube_apply,
        zero_add, v, ha]
    rw [hterminal, eLpNorm_sum_ite_eq_ofReal_rademacherMoment hr]
  · have hjump : jumpNorm f n s = fun _ ↦ ENNReal.ofReal ‖WithLp.toLp (.ofReal s) x‖ := by
      ext ω
      simp only [f, jumpNorm_paleyWalshProcess_min _ _ _ hs, v, ha]
    rw [hjump]
    simp [eLpNorm_const, ENNReal.ofReal_eq_zero, hr.not_ge]

/-- Martingale type bounds the Rademacher moment at the same positive outer exponent,
with no loss in the constant. The inner exponent may be any positive real number. -/
theorem MartingaleTypeBound.rademacherMoment_le {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound E s r C) (hs : 0 < s) (hr : 0 < r)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    rademacherMoment r x ≤ C * ‖WithLp.toLp (.ofReal s) x‖ := by
  let e := Fintype.equivFin ι
  obtain ⟨F, f, hf, ht, hj⟩ := exists_rademacher_test (x ∘ e.symm) hs hr
  have hb := h.eLpNorm_le hf (Fintype.card ι)
  rw [ht, hj, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at hb
  have hb' : rademacherMoment r (x ∘ e.symm) ≤
      C * ‖WithLp.toLp (.ofReal s) (x ∘ e.symm)‖ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (PiLp.norm_nonneg' _))).mp hb
  simpa only [rademacherMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] using hb'

/-- Martingale cotype bounds the finite `ℓˢ` norm by the Rademacher moment at the same
positive outer exponent, with no loss in the constant. -/
theorem MartingaleCotypeBound.norm_toLp_le_mul_rademacherMoment {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound E s r C) (hs : 0 < s) (hr : 0 < r)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → E) :
    ‖WithLp.toLp (.ofReal s) x‖ ≤ C * rademacherMoment r x := by
  let e := Fintype.equivFin ι
  obtain ⟨F, f, hf, ht, hj⟩ := exists_rademacher_test (x ∘ e.symm) hs hr
  have hb := h.eLpNorm_jumpNorm_le hf (Fintype.card ι)
  rw [ht, hj, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at hb
  have hb' : ‖WithLp.toLp (.ofReal s) (x ∘ e.symm)‖ ≤
      C * rademacherMoment r (x ∘ e.symm) :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg C.coe_nonneg (rademacherMoment_nonneg _ _))).mp hb
  simpa only [rademacherMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] using hb'

/-- Martingale type with outer moment at least two implies Rademacher type with the
same constant, using the second-moment convention for Rademacher type. -/
theorem MartingaleTypeBound.hasType {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound E s r C) (hs : 0 < s) (hr : 2 ≤ r) :
    HasType E (.ofReal s) C := by
  rw [hasType_iff]
  intro n x
  rw [← rademacherMoment_two]
  exact (rademacherMoment_mono_exponent two_pos hr x).trans
    (h.rademacherMoment_le hs (two_pos.trans_le hr) x)

/-- Martingale cotype with positive outer moment at most two implies Rademacher cotype
with the same constant, using the second-moment convention for Rademacher cotype. -/
theorem MartingaleCotypeBound.hasCotype {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound E s r C) (hs : 0 < s) (hr : 0 < r) (hr2 : r ≤ 2) :
    HasCotype E (.ofReal s) C := by
  rw [hasCotype_iff]
  intro n x
  apply (h.norm_toLp_le_mul_rademacherMoment hs hr x).trans
  exact mul_le_mul_of_nonneg_left
    (by simpa only [rademacherMoment_two] using rademacherMoment_mono_exponent hr hr2 x)
    C.coe_nonneg

end TauCeti
