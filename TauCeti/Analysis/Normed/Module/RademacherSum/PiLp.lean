/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Type and cotype obstructions from disjoint coordinates

Disjoint coordinate vectors in a finite ℓ^r sum have constant signed-sum norm.
They force quantitative lower bounds on its type and cotype constants. Consequently,
a common type `t` constant for arbitrarily large ℓ^r sums requires `t ≤ r`, and a common
cotype `s` constant requires `r ≤ s`. These tests detect sharp exponents in spaces
containing uniformly isometric finite coordinate blocks.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §6.2.
-/

public noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {r t s : ℝ≥0∞} [Fact (1 ≤ r)]

/-- The Rademacher second moment of disjoint equal coordinate vectors in a finite ℓ^r
sum is its coordinate count to the power `1 / r`, times the norm of the vector. -/
theorem rademacherSecondMoment_piLp_single [SeminormedAddCommGroup E] (x : E) :
    rademacherSecondMoment (fun i : ι ↦ PiLp.single (β := fun _ : ι ↦ E) r i x) =
      (Fintype.card ι : ℝ) ^ (r⁻¹).toReal * ‖x‖ := by
  have hn (ε : ι → ℤˣ) : ‖∑ i, ε i • PiLp.single (β := fun _ : ι ↦ E) r i x‖ =
      (Fintype.card ι : ℝ) ^ (r⁻¹).toReal * ‖x‖ := by
    calc
      _ = ‖WithLp.toLp r (Function.const ι x)‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun j ↦ by simp [Pi.single_apply]
      _ = _ := by simpa [one_div] using PiLp.norm_toLp_const' (p := r) x
  rw [rademacherSecondMoment_def]
  simp_rw [hn]
  simp [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg x))]

variable [Fact (1 ≤ t)] [Fact (1 ≤ s)] {C : ℝ≥0}

omit [DecidableEq ι] in
/-- Disjoint coordinates force this dimension-dependent lower bound on every type
constant of a homogeneous finite ℓ^r sum with nonzero fibre. -/
theorem HasType.card_rpow_le [NormedAddCommGroup E] [Nontrivial E]
    (h : HasType (PiLp r fun _ : ι ↦ E) t C) :
    (Fintype.card ι : ℝ) ^ (r⁻¹).toReal ≤ C * (Fintype.card ι : ℝ) ^ (t⁻¹).toReal := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hn : ‖WithLp.toLp t (fun i : ι ↦ PiLp.single (β := fun _ : ι ↦ E) r i x)‖ =
      (Fintype.card ι : ℝ) ^ (t⁻¹).toReal * ‖x‖ := by
    calc
      _ = ‖WithLp.toLp t (Function.const ι x)‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
      _ = _ := by simpa [one_div] using PiLp.norm_toLp_const' (p := t) x
  have ht := h.rademacherSecondMoment_le (fun i : ι ↦ PiLp.single (β := fun _ : ι ↦ E) r i x)
  rw [rademacherSecondMoment_piLp_single, hn, ← mul_assoc] at ht
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp ht

omit [DecidableEq ι] in
/-- Disjoint coordinates force this dimension-dependent lower bound on every cotype
constant of a homogeneous finite ℓ^r sum with nonzero fibre. -/
theorem HasCotype.card_rpow_le [NormedAddCommGroup E] [Nontrivial E]
    (h : HasCotype (PiLp r fun _ : ι ↦ E) s C) :
    (Fintype.card ι : ℝ) ^ (s⁻¹).toReal ≤ C * (Fintype.card ι : ℝ) ^ (r⁻¹).toReal := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hn : ‖WithLp.toLp s (fun i : ι ↦ PiLp.single (β := fun _ : ι ↦ E) r i x)‖ =
      (Fintype.card ι : ℝ) ^ (s⁻¹).toReal * ‖x‖ := by
    calc
      _ = ‖WithLp.toLp s (Function.const ι x)‖ :=
        PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp
      _ = _ := by simpa [one_div] using PiLp.norm_toLp_const' (p := s) x
  have ht := h.norm_toLp_le (fun i : ι ↦ PiLp.single (β := fun _ : ι ↦ E) r i x)
  rw [rademacherSecondMoment_piLp_single, hn, ← mul_assoc] at ht
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp ht

variable (E)

/-- A uniform type `t` constant for finite ℓ^r sums of a nonzero space requires `t ≤ r`.
It suffices to test positive dimensions. -/
theorem le_of_forall_hasType_piLp [NormedAddCommGroup E] [Nontrivial E]
    (h : ∀ n : ℕ, HasType (PiLp r fun _ : Fin (n + 1) ↦ E) t C) : t ≤ r := by
  have hpow : (r⁻¹).toReal ≤ (t⁻¹).toReal := le_of_forall_rpow_le_mul_rpow fun n ↦ by
    simpa using (h n).card_rpow_le
  rw [← ENNReal.inv_le_inv]
  exact (ENNReal.toReal_le_toReal
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne')
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (Fact.out : 1 ≤ t)).ne')).mp hpow

/-- A uniform cotype `s` constant for finite ℓ^r sums of a nonzero space requires `r ≤ s`.
It suffices to test positive dimensions. -/
theorem le_of_forall_hasCotype_piLp [NormedAddCommGroup E] [Nontrivial E]
    (h : ∀ n : ℕ, HasCotype (PiLp r fun _ : Fin (n + 1) ↦ E) s C) : r ≤ s := by
  have hpow : (s⁻¹).toReal ≤ (r⁻¹).toReal := le_of_forall_rpow_le_mul_rpow fun n ↦ by
    simpa using (h n).card_rpow_le
  rw [← ENNReal.inv_le_inv]
  exact (ENNReal.toReal_le_toReal
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne')
    (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne')).mp hpow

end TauCeti
