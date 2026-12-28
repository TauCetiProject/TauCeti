/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Index invariance and length monotonicity of optimal type and cotype constants

The constants at length `Fintype.card ι` characterize tests indexed by any finite type `ι`.
For probability coefficient laws, both fixed-length constants increase with the length:
a shorter tuple embeds into a longer one by zero padding. This works at every random moment,
without a finite-moment assumption, because the comparison uses the defining ratios.
Likewise, a tuple vanishing outside at most `m` indices passes the type test at length `m`,
and, under a finite scalar moment, every finite cotype test at length `m`.

At every positive length and nonzero sequence exponent, a nonzero space therefore
has type constant at least the scalar moment and cotype constant at least its reciprocal.
Length monotonicity allows bounds at block lengths to control all smaller lengths.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§7.1 and 7.3, pp. 54–56 and 100–103.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E ι : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {ν : Measure 𝕜} {p q s C : ℝ≥0∞} {m n : ℕ}

private theorem forall_card (P : ℝ≥0∞ → ℝ≥0∞ → Prop) :
    (∀ x : Fin (Fintype.card ι) → E, P (lawNorm ν s x) (ENNReal.ofReal ‖WithLp.toLp p x‖)) ↔
      ∀ x : ι → E, P (lawNorm ν s x) (ENNReal.ofReal ‖WithLp.toLp p x‖) := by
  let e := Fintype.equivFin ι
  have he (x : ι → E) : Equiv.arrowCongr e (Equiv.refl E) x = x ∘ e.symm := by
    funext j
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  refine ((Equiv.arrowCongr e (Equiv.refl E)).forall_congr_right
    (q := fun x : Fin (Fintype.card ι) → E ↦
      P (lawNorm ν s x) (ENNReal.ofReal ‖WithLp.toLp p x‖))).symm.trans ?_
  simp only [he, lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- The optimal type constant depends on the cardinality of the index type, rather than its
particular enumeration. The law and both exponents are arbitrary. -/
theorem typeAt_card_eq_iSup : typeAt E ν p s (Fintype.card ι) =
    ⨆ x : ι → E, lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  exact eq_of_forall_ge_iff fun C ↦ by
    simp only [typeAt_def, iSup_le_iff]
    exact forall_card (ι := ι) (E := E) (ν := ν) (s := s) (p := p) (fun a b ↦ a / b ≤ C)

/-- The optimal cotype constant depends on the cardinality of the index type, rather than its
particular enumeration. Infinite random norms are allowed. -/
theorem cotypeAt_card_eq_iSup : cotypeAt E ν q s (Fintype.card ι) =
    ⨆ x : ι → E, ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x := by
  exact eq_of_forall_ge_iff fun C ↦ by
    simp only [cotypeAt_def, iSup_le_iff]
    exact forall_card (ι := ι) (E := E) (ν := ν) (s := s) (p := q) (fun a b ↦ b / a ≤ C)

/-- A fixed-length type bound can be tested using any finite index type of that cardinality. -/
theorem typeAt_card_le_iff : typeAt E ν p s (Fintype.card ι) ≤ C ↔
    ∀ x : ι → E, lawNorm ν s x ≤ C * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  rw [typeAt_le_iff]
  exact forall_card (ι := ι) (E := E) (ν := ν) (s := s) (p := p) (fun a b ↦ a ≤ C * b)

/-- With a finite scalar moment, fixed-length cotype bounds can be tested using any finite
index type of that cardinality. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_card_le_iff [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : C ≠ ∞) : cotypeAt E ν q s (Fintype.card ι) ≤ C ↔
    ∀ x : ι → E, ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ C * lawNorm ν s x := by
  rw [hν.cotypeAt_le_iff hC]
  exact forall_card (ι := ι) (E := E) (ν := ν) (s := s) (p := q) (fun a b ↦ b ≤ C * a)

/-- Zero padding makes the fixed-length type constants monotone in the tuple length, for every
random moment and sequence exponent. -/
theorem typeAt_monotone [IsProbabilityMeasure ν] :
    Monotone (typeAt E ν p s) := by
  intro m n hmn
  rw [typeAt_def]
  refine iSup_le fun x ↦ ?_
  simpa only [lawNorm_extend_zero, PiLp.norm_toLp_extend_zero] using
    div_le_typeAt (ν := ν) (p := p) (s := s) (Function.extend (Fin.castLEEmb hmn) x 0)

/-- Zero padding makes the fixed-length cotype constants monotone in the tuple length, even
when the coefficient law has no finite random moment. -/
theorem cotypeAt_monotone [IsProbabilityMeasure ν] :
    Monotone (cotypeAt E ν q s) := by
  intro m n hmn
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  simpa only [lawNorm_extend_zero, PiLp.norm_toLp_extend_zero] using
    div_le_cotypeAt (ν := ν) (q := q) (s := s) (Function.extend (Fin.castLEEmb hmn) x 0)

omit [Fintype ι] in
private theorem extend_subtype_val_eq {x : ι → E} {T : Finset ι} (hx : ∀ i ∉ T, x i = 0) :
    Function.extend (Function.Embedding.subtype (· ∈ T)) (fun i : T ↦ x i) 0 = x := by
  funext i
  by_cases hi : i ∈ T
  · exact Function.extend_val_apply hi
  · rw [Function.Embedding.coe_subtype, Function.extend_val_apply' hi, Pi.zero_apply, hx i hi]

/-- A tuple vanishing outside at most `m` indices passes the type test at length `m`. -/
theorem lawNorm_le_typeAt_mul_of_card_le [IsProbabilityMeasure ν] {x : ι → E} {T : Finset ι}
    (hx : ∀ i ∉ T, x i = 0) (hT : T.card ≤ m) :
    lawNorm ν s x ≤ typeAt E ν p s m * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  rw [← extend_subtype_val_eq hx, lawNorm_extend_zero, PiLp.norm_toLp_extend_zero]
  refine (typeAt_card_le_iff.mp le_rfl _).trans (mul_le_mul_left ?_ _)
  exact typeAt_monotone (by simpa using hT)

/-- With a finite scalar moment, a tuple vanishing outside at most `m` indices passes every
finite cotype test at length `m`. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cotypeAt_mul_of_card_le
    [IsProbabilityMeasure ν] (hν : MemLp id s ν) (hC : cotypeAt E ν q s m ≠ ∞) {x : ι → E}
    {T : Finset ι} (hx : ∀ i ∉ T, x i = 0) (hT : T.card ≤ m) :
    ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ cotypeAt E ν q s m * lawNorm ν s x := by
  rw [← extend_subtype_val_eq hx, lawNorm_extend_zero, PiLp.norm_toLp_extend_zero]
  have hmono : cotypeAt E ν q s (Fintype.card T) ≤ cotypeAt E ν q s m :=
    cotypeAt_monotone (by simpa using hT)
  exact ((hν.cotypeAt_card_le_iff (hmono.trans_lt hC.lt_top).ne).mp le_rfl _).trans
    (mul_le_mul_left hmono _)

/-- At every positive length on a nonzero space, the scalar moment bounds the type constant
from below. -/
theorem eLpNorm_le_typeAt [IsProbabilityMeasure ν] [Nontrivial E] (hp : p ≠ 0)
    (hn : 0 < n) : eLpNorm id s ν ≤ typeAt E ν p s n := by
  simpa only [typeAt_one hp] using
    (typeAt_monotone (E := E) (ν := ν) (p := p) (s := s) (Nat.succ_le_of_lt hn))

/-- At every positive length on a nonzero space, the reciprocal scalar moment bounds the
cotype constant from below, including zero and infinite scalar moments. -/
theorem inv_eLpNorm_le_cotypeAt [IsProbabilityMeasure ν] [Nontrivial E] (hq : q ≠ 0)
    (hn : 0 < n) : (eLpNorm id s ν)⁻¹ ≤ cotypeAt E ν q s n := by
  simpa only [cotypeAt_one hq] using
    (cotypeAt_monotone (E := E) (ν := ν) (q := q) (s := s) (Nat.succ_le_of_lt hn))

end TauCeti.TypeCotype
