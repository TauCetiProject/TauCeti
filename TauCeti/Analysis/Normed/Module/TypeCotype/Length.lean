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

At every positive length and nonzero sequence exponent, a nonzero space therefore
has type constant at least the scalar moment and cotype constant at least its reciprocal.
Length monotonicity allows bounds at block lengths to control all smaller lengths, and a tuple
that vanishes outside at most `m` indices passes the tests at length `m`.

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

omit [Fintype ι] in
/-- A tuple vanishing outside `S` is the zero extension of its restriction to `S`. -/
private theorem extend_comp_embedding_eq {S : Finset ι} {y : ι → E}
    (hy : Function.support y ⊆ S) :
    Function.extend (Function.Embedding.subtype (· ∈ S)) (y ∘ Function.Embedding.subtype _) 0 =
      y := by
  funext i
  by_cases hi : i ∈ S
  · exact (Function.Embedding.subtype _).injective.extend_apply _ _ ⟨i, hi⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ j.property), Pi.zero_apply,
      Function.notMem_support.mp fun h ↦ hi (hy h)]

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

/-- A tuple vanishing outside a finite set of at most `m` indices passes the type test at
length `m`. -/
theorem lawNorm_le_typeAt_mul_of_support_subset [IsProbabilityMeasure ν] {S : Finset ι}
    (hS : S.card ≤ m) {y : ι → E} (hy : Function.support y ⊆ S) :
    lawNorm ν s y ≤ typeAt E ν p s m * ENNReal.ofReal ‖WithLp.toLp p y‖ := by
  let e : S ↪ ι := Function.Embedding.subtype _
  have hext : Function.extend e (y ∘ e) 0 = y := extend_comp_embedding_eq hy
  rw [← hext, lawNorm_extend_zero, PiLp.norm_toLp_extend_zero]
  refine (typeAt_card_le_iff.mp le_rfl (y ∘ e)).trans (mul_le_mul_left ?_ _)
  exact typeAt_monotone (by simpa using hS)

/-- With a finite scalar moment, a tuple vanishing outside a finite set of at most `m` indices
passes the cotype test at length `m` whenever that constant is finite. -/
theorem _root_.MeasureTheory.MemLp.ofReal_norm_toLp_le_cotypeAt_mul_of_support_subset
    [IsProbabilityMeasure ν] (hν : MemLp id s ν) (hC : cotypeAt E ν q s m ≠ ∞) {S : Finset ι}
    (hS : S.card ≤ m) {y : ι → E} (hy : Function.support y ⊆ S) :
    ENNReal.ofReal ‖WithLp.toLp q y‖ ≤ cotypeAt E ν q s m * lawNorm ν s y := by
  let e : S ↪ ι := Function.Embedding.subtype _
  have hext : Function.extend e (y ∘ e) 0 = y := extend_comp_embedding_eq hy
  rw [← hext, lawNorm_extend_zero, PiLp.norm_toLp_extend_zero]
  exact (hν.cotypeAt_card_le_iff hC).mp (cotypeAt_monotone (by simpa using hS)) (y ∘ e)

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
