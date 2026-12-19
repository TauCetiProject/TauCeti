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

At every positive length and sequence exponent at least one, a nonzero space therefore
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

/-- The optimal type constant depends on the cardinality of the index type, rather than its
particular enumeration. The law and both exponents are arbitrary. -/
theorem typeAt_card_eq_iSup : typeAt E ν p s (Fintype.card ι) =
    ⨆ x : ι → E, lawNorm ν s x / ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  let e := Fintype.equivFin ι
  have he (x : ι → E) : Equiv.arrowCongr e (Equiv.refl E) x = x ∘ e.symm := (rfl)
  rw [typeAt_def, ← (Equiv.arrowCongr e (Equiv.refl E)).iSup_comp]
  congr 1
  funext x
  rw [he, lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- The optimal cotype constant depends on the cardinality of the index type, rather than its
particular enumeration. Infinite random norms are allowed. -/
theorem cotypeAt_card_eq_iSup : cotypeAt E ν q s (Fintype.card ι) =
    ⨆ x : ι → E, ENNReal.ofReal ‖WithLp.toLp q x‖ / lawNorm ν s x := by
  let e := Fintype.equivFin ι
  have he (x : ι → E) : Equiv.arrowCongr e (Equiv.refl E) x = x ∘ e.symm := (rfl)
  rw [cotypeAt_def, ← (Equiv.arrowCongr e (Equiv.refl E)).iSup_comp]
  congr 1
  funext x
  rw [he, lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- A fixed-length type bound can be tested using any finite index type of that cardinality. -/
theorem typeAt_card_le_iff : typeAt E ν p s (Fintype.card ι) ≤ C ↔
    ∀ x : ι → E, lawNorm ν s x ≤ C * ENNReal.ofReal ‖WithLp.toLp p x‖ := by
  let e := Fintype.equivFin ι
  have he (x : ι → E) : Equiv.arrowCongr e (Equiv.refl E) x = x ∘ e.symm := (rfl)
  rw [typeAt_le_iff, ← (Equiv.arrowCongr e (Equiv.refl E)).forall_congr_right]
  simp only [he, lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- With a finite scalar moment, fixed-length cotype bounds can be tested using any finite
index type of that cardinality. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_card_le_iff [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hC : C ≠ ∞) : cotypeAt E ν q s (Fintype.card ι) ≤ C ↔
    ∀ x : ι → E, ENNReal.ofReal ‖WithLp.toLp q x‖ ≤ C * lawNorm ν s x := by
  let e := Fintype.equivFin ι
  have he (x : ι → E) : Equiv.arrowCongr e (Equiv.refl E) x = x ∘ e.symm := (rfl)
  rw [hν.cotypeAt_le_iff hC, ← (Equiv.arrowCongr e (Equiv.refl E)).forall_congr_right]
  simp only [he, lawNorm_comp_equiv, PiLp.norm_toLp_comp_equiv]

/-- Zero padding makes the fixed-length type constants monotone in the tuple length, for every
random moment and sequence exponent at least one. -/
theorem typeAt_monotone [IsProbabilityMeasure ν] [Fact (1 ≤ p)] :
    Monotone (typeAt E ν p s) := by
  intro m n hmn
  rw [typeAt_def]
  refine iSup_le fun x ↦ ?_
  let y := LinearIsometry.piLpExtendByZero p 𝕜 E (Fin.castLEEmb hmn) (WithLp.toLp p x)
  have hy : WithLp.ofLp y = Function.extend (Fin.castLEEmb hmn) x 0 :=
    funext (LinearIsometry.piLpExtendByZero_apply_ofLp p 𝕜 E _ _)
  have hnorm : ‖y‖ = ‖WithLp.toLp p x‖ := LinearIsometry.norm_map _ _
  have h := div_le_typeAt (ν := ν) (p := p) (s := s) (WithLp.ofLp y)
  rw [WithLp.toLp_ofLp, hnorm, hy, lawNorm_extend_zero] at h
  exact h

/-- Zero padding makes the fixed-length cotype constants monotone in the tuple length, even
when the coefficient law has no finite random moment. -/
theorem cotypeAt_monotone [IsProbabilityMeasure ν] [Fact (1 ≤ q)] :
    Monotone (cotypeAt E ν q s) := by
  intro m n hmn
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  let y := LinearIsometry.piLpExtendByZero q 𝕜 E (Fin.castLEEmb hmn) (WithLp.toLp q x)
  have hy : WithLp.ofLp y = Function.extend (Fin.castLEEmb hmn) x 0 :=
    funext (LinearIsometry.piLpExtendByZero_apply_ofLp q 𝕜 E _ _)
  have hnorm : ‖y‖ = ‖WithLp.toLp q x‖ := LinearIsometry.norm_map _ _
  have h := div_le_cotypeAt (ν := ν) (q := q) (s := s) (WithLp.ofLp y)
  rw [WithLp.toLp_ofLp, hnorm, hy, lawNorm_extend_zero] at h
  exact h

/-- At every positive length on a nonzero space, the scalar moment bounds the type constant
from below. -/
theorem eLpNorm_le_typeAt [IsProbabilityMeasure ν] [Nontrivial E] [Fact (1 ≤ p)]
    (hn : 0 < n) : eLpNorm id s ν ≤ typeAt E ν p s n := by
  have hp : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))
  simpa only [typeAt_one hp] using
    (typeAt_monotone (E := E) (ν := ν) (p := p) (s := s) hn)

/-- At every positive length on a nonzero space, the reciprocal scalar moment bounds the
cotype constant from below, including zero and infinite scalar moments. -/
theorem inv_eLpNorm_le_cotypeAt [IsProbabilityMeasure ν] [Nontrivial E] [Fact (1 ≤ q)]
    (hn : 0 < n) : (eLpNorm id s ν)⁻¹ ≤ cotypeAt E ν q s n := by
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  simpa only [cotypeAt_one hq] using
    (cotypeAt_monotone (E := E) (ν := ν) (q := q) (s := s) hn)

end TauCeti.TypeCotype
