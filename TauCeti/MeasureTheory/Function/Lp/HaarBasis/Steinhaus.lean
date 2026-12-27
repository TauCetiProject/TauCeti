/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.Analysis.Normed.Module.UMD.Steinhaus.Cube
import TauCeti.MeasureTheory.Constructions.UnitInterval.BinaryDigit

/-!
# Phase randomization of Haar generations

Each complete generation of the cancellative Haar expansion is a single difference of
the binary martingale of dyadic averages. Thus a one-sided Steinhaus estimate on Boolean
cubes controls arbitrary selections of generations, with the original function on the
right even when its mean is nonzero. This is the unit-interval estimate for the transfer
to translated grids on the line.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

/-- Independently randomizing distinct Haar generations costs at most the upper
Paley–Walsh phase bound. The moment exponent and spatial exponent may differ. -/
theorem eLpNorm_steinhausMoment_sum_Ico_haarFun_smul_haarCoeff_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p : ℝ} (hp : 1 ≤ p) {q C : ℝ≥0∞} (hq : 1 ≤ q)
    (hC : UMD.SteinhausCubeUpperBound X p q C)
    {f : I → X} (hf : MemLp f q volume) {m : ℕ} {ℓ : Fin m → ℕ}
    (hℓ : Function.Injective ℓ) :
    eLpNorm (fun t ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
      ∑ j ∈ Finset.Ico (2 ^ ℓ i) (2 ^ (ℓ i + 1)), haarFun j t • haarCoeff f j))) q volume ≤
      C * eLpNorm f q volume := by
  obtain ⟨N, hN⟩ := (Set.finite_range ℓ).bddAbove
  let e : Fin m ↪ Fin (N + 1) :=
    ⟨fun i ↦ ⟨ℓ i, Nat.lt_succ_of_le (hN (Set.mem_range_self i))⟩,
      fun _ _ h ↦ hℓ (congrArg Fin.val h)⟩
  let g (k : ℕ) (t : I) := ∑ j ∈ Finset.range (2 ^ k), haarFun j t • haarCoeff f j
  have hg : BinaryModel volume Set.univ (N + 1) g :=
    ((martingale_condExp f dyadicFiltration volume).binaryModel_two_pow (N + 1)).congr
      fun _ _ ↦ (sum_range_haarFun_smul_haarCoeff_ae_eq_condExp
        (hf.integrable hq) (by positivity)).symm
  simp_rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))]
  exact (hg.eLpNorm_steinhausMoment_sub_le hp hC e).trans
    (mul_le_mul_right (eLpNorm_sum_range_haarFun_smul_haarCoeff_le hq hf _) C)

end TauCeti.unitInterval
