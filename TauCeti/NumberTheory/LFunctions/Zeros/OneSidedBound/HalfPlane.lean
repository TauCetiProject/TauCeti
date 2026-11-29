/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Remainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ResidueClass
import TauCeti.NumberTheory.LSeries.Quadratic.Density
import TauCeti.NumberTheory.LSeries.Quadratic.JacobiMeanSquare
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.MeanSquare
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.ZeroDetection

/-!
# Half-plane nonvanishing from one-sided prime sums

A one-sided bound for the signed prime remainder throughout a reduced residue class
congruent to `7` modulo `8` excludes Dirichlet zeros to the right of its exponent threshold.
The joint theta-tail mean bound and the primitive zero detector give the density estimate
needed to choose the twist after fixing the ordinate of the point being tested.

The criterion follows `New.LFunction_ne_zero_of_primeRemainder_le` in
`New/Reduction/Zeros/Criterion.lean` of [lsernau/grh-lean][short-proof], using the density
argument of `New.zero_density_quadTwist` in `Lib/Analytic/QuadraticTwist.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Asymptotics Filter
open TauCeti TauCeti.OneSidedBound

namespace DirichletCharacter

/-- If the signed prime remainder is eventually at most `y^(β - 1)` for every prime in a
reduced class congruent to `7` modulo `8`, no Dirichlet L-function at that modulus vanishes
in `Re ρ > β > 1/2`, apart from the principal pole. The cutoff may depend on the prime. -/
theorem LFunction_ne_zero_of_primeRemainder_le_in_residue_class {q a : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 8 ∣ q) (ha : a.Coprime q) (h₇ : a ≡ 7 [MOD 8])
    {β : ℝ} (hβ : 1 / 2 < β) {ρ : ℂ} (hρ : β < ρ.re) (hreg : χ ≠ 1 ∨ ρ ≠ 1)
    (hR : ∀ {d : ℕ} [Fact d.Prime], d ≡ a [MOD q] →
      ∀ᶠ y : ℝ in atTop, primeRemainder d q y ≤ y ^ (β - 1)) : χ.LFunction ρ ≠ 0 := by
  let δ : ℝ := (β - 1 / 2) / 9
  have hδ : 0 < δ := div_pos (sub_pos.mpr hβ) (by norm_num)
  have hcut : 1 / 2 + 9 * δ = β := by dsimp [δ]; ring
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  refine LFunction_ne_zero_of_primeRemainder_le_of_density hu χ (by linarith) hρ hreg.symm
    ⟨1 - δ / 2, by linarith, ?_⟩ (fun h _ ↦ hR ((ZMod.natCast_eq_natCast_iff ..).mp h))
  -- Choose the density exponent for the actual half-plane and the height of the test point.
  rw [← hcut]
  refine isBigO_ncard_quadraticTwistBadPrimes_of_thetaTails (fun {d} _ hd ↦ ?_) ?_ ?_
  · have hda : d ≡ a [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp hd
    exact ⟨(hda.of_dvd hq).trans h₇, ((ZMod.isUnit_iff_coprime d q).mp (hd ▸ hu)).symm⟩
  · intro ψ j
    obtain ⟨C, _, hC⟩ := exists_sum_norm_gaussianThetaSeries_jacobiSym_sq_le_cutoff j hδ
    refine IsBigO.of_bound (2 * Real.sqrt C / δ) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hb := sum_quadraticTwistGaussianThetaTailIntegral_jacobiSym_le
      (j := j) (c := fun n ↦ ψ.primitiveCharacter n) hT hδ
      (fun n ↦ ψ.primitiveCharacter.norm_le_one n) (fun c hc ↦
        (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun _ hu' ↦ hC c hc hT.le hu'.le)
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      quadraticTwistGaussianThetaTailIntegral_nonneg _), Real.norm_of_nonneg (by positivity)]
  · have h (j : Fin 2) := eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral j |ρ.im| hδ
    filter_upwards [eventually_all.mpr h] with T hT N _ ψ j hp hn hj hN z hz him hzero
    exact hT j hp hn hj hN hz him hzero

end DirichletCharacter
