/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.BesselPotential
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.BesselPotential
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Incompressible.EnergyEstimate

/-!
# The energy estimate for band-limited fields in `Hˢ`

Velocity fields `u : E → E` are handled in the Hilbert Bessel-potential spaces `Hˢ(E; E_ℂ)` of
their complexifications, `E_ℂ = WithLp 2 (Complexification E)`, and `(u · ∇) v` is the convective
term `BesselPotentialSpace.convectiveCLM`. For a real band-limited field `u ∈ Hˢ`, `s > d / 2 + 1`,
with continuous representative `U` that is divergence-free and has `‖∇U‖ ≤ K`, the lift
`P_N u ∈ H^{s+1}` of `u` and the Kato–Ponce commutator estimate give
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²_{Hˢ}` with `C` independent of `N`
(`BesselPotentialSpace.exists_abs_re_inner_convectiveCLM_le`). In `L²`, for `s > d / 2`,
`t ≥ 0`, `N ≥ 0` and `u, w ∈ Hˢ`, the frequencies `‖ξ‖ > N` of `v ∈ Hᵗ` pair with `(u · ∇) P_N w`
at most as `C (1 + N²)^{(1-t)/2} ‖u‖_{Hˢ} ‖w‖_{Hˢ} ‖v‖_{Hᵗ}`
(`BesselPotentialSpace.abs_re_inner_inclusionLp_sub_truncationCLM_convectiveCLM_le`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Module WithLp TemperedDistribution
open scoped BesselPotentialSpace InnerProductSpace ENNReal

namespace BesselPotentialSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s t : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-- **The energy estimate for band-limited fields.** Let `s > d / 2 + 1`. There is `C` such that
for every band-limited field `u ∈ Hˢ`, `P_N u = u`, whose continuous representative is the
complexification of a divergence-free field `U` with `‖∇U‖ ≤ K`,
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C K ‖u‖²`, where `P_N u ∈ H^{s+1}` is the lift of `u`. -/
theorem exists_abs_re_inner_convectiveCLM_le (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N K : ℝ} {u : H^{s}(E, E_ℂ)} {U : E → E},
      truncationCLM N s s u = u →
      (∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x)) →
      (∀ x, ‖fderiv ℝ U x‖ ≤ K) → (∀ x, LinearMap.trace ℝ E (fderiv ℝ U x) = 0) →
      |(⟪convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) u
        (truncationCLM N (s + 1) s u), u⟫_ℂ).re| ≤ C * K * ‖u‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hpos : 0 < s := by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h0 : 0 ≤ s := hpos.le
  obtain ⟨C, hC, h⟩ := TauCeti.exists_toDistr_eq_and_abs_re_inner_le_of_contDiff (E := E) hpos
  refine ⟨C, hC, fun {N K u U} hN hu hK hdiv ↦ ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hu
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu
  have hUi : MemLp U ∞ volume := memLp_top_of_bound hU.continuous.aestronglyMeasurable
    ‖toZeroAtInfty hs0 u‖ (.of_forall (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu))
  set w := truncationCLM N (s + 1) s u
  have hwu : w.toDistr = u.toDistr := toDistr_truncationCLM_eq_of_eq hN
  have hw (x : E) : toZeroAtInfty (s := s + 1) (by linarith) w x =
      complexificationOfRealₗᵢ E (U x) := by
    rw [toZeroAtInfty_truncationCLM_of_eq hN hs0, hu]
  set f : E → E_ℂ := fun x ↦ complexificationOfRealₗᵢ E (fderiv ℝ U x (U x))
  have hf : MemLp f ∞ volume := by
    refine memLp_top_of_bound (((complexificationOfRealₗᵢ E).continuous.comp
      ((hU.continuous_fderiv one_ne_zero).clm_apply hU.continuous)).aestronglyMeasurable)
      (K * ‖toZeroAtInfty hs0 u‖) (.of_forall fun x ↦ ?_)
    rw [LinearIsometry.norm_map]
    exact ((fderiv ℝ U x).le_opNorm _).trans (mul_le_mul (hK x)
      (norm_le_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu x) (norm_nonneg _) hK0)
  obtain ⟨w', hw'N, hbound⟩ := h hU2 (W := u) (N := hf.toLp f) hU
    (fun x ↦ (hK x).trans (Real.le_coe_toNNReal K)) hdiv hUi hf.coeFn_toLp
    (by rw [← toTemperedDistribution_inclusionLp h0 u,
      inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu])
    (hwu ▸ w.memSobolev_toDistr)
  have hB : convectiveCLM (by exact_mod_cast hs0) u w = w' := by
    refine ext ?_
    rw [hw'N, ← toTemperedDistribution_inclusionLp h0,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [coeFn_inclusionLp_convectiveCLM_ae_eq hs0 hu hw, hf.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hB, ← Real.coe_toNNReal K hK0]
  exact hbound

/-- **The `L²` pairing of a tail with the convective term.** For `s > d / 2`, `0 ≤ t`, `0 ≤ N`,
`u, w ∈ Hˢ` and `v ∈ Hᵗ`,
`|Re ⟪v - P_N v, (u · ∇) P_N w⟫₂| ≤ ‖B‖ ⟨N⟩^{1-t} ‖u‖_{Hˢ} ‖w‖_{Hˢ} ‖v‖_{Hᵗ}`, where
`⟨N⟩ = (1 + N²)^{1/2}` and `B` is the convective term: `‖v - P_N v‖₂ ≤ ⟨N⟩^{-t} ‖v‖_{Hᵗ}` and
`‖P_N w‖_{H^{s+1}} ≤ ⟨N⟩ ‖w‖_{Hˢ}`. -/
theorem abs_re_inner_inclusionLp_sub_truncationCLM_convectiveCLM_le
    (hs : (finrank ℝ E : ℝ) < 2 * s) (ht : 0 ≤ t) {N : ℝ} (hN : 0 ≤ N) (u w : H^{s}(E, E_ℂ))
    (v : H^{t}(E, E_ℂ)) :
    |(⟪inclusionLp (p := 2) ht (v - truncationCLM N t t v),
      inclusionLp (nonneg_of_finrank_lt_two_mul hs)
        (convectiveCLM hs u (truncationCLM N (s + 1) s w))⟫_ℂ).re| ≤
      ‖convectiveCLM (E := E) hs‖ * ((1 + N ^ 2) ^ ((1 - t) / 2) * ‖u‖ * ‖w‖ * ‖v‖) := by
  have h0 := nonneg_of_finrank_lt_two_mul hs
  set B := convectiveCLM (E := E) hs
  have h₁ := norm_inclusionLp_sub_truncationCLM_le ht hN v
  have h₂ : ‖inclusionLp (p := 2) h0 (B u (truncationCLM N (s + 1) s w))‖ ≤
      ‖B‖ * ‖u‖ * ((1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖w‖) := by
    refine (norm_inclusionLp_apply_le h0 _).trans ((B.le_opNorm₂ _ _).trans ?_)
    gcongr
    simpa only [add_sub_cancel_left] using
      norm_truncationCLM_apply_le (r := s + 1) (by linarith) N w
  have hρ : (1 + N ^ 2) ^ (-t / 2) * (1 + N ^ 2) ^ ((1 : ℝ) / 2) =
      (1 + N ^ 2) ^ ((1 - t) / 2) := by
    rw [← Real.rpow_add (by positivity), ← add_div, neg_add_eq_sub]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc _ ≤ (1 + N ^ 2) ^ (-t / 2) * ‖v‖ * (‖B‖ * ‖u‖ * ((1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖w‖)) := by
        gcongr
    _ = ‖B‖ * ((1 + N ^ 2) ^ (-t / 2) * (1 + N ^ 2) ^ ((1 : ℝ) / 2) * ‖u‖ * ‖w‖ * ‖v‖) := by
        ring
    _ = _ := by rw [hρ]

end BesselPotentialSpace
