/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Truncated.Convective
import TauCeti.Analysis.Calculus.Deriv.Norm.Sq
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.Gronwall.Power
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation.BandLimited
import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation.Complexification

/-!
# The Fourier-truncated Euler and Navier–Stokes equations

Let `s > d / 2 + 1`, where `d` is the dimension of `E`, and `ν ≥ 0`. The **Fourier-truncated
Navier–Stokes equations** (the truncated Euler equations for `ν = 0`) are the ordinary differential
equation

`u' = -P_N ℙ ((u · ∇) P_N u) + ν Δ_N u`

in `Hˢ(E; E_ℂ)` for band-limited real solenoidal fields `u`, where `P_N` keeps the frequencies
`‖ξ‖ ≤ N` (`BesselPotentialSpace.truncationCLM`), `ℙ` is the Leray projection, `Δ_N = P_N Δ` and
the convective term `(u · ∇) v` takes the lift `P_N u ∈ H^{s+1}` of `u`
(`BesselPotentialSpace.convectiveCLM`). The band-limited real solenoidal fields are the range of
the projection `S_N = P_N ℙ R` (`BesselPotentialSpace.truncatedSolenoidalRealProjectionCLM`), `R`
the real part.

For every such initial field `u₀` the equation has a solution on `[0, T]` whenever
`2 C T ‖u₀‖_{Hˢ} ≤ 1`, with `‖u(t)‖_{Hˢ} ≤ ‖u₀‖ / (1 - C t ‖u₀‖) ≤ 2 ‖u₀‖`, where the constant `C`
depends only on `s` and `E`: not on `N`, `ν` or `u₀`
(`TauCeti.exists_isTruncatedNavierStokesSolution`). This is the energy estimate
`|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C ‖u‖³` for band-limited real solenoidal fields
(`exists_abs_re_inner_convectiveCLM_le_of_truncatedSolenoidalRealProjectionCLM_eq` in the namespace
`BesselPotentialSpace`), with the dissipation `Re ⟪Δ_N u, u⟫ ≤ 0`, integrated by the Riccati
comparison.

## Main declarations

* `BesselPotentialSpace.truncatedSolenoidalRealProjectionCLM N s`: the projection `S_N = P_N ℙ R`
  onto the band-limited real solenoidal fields.
* `TauCeti.truncatedNavierStokesField hs ν N u`: the right-hand side
  `-P_N ℙ ((u · ∇) P_N u) + ν Δ_N u`.
* `TauCeti.IsTruncatedNavierStokesSolution hs ν N T u`: `u` is a band-limited real solenoidal
  solution of the truncated equations on `[0, T]`.
* `TauCeti.exists_isTruncatedNavierStokesSolution`: existence on `[0, T]`, `2 C T ‖u₀‖ ≤ 1`, with
  the Riccati bound, uniformly in `N` and `ν`.
* `TauCeti.exists_norm_truncationCLM_le_of_isTruncatedNavierStokesSolution`: persistence of
  `H^{s+1}` regularity, `‖P_N u(t)‖_{H^{s+1}} ≤ ‖P_N u(0)‖_{H^{s+1}} e^{C M t}` when
  `‖u‖_{Hˢ} ≤ M`, uniformly in `N` and `ν`.
* `TauCeti.exists_norm_le_mul_exp_integral_of_isTruncatedNavierStokesSolution`: the energy estimate
  `‖u(t)‖_{Hˢ} ≤ ‖u(0)‖_{Hˢ} exp (C ∫₀ᵗ K)` when `‖∇u(τ)‖_∞ ≤ K τ`, uniformly in `N` and `ν`.

## Implementation notes

The field is only locally Lipschitz. The solution is the global solution
`ODE.nonautonomousSolution` of the globally Lipschitz field
`u ↦ S_N (-(πu · ∇) P_N πu + ν Δ_N u)`, where `π` is the radial retraction onto the ball of radius
`2 ‖u₀‖ + 1` (`TauCeti.radialRetraction`). Its derivative lies in the range of `S_N`, so it stays
there, the energy estimate holds for it and keeps it inside the ball up to time `T`, where it solves
the truncated equations. Since `S_N` contains the real part, no separate argument is needed for the
realness of the solution.

## References

* T. Kato, *Nonstationary flows of viscous and ideal fluids in `ℝ³`*, J. Funct. Anal. **9** (1972),
  296–305 (local existence in `Hˢ` by approximation, energy estimate and Riccati bound).
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2 (the approximating ODEs on Banach spaces, uniform energy estimates and the
  Riccati comparison).
* T. Tao, *254A, Notes 3: Local well-posedness for the Euler equations*, 2019 (the
  Fourier-truncated Euler equations as the approximating ODEs, and persistence of regularity).
-/

public section

noncomputable section

open MeasureTheory Module Set Filter Topology WithLp
open scoped BesselPotentialSpace InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r s : ℝ}

namespace BesselPotentialSpace

open TauCeti

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### Band-limited real solenoidal fields -/

/-- The projection `S_N = P_N ℙ R` of `Hˢ(E; E_ℂ)` onto the **band-limited real solenoidal
fields**: the real part `R`, followed by the Leray projection `ℙ` and the truncation `P_N` to the
frequencies `‖ξ‖ ≤ N`. The three commute, so `S_N` is a projection
(`BesselPotentialSpace.truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM`)
whose range consists of the fields fixed by each of them
(`BesselPotentialSpace.truncatedSolenoidalRealProjectionCLM_eq_self_iff`). -/
def truncatedSolenoidalRealProjectionCLM (N s : ℝ) : H^{s}(E, E_ℂ) →L[ℝ] H^{s}(E, E_ℂ) :=
  ((truncationCLM N s s).restrictScalars ℝ ∘L (lerayProjectionCLM s).restrictScalars ℝ) ∘L
    complexRealPartCLM E s

theorem truncatedSolenoidalRealProjectionCLM_apply (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    truncatedSolenoidalRealProjectionCLM N s u =
      truncationCLM N s s (lerayProjectionCLM s (complexRealPartCLM E s u)) :=
  (rfl)

@[simp]
theorem truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM (N : ℝ)
    (u : H^{s}(E, E_ℂ)) :
    truncatedSolenoidalRealProjectionCLM N s (truncatedSolenoidalRealProjectionCLM N s u) =
      truncatedSolenoidalRealProjectionCLM N s u := by
  simp only [truncatedSolenoidalRealProjectionCLM_apply, ← truncationCLM_complexRealPartCLM,
    ← lerayProjectionCLM_complexRealPartCLM, lerayProjectionCLM_truncationCLM,
    truncationCLM_truncationCLM, lerayProjectionCLM_lerayProjectionCLM,
    complexRealPartCLM_complexRealPartCLM]

/-- A field is band-limited, real and solenoidal exactly when `S_N` fixes it. -/
theorem truncatedSolenoidalRealProjectionCLM_eq_self_iff {N : ℝ} {u : H^{s}(E, E_ℂ)} :
    truncatedSolenoidalRealProjectionCLM N s u = u ↔
      truncationCLM N s s u = u ∧ lerayProjectionCLM s u = u ∧ complexConjCLM E s u = u := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hN, hP, hc⟩ ↦ ?_⟩
  · rw [← h, truncatedSolenoidalRealProjectionCLM_apply, truncationCLM_truncationCLM]
  · rw [← h, truncatedSolenoidalRealProjectionCLM_apply, lerayProjectionCLM_truncationCLM,
      lerayProjectionCLM_lerayProjectionCLM]
  · refine complexRealPartCLM_eq_self_iff.1 ?_
    rw [← h]
    simp only [truncatedSolenoidalRealProjectionCLM_apply, ← truncationCLM_complexRealPartCLM,
      ← lerayProjectionCLM_complexRealPartCLM, complexRealPartCLM_complexRealPartCLM]
  · rw [truncatedSolenoidalRealProjectionCLM_apply, complexRealPartCLM_eq_self_iff.2 hc, hP, hN]

/-- On real solenoidal fields the projection `S_N` is the truncation `P_N`. -/
theorem truncatedSolenoidalRealProjectionCLM_eq_truncationCLM {N : ℝ} {u : H^{s}(E, E_ℂ)}
    (hP : lerayProjectionCLM s u = u) (hc : complexConjCLM E s u = u) :
    truncatedSolenoidalRealProjectionCLM N s u = truncationCLM N s s u := by
  rw [truncatedSolenoidalRealProjectionCLM_apply, complexRealPartCLM_eq_self_iff.2 hc, hP]

/-- A band-limited real solenoidal field at level `M` is one at every level `N ≥ M`. -/
theorem truncatedSolenoidalRealProjectionCLM_eq_of_le {M N : ℝ} (h : M ≤ N)
    {u : H^{s}(E, E_ℂ)} (hu : truncatedSolenoidalRealProjectionCLM M s u = u) :
    truncatedSolenoidalRealProjectionCLM N s u = u := by
  obtain ⟨hM, hP, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  exact truncatedSolenoidalRealProjectionCLM_eq_self_iff.2 ⟨truncationCLM_eq_of_le h hM, hP, hc⟩

/-- For `s, r > d / 2`, the lift `P_N u ∈ Hʳ` of a band-limited real solenoidal field `u ∈ Hˢ`
has the real continuous representative of `u`. -/
theorem toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq
    (hs : (finrank ℝ E : ℝ) < 2 * s) (hr : (finrank ℝ E : ℝ) < 2 * r) {N : ℝ}
    {u : H^{s}(E, E_ℂ)} (hu : truncatedSolenoidalRealProjectionCLM N s u = u) (x : E) :
    toZeroAtInfty hr (truncationCLM N r s u) x =
      complexificationOfRealₗᵢ E (complexificationReCLM E (toZeroAtInfty hs u x)) := by
  obtain ⟨hN, -, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  rw [toZeroAtInfty_truncationCLM_of_eq hN hs]
  exact toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs hc x

/-- `S_N` is symmetric for the real inner product `Re ⟪·, ·⟫`. -/
theorem re_inner_truncatedSolenoidalRealProjectionCLM_left (N : ℝ) (z w : H^{s}(E, E_ℂ)) :
    (⟪truncatedSolenoidalRealProjectionCLM N s z, w⟫_ℂ).re =
      (⟪z, truncatedSolenoidalRealProjectionCLM N s w⟫_ℂ).re := by
  rw [truncatedSolenoidalRealProjectionCLM_apply, inner_truncationCLM_left,
    inner_lerayProjectionCLM_left,
    re_inner_complexRealPartCLM_left, truncatedSolenoidalRealProjectionCLM_apply,
    lerayProjectionCLM_truncationCLM, lerayProjectionCLM_complexRealPartCLM,
    truncationCLM_complexRealPartCLM]

/-- `S_N` does not increase norms. -/
theorem norm_truncatedSolenoidalRealProjectionCLM_apply_le (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    ‖truncatedSolenoidalRealProjectionCLM N s u‖ ≤ ‖u‖ := by
  rw [truncatedSolenoidalRealProjectionCLM_apply]
  exact (norm_truncationCLM_apply_le_of_le le_rfl N _).trans
    ((norm_lerayProjectionCLM_apply_le _).trans (norm_complexRealPartCLM_apply_le u))

/-- The truncated Laplacian commutes with `S_N`. -/
theorem laplacianTruncationCLM_truncatedSolenoidalRealProjectionCLM (N M : ℝ) (u : H^{s}(E, E_ℂ)) :
    laplacianTruncationCLM N s (truncatedSolenoidalRealProjectionCLM M s u) =
      truncatedSolenoidalRealProjectionCLM M s (laplacianTruncationCLM N s u) := by
  rw [truncatedSolenoidalRealProjectionCLM_apply, truncatedSolenoidalRealProjectionCLM_apply,
    laplacianTruncationCLM_truncationCLM,
    lerayProjectionCLM_eq_fourierOperatorMultiplierCLM,
    ← fourierOperatorMultiplierCLM_laplacianTruncationCLM,
    laplacianTruncationCLM_complexRealPartCLM]

/-- **The projections drop out and the viscous term dissipates.** For a band-limited real
solenoidal field `e` and `ν ≥ 0`, pairing `e` with `-P_N ℙ z + ν Δ_N e` gives at most
`-Re ⟪e, z⟫`. This is the step shared by the energy estimates for the truncated equations. -/
theorem re_inner_neg_truncationCLM_lerayProjectionCLM_add_smul_laplacianTruncationCLM_le
    {ν N : ℝ} (hν : 0 ≤ ν) {e : H^{s}(E, E_ℂ)} (he : truncatedSolenoidalRealProjectionCLM N s e = e)
    (z : H^{s}(E, E_ℂ)) :
    (⟪e, -truncationCLM N s s (lerayProjectionCLM s z) +
      (ν : ℂ) • laplacianTruncationCLM N s e⟫_ℂ).re ≤ -(⟪e, z⟫_ℂ).re := by
  obtain ⟨hN, hP, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 he
  have hΔ : (⟪e, (ν : ℂ) • laplacianTruncationCLM N s e⟫_ℂ).re ≤ 0 := by
    rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
    exact mul_nonpos_of_nonneg_of_nonpos hν (re_inner_laplacianTruncationCLM_self_nonpos _ _)
  rw [inner_add_right, inner_neg_right, ← inner_truncationCLM_left, hN,
    ← inner_lerayProjectionCLM_left, hP, Complex.add_re, Complex.neg_re]
  linarith

/-! ### The energy estimate -/

/-- **The energy estimate for band-limited real solenoidal fields.** Let `s > d / 2 + 1`. There is
`C` such that `|Re ⟪(u · ∇) P_N u, u⟫_{Hˢ}| ≤ C ‖u‖³` for every `N` and every band-limited real
solenoidal field `u ∈ Hˢ`. -/
theorem exists_abs_re_inner_convectiveCLM_le_of_truncatedSolenoidalRealProjectionCLM_eq
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {N : ℝ} {u : H^{s}(E, E_ℂ)}, truncatedSolenoidalRealProjectionCLM N s u = u →
      |(⟪convectiveCLM (by exact_mod_cast (by linarith : (finrank ℝ E : ℝ) < 2 * s)) u
        (truncationCLM N (s + 1) s u), u⟫_ℂ).re| ≤ C * ‖u‖ ^ 3 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_re_inner_convectiveCLM_le hs
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun {N u} hu ↦ ?_⟩
  obtain ⟨hN, hP, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hc
  calc _ ≤ C₁ * (C₂ * ‖u‖) * ‖u‖ ^ 2 :=
        h₁ hN hU (h₂ hU) (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hU hP)
    _ = C₁ * C₂ * ‖u‖ ^ 3 := by ring

end BesselPotentialSpace

namespace TauCeti

open BesselPotentialSpace

local notation "E_ℂ" => WithLp 2 (Complexification E)

/-! ### The truncated equations -/

variable (hs : (finrank ℝ E : ℝ) < 2 * s)

/-- The right-hand side `-P_N ℙ ((u · ∇) P_N u) + ν Δ_N u` of the **Fourier-truncated
Navier–Stokes equations**, the truncated Euler equations for `ν = 0`. -/
def truncatedNavierStokesField (ν N : ℝ) (u : H^{s}(E, E_ℂ)) : H^{s}(E, E_ℂ) :=
  -truncationCLM N s s (lerayProjectionCLM s (convectiveCLM hs u (truncationCLM N (s + 1) s u))) +
    (ν : ℂ) • laplacianTruncationCLM N s u

theorem truncatedNavierStokesField_def (ν N : ℝ) (u : H^{s}(E, E_ℂ)) :
    truncatedNavierStokesField hs ν N u = -truncationCLM N s s
      (lerayProjectionCLM s (convectiveCLM hs u (truncationCLM N (s + 1) s u))) +
        (ν : ℂ) • laplacianTruncationCLM N s u :=
  (rfl)

/-- `u` is a **solution of the Fourier-truncated Navier–Stokes equations** on `[0, T]`: a
band-limited real solenoidal field (`S_N u = u`) with derivative
`u' = -P_N ℙ ((u · ∇) P_N u) + ν Δ_N u` within `[0, T]` at every time of `[0, T]`, so only the
values of `u` on `[0, T]` matter. -/
structure IsTruncatedNavierStokesSolution (ν N T : ℝ) (u : ℝ → H^{s}(E, E_ℂ)) : Prop where
  truncatedSolenoidalRealProjectionCLM_eq : ∀ t ∈ Icc 0 T,
    truncatedSolenoidalRealProjectionCLM N s (u t) = u t
  hasDerivWithinAt : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt u (truncatedNavierStokesField hs ν N (u t)) (Icc 0 T) t

/-- The globally Lipschitz field `u ↦ S_N (-(πu · ∇) P_N πu + ν Δ_N u)`, where `π` is the radial
retraction onto the ball of radius `ρ`. -/
private def clampedField (ν N ρ : ℝ) (u : H^{s}(E, E_ℂ)) : H^{s}(E, E_ℂ) :=
  truncatedSolenoidalRealProjectionCLM N s (-convectiveCLM hs (radialRetraction ρ u)
    (truncationCLM N (s + 1) s (radialRetraction ρ u)) +
      ((ν : ℂ) • laplacianTruncationCLM N s) u)

private theorem truncatedSolenoidalRealProjectionCLM_clampedField (ν N ρ : ℝ)
    (u : H^{s}(E, E_ℂ)) :
    truncatedSolenoidalRealProjectionCLM N s (clampedField hs ν N ρ u) =
      clampedField hs ν N ρ u := by
  rw [clampedField, truncatedSolenoidalRealProjectionCLM_truncatedSolenoidalRealProjectionCLM]

/-- The clamped field is Lipschitz: on the ball of radius `ρ` the quadratic part
`a ↦ (a · ∇) P_N a` has Lipschitz constant `2 ‖B‖ ‖P_N‖ ρ`, `B` the convective term, and the
retraction onto the ball is `2`-Lipschitz. -/
private theorem lipschitzWith_clampedField (ν N : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K, LipschitzWith K (clampedField hs ν N ρ) := by
  set B := convectiveCLM (E := E) hs
  set L := truncationCLM (E := E) (F := E_ℂ) N (s + 1) s
  set D := (ν : ℂ) • laplacianTruncationCLM (E := E) (F := E_ℂ) N s
  refine ⟨_, LipschitzWith.of_dist_le' (K := ‖truncatedSolenoidalRealProjectionCLM (E := E) N s‖ *
    (4 * ‖B‖ * ‖L‖ * ρ + ‖D‖)) fun u v ↦ ?_⟩
  set a := radialRetraction ρ u
  set b := radialRetraction ρ v
  have ha : ‖a‖ ≤ ρ := (norm_radialRetraction hρ.le u).trans_le (min_le_right _ _)
  have hb : ‖b‖ ≤ ρ := (norm_radialRetraction hρ.le v).trans_le (min_le_right _ _)
  have hab : ‖a - b‖ ≤ 2 * ‖u - v‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_radialRetraction (E := H^{s}(E, E_ℂ)) hρ.le).dist_le_mul u v
  have key : -B a (L a) + D u - (-B b (L b) + D v) =
      -(B (a - b) (L a) + B b (L (a - b))) + D (u - v) := by
    simp only [map_sub, sub_apply]
    abel
  rw [dist_eq_norm, dist_eq_norm, clampedField, clampedField, ← map_sub, key, mul_assoc]
  refine ((truncatedSolenoidalRealProjectionCLM N s).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc _ ≤ ‖B‖ * ‖a - b‖ * (‖L‖ * ‖a‖) + ‖B‖ * ‖b‖ * (‖L‖ * ‖a - b‖) + ‖D‖ * ‖u - v‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le
          ((norm_add_le _ _).trans (add_le_add ?_ ?_))) (D.le_opNorm _))
        · exact (B.le_opNorm₂ _ _).trans (by gcongr; exact L.le_opNorm _)
        · exact (B.le_opNorm₂ _ _).trans (by gcongr; exact L.le_opNorm _)
    _ ≤ ‖B‖ * (2 * ‖u - v‖) * (‖L‖ * ρ) + ‖B‖ * ρ * (‖L‖ * (2 * ‖u - v‖)) + ‖D‖ * ‖u - v‖ := by
        gcongr
    _ = (4 * ‖B‖ * ‖L‖ * ρ + ‖D‖) * ‖u - v‖ := by ring

/-- The clamped field pairs with a band-limited real solenoidal field `u` at most as
`|Re ⟪(u · ∇) P_N u, u⟫|`. -/
private theorem re_inner_clampedField_le {ν : ℝ} (hν : 0 ≤ ν) (N : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {u : H^{s}(E, E_ℂ)} (hu : truncatedSolenoidalRealProjectionCLM N s u = u) :
    (⟪clampedField hs ν N ρ u, u⟫_ℂ).re ≤
      |(⟪convectiveCLM hs u (truncationCLM N (s + 1) s u), u⟫_ℂ).re| := by
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ radialRetraction ρ u = c • u :=
    ⟨_, le_min zero_le_one (div_nonneg hρ.le (norm_nonneg u)), min_le_left _ _,
      radialRetraction_def ρ u⟩
  have hc' : radialRetraction ρ u = (c : ℂ) • u := hc.trans (real_smul_eq_coe_smul c u)
  have hΔ := re_inner_laplacianTruncationCLM_self_nonpos N u
  rw [clampedField, re_inner_truncatedSolenoidalRealProjectionCLM_left, hu, hc']
  simp only [map_smul, smul_apply, smul_smul, inner_add_left, inner_neg_left,
    inner_smul_left, Complex.add_re, Complex.neg_re, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  set X := (⟪convectiveCLM hs u (truncationCLM N (s + 1) s u), u⟫_ℂ).re
  have hcc : c * c ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hc0 hc0) (by linarith [neg_abs_le X] : 0 ≤ |X| + X),
    mul_nonneg (sub_nonneg.2 hcc) (abs_nonneg X), mul_nonneg hν (neg_nonneg.2 hΔ)]

/-- Inside the ball, the clamped field is the truncated field. -/
private theorem clampedField_eq_truncatedNavierStokesField {ν N ρ : ℝ} {u : H^{s}(E, E_ℂ)}
    (hu : truncatedSolenoidalRealProjectionCLM N s u = u) (hr : radialRetraction ρ u = u) :
    clampedField hs ν N ρ u = truncatedNavierStokesField hs ν N u := by
  obtain ⟨-, -, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  have hB : complexRealPartCLM E s (convectiveCLM hs u (truncationCLM N (s + 1) s u)) =
      convectiveCLM hs u (truncationCLM N (s + 1) s u) :=
    complexRealPartCLM_eq_self_iff.2 (complexConjCLM_convectiveCLM hs hc
      (by rw [← truncationCLM_complexConjCLM, hc]))
  rw [clampedField, truncatedNavierStokesField_def, hr, map_add, map_neg, smul_apply,
    ← real_smul_eq_coe_smul, map_smul,
    ← laplacianTruncationCLM_truncatedSolenoidalRealProjectionCLM, hu, real_smul_eq_coe_smul,
    truncatedSolenoidalRealProjectionCLM_apply, hB]

/-- A solution of the clamped equation that starts in the range of `S_N` stays there, since its
derivative lies in that range. -/
private theorem truncatedSolenoidalRealProjectionCLM_eq_of_hasDerivAt {ν N ρ : ℝ}
    {u : ℝ → H^{s}(E, E_ℂ)}
    (hu : ∀ t, HasDerivAt u (clampedField hs ν N ρ (u t)) t)
    (h0 : truncatedSolenoidalRealProjectionCLM N s (u 0) = u 0) (t : ℝ) :
    truncatedSolenoidalRealProjectionCLM N s (u t) = u t := by
  have he (τ : ℝ) :
      HasDerivAt (fun τ ↦ u τ - truncatedSolenoidalRealProjectionCLM N s (u τ)) 0 τ := by
    refine ((hu τ).sub ((truncatedSolenoidalRealProjectionCLM N s).hasFDerivAt.comp_hasDerivAt τ
      (hu τ))).congr_deriv ?_
    rw [truncatedSolenoidalRealProjectionCLM_clampedField, sub_self]
  have h := is_const_of_deriv_eq_zero (fun τ ↦ (he τ).differentiableAt) (fun τ ↦ (he τ).deriv) t 0
  beta_reduce at h
  rw [h0, sub_self] at h
  exact (sub_eq_zero.1 h).symm

/-- **The Riccati bound for the clamped equation.** If `|Re ⟪(u · ∇) P_N u, u⟫| ≤ C ‖u‖³` on the
range of `S_N`, a solution of the clamped equation in that range satisfies
`‖u(t)‖ ≤ ‖u(0)‖ / (1 - C t ‖u(0)‖)` while `C t ‖u(0)‖ ≤ 1 / 2`. -/
private theorem norm_le_of_hasDerivAt_clampedField {C ν N ρ : ℝ} (hν : 0 ≤ ν) (hρ : 0 < ρ)
    (hE : ∀ {u : H^{s}(E, E_ℂ)}, truncatedSolenoidalRealProjectionCLM N s u = u →
      |(⟪convectiveCLM hs u (truncationCLM N (s + 1) s u), u⟫_ℂ).re| ≤ C * ‖u‖ ^ 3)
    {u : ℝ → H^{s}(E, E_ℂ)} (hu : ∀ t, HasDerivAt u (clampedField hs ν N ρ (u t)) t)
    (hS : ∀ t, truncatedSolenoidalRealProjectionCLM N s (u t) = u t) {t : ℝ} (ht : 0 ≤ t)
    (hCt : C * t * ‖u 0‖ ≤ 1 / 2) : ‖u t‖ ≤ ‖u 0‖ / (1 - C * t * ‖u 0‖) := by
  have hhalf {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ ((1 : ℝ) / 2) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hthree {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ ((1 : ℝ) / 2 + 1) = a ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  -- `‖u‖²` has derivative `2 Re ⟪u, G u⟫ ≤ 2 C ‖u‖³`.
  have hy' (τ : ℝ) : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2)
      (2 * (⟪u τ, clampedField hs ν N ρ (u τ)⟫_ℂ).re) τ :=
    hasDerivWithinAt_univ.1 ((hu τ).hasDerivWithinAt.norm_sq_re_inner ℂ)
  have hle (τ : ℝ) : 2 * (⟪u τ, clampedField hs ν N ρ (u τ)⟫_ℂ).re ≤
      2 * C * (‖u τ‖ ^ 2) ^ ((1 : ℝ) / 2 + 1) := by
    rw [hthree (norm_nonneg _), ← inner_conj_symm, Complex.conj_re]
    have := (re_inner_clampedField_le hs hν N hρ (hS τ)).trans (hE (hS τ))
    linarith
  have h := rpow_le_div_one_sub_of_deriv_le_mul_rpow (y := fun τ ↦ ‖u τ‖ ^ 2)
    (y' := fun τ ↦ 2 * (⟪u τ, clampedField hs ν N ρ (u τ)⟫_ℂ).re) (C := 2 * C) (q := 1 / 2) ht
    (by norm_num) (fun τ _ ↦ (hy' τ).continuousAt.continuousWithinAt) (fun τ _ ↦ by positivity)
    (fun τ _ ↦ (hy' τ).hasDerivWithinAt) (fun τ _ ↦ hle τ)
    (by rw [hhalf (norm_nonneg _)]; linarith)
  beta_reduce at h
  rwa [hhalf (norm_nonneg _), hhalf (norm_nonneg _),
    show 1 / 2 * (2 * C) * (t - 0) * ‖u 0‖ = C * t * ‖u 0‖ by ring] at h

omit hs in
/-- **Existence for the Fourier-truncated Navier–Stokes equations, uniformly in `N` and `ν`.** Let
`s > d / 2 + 1`. There is `C ≥ 0` such that for every `ν ≥ 0`, every `N` and every band-limited real
solenoidal `u₀ ∈ Hˢ`, the truncated equations have a solution `u` on `[0, T]` with `u(0) = u₀`
whenever `2 C T ‖u₀‖ ≤ 1`, and it satisfies the Riccati bound
`‖u(t)‖ ≤ ‖u₀‖ / (1 - C t ‖u₀‖) ≤ 2 ‖u₀‖`. -/
theorem exists_isTruncatedNavierStokesSolution (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν : ℝ}, 0 ≤ ν → ∀ (N : ℝ) {u₀ : H^{s}(E, E_ℂ)},
      truncatedSolenoidalRealProjectionCLM N s u₀ = u₀ → ∀ {T : ℝ}, 2 * C * T * ‖u₀‖ ≤ 1 →
        ∃ u : ℝ → H^{s}(E, E_ℂ), u 0 = u₀ ∧ IsTruncatedNavierStokesSolution (by linarith) ν N T u ∧
          ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖u₀‖ / (1 - C * t * ‖u₀‖) ∧ ‖u t‖ ≤ 2 * ‖u₀‖ := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hE⟩ :=
    exists_abs_re_inner_convectiveCLM_le_of_truncatedSolenoidalRealProjectionCLM_eq hs
  refine ⟨C, hC, fun {ν} hν N u₀ hu₀ T hT ↦ ?_⟩
  have hρ : 0 < 2 * ‖u₀‖ + 1 := by positivity
  obtain ⟨K, hK⟩ := lipschitzWith_clampedField hs0 ν N hρ
  -- The global solution of the clamped equation.
  set u := ODE.nonautonomousSolution (fun _ ↦ clampedField hs0 ν N (2 * ‖u₀‖ + 1))
    (fun _ ↦ continuous_const) (fun _ ↦ hK) 0 u₀
  have hu (t : ℝ) : HasDerivAt u (clampedField hs0 ν N (2 * ‖u₀‖ + 1) (u t)) t :=
    ODE.hasDerivAt_nonautonomousSolution _ _ _ 0 u₀ t
  have hu0 : u 0 = u₀ := ODE.nonautonomousSolution_self _ _ _ 0 u₀
  have hS := truncatedSolenoidalRealProjectionCLM_eq_of_hasDerivAt hs0 hu (by rw [hu0]; exact hu₀)
  have hCt (t : ℝ) (ht : t ∈ Icc 0 T) : C * t * ‖u₀‖ ≤ 1 / 2 := by
    have : 2 * C * t * ‖u₀‖ ≤ 2 * C * T * ‖u₀‖ := by gcongr; exact ht.2
    linarith
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t‖ ≤ ‖u₀‖ / (1 - C * t * ‖u₀‖) := by
    simpa only [hu0] using norm_le_of_hasDerivAt_clampedField hs0 hν hρ (hE (N := N)) hu hS ht.1
      (by rw [hu0]; exact hCt t ht)
  have hbound2 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t‖ ≤ 2 * ‖u₀‖ := by
    refine (hbound t ht).trans ?_
    rw [div_le_iff₀ (by linarith [hCt t ht])]
    nlinarith [norm_nonneg u₀, hCt t ht]
  -- Up to time `T` the solution stays in the ball, where the clamped field is the truncated one.
  refine ⟨u, hu0, ⟨fun t _ ↦ hS t, fun t ht ↦ (hu t).hasDerivWithinAt.congr_deriv ?_⟩,
    fun t ht ↦ ⟨hbound t ht, hbound2 t ht⟩⟩
  exact clampedField_eq_truncatedNavierStokesField hs0 (hS t)
    (radialRetraction_of_norm_le (by linarith [hbound2 t ht]))

/-! ### Persistence of `H^{s+1}` regularity -/

/-- The lift `P_N : Hˢ → H^{s+1}` of the convective term of a band-limited real solenoidal field
`u` is the truncation of the convective term of order `s + 1` of its lift `w = P_N u`: both
convective terms are the complexification of `x ↦ ∇U(x) U(x)`, `U` the real field of `u`. -/
private theorem truncationCLM_convectiveCLM {N : ℝ} {u : H^{s}(E, E_ℂ)}
    (hu : truncatedSolenoidalRealProjectionCLM N s u = u) :
    truncationCLM N (s + 1) s (convectiveCLM hs u (truncationCLM N (s + 1) s u)) =
      truncationCLM N (s + 1) (s + 1) (convectiveCLM (s := s + 1) (by linarith)
        (truncationCLM N (s + 1) s u)
        (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u))) := by
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  have hs₂ : (finrank ℝ E : ℝ) < 2 * (s + 1 + 1) := by linarith
  obtain ⟨-, -, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs hc
  have hw := toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs hs₁ hu
  have hLw (x : E) : toZeroAtInfty hs₂
      (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)) x =
        complexificationOfRealₗᵢ E (complexificationReCLM E (toZeroAtInfty hs u x)) := by
    rw [truncationCLM_truncationCLM]
    exact toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs hs₂ hu x
  refine ext (toDistr_truncationCLM_eq_of_toDistr_eq N ?_)
  rw [toDistr_eq_toDistr_iff_inclusionLp_ae_eq h0 (by linarith : (0 : ℝ) ≤ s + 1)]
  exact (coeFn_inclusionLp_convectiveCLM_ae_eq hs hU hw).trans
    (coeFn_inclusionLp_convectiveCLM_ae_eq hs₁ hw hLw).symm

omit hs in
/-- **The energy estimate one order up.** Let `s > d / 2 + 1`. There is `C` such that for every
`ν ≥ 0`, every `N` and every band-limited real solenoidal field `u ∈ Hˢ`, the `H^{s+1}` norm of the
lift `w = P_N u ∈ H^{s+1}` evolves under the truncated equations as
`Re ⟪P_N F(u), w⟫_{H^{s+1}} ≤ C ‖u‖_{Hˢ} ‖w‖²_{H^{s+1}}`, where `F` is the truncated field. -/
theorem exists_re_inner_truncationCLM_truncatedNavierStokesField_le
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N : ℝ} {u : H^{s}(E, E_ℂ)}, 0 ≤ ν →
      truncatedSolenoidalRealProjectionCLM N s u = u →
      (⟪truncationCLM N (s + 1) s (truncatedNavierStokesField (by linarith) ν N u),
        truncationCLM N (s + 1) s u⟫_ℂ).re ≤ C * ‖u‖ * ‖truncationCLM N (s + 1) s u‖ ^ 2 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have hs₁ : (finrank ℝ E : ℝ) < 2 * (s + 1) := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_re_inner_convectiveCLM_le (s := s + 1) (by linarith)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_fderiv_le_of_toZeroAtInfty_eq_complexificationOfReal
    (X := E) hs
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun {ν N u} hν hu ↦ ?_⟩
  obtain ⟨-, hP, hc⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 hu
  have hNw : truncationCLM N (s + 1) (s + 1) (truncationCLM N (s + 1) s u) =
      truncationCLM N (s + 1) s u :=
    truncationCLM_truncationCLM N u
  have hPw : lerayProjectionCLM (s + 1) (truncationCLM N (s + 1) s u) =
      truncationCLM N (s + 1) s u := by
    rw [lerayProjectionCLM_truncationCLM, hP]
  have hU := toZeroAtInfty_eq_complexificationOfReal_of_complexConjCLM_eq hs0 hc
  have hE := h₁ hNw
    (toZeroAtInfty_truncationCLM_of_truncatedSolenoidalRealProjectionCLM_eq hs0 hs₁ hu) (h₂ hU)
    (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs hU hP)
  have hΔ := re_inner_laplacianTruncationCLM_self_nonpos N (truncationCLM N (s + 1) s u)
  -- With `w = P_N u`, the truncated field is `P_N F(u) = -ℙ P_N ((w · ∇) P_N w) + ν Δ_N w`.
  have hF : truncationCLM N (s + 1) s (truncatedNavierStokesField (by linarith) ν N u) =
      -lerayProjectionCLM (s + 1) (truncationCLM N (s + 1) (s + 1)
        (convectiveCLM hs₁ (truncationCLM N (s + 1) s u)
          (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)))) +
        (ν : ℂ) • laplacianTruncationCLM N (s + 1) (truncationCLM N (s + 1) s u) := by
    rw [truncatedNavierStokesField_def, map_add, map_neg, map_smul, truncationCLM_truncationCLM,
      ← lerayProjectionCLM_truncationCLM, ← laplacianTruncationCLM_truncationCLM,
      truncationCLM_convectiveCLM hs0 hu]
  -- Since `ℙ w = w` and `P_N w = w`, the projections drop out of the convective pairing.
  have hB : ⟪lerayProjectionCLM (s + 1) (truncationCLM N (s + 1) (s + 1)
      (convectiveCLM hs₁ (truncationCLM N (s + 1) s u)
        (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)))),
        truncationCLM N (s + 1) s u⟫_ℂ =
      ⟪convectiveCLM hs₁ (truncationCLM N (s + 1) s u)
        (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)),
        truncationCLM N (s + 1) s u⟫_ℂ := by
    rw [inner_lerayProjectionCLM_left, hPw, inner_truncationCLM_left, hNw]
  simp only [hF, inner_add_left, inner_neg_left, hB, inner_smul_left, Complex.add_re,
    Complex.neg_re, Complex.conj_ofReal, Complex.re_ofReal_mul]
  calc _ ≤ |(⟪convectiveCLM hs₁ (truncationCLM N (s + 1) s u)
        (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)),
          truncationCLM N (s + 1) s u⟫_ℂ).re| := by
        nlinarith [neg_le_abs (⟪convectiveCLM hs₁ (truncationCLM N (s + 1) s u)
          (truncationCLM N (s + 1 + 1) (s + 1) (truncationCLM N (s + 1) s u)),
            truncationCLM N (s + 1) s u⟫_ℂ).re, mul_nonneg hν (neg_nonneg.2 hΔ)]
    _ ≤ C₁ * (C₂ * ‖u‖) * ‖truncationCLM N (s + 1) s u‖ ^ 2 := hE
    _ = C₁ * C₂ * ‖u‖ * ‖truncationCLM N (s + 1) s u‖ ^ 2 := by ring

omit hs in
/-- **Persistence of `H^{s+1}` regularity, uniformly in `N` and `ν`.** Let `s > d / 2 + 1`. There is
`C ≥ 0` such that every solution `u` of the truncated equations on `[0, T]`, `ν ≥ 0`, with
`‖u(t)‖_{Hˢ} ≤ M` satisfies `‖P_N u(t)‖_{H^{s+1}} ≤ ‖P_N u(0)‖_{H^{s+1}} e^{C M t}` on `[0, T]`. -/
theorem exists_norm_truncationCLM_le_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N T M : ℝ} {u : ℝ → H^{s}(E, E_ℂ)}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T u → (∀ t ∈ Icc 0 T, ‖u t‖ ≤ M) →
        ∀ t ∈ Icc 0 T, ‖truncationCLM N (s + 1) s (u t)‖ ≤
          ‖truncationCLM N (s + 1) s (u 0)‖ * Real.exp (C * M * t) := by
  obtain ⟨C, hC, hE⟩ := exists_re_inner_truncationCLM_truncatedNavierStokesField_le hs
  refine ⟨C, hC, fun {ν N T M u} hν hu hM t ht ↦ ?_⟩
  set L := (truncationCLM (E := E) (F := E_ℂ) N (s + 1) s).restrictScalars ℝ
  have hw (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ L (u τ))
      (L (truncatedNavierStokesField (by linarith) ν N (u τ))) (Icc 0 T) τ :=
    L.hasFDerivAt.comp_hasDerivWithinAt τ (hu.hasDerivWithinAt τ hτ)
  have hy (τ : ℝ) (hτ : τ ∈ Icc 0 T) : HasDerivWithinAt (fun τ ↦ ‖L (u τ)‖ ^ 2)
      (2 * (⟪L (truncatedNavierStokesField (by linarith) ν N (u τ)), L (u τ)⟫_ℂ).re)
        (Icc 0 T) τ := by
    rw [← inner_conj_symm, Complex.conj_re]
    exact (hw τ hτ).norm_sq_re_inner ℂ
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h := le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ 2 * C * M) ht.1
    (fun τ hτ ↦ (hy τ (hsub hτ)).continuousWithinAt.mono hsub) continuousOn_const
    intervalIntegrable_const
    (fun τ hτ ↦ (hy τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))) (fun τ hτ ↦ by
      have hτ' := hsub (Ioo_subset_Icc_self hτ)
      have h₁ := hE hν (hu.truncatedSolenoidalRealProjectionCLM_eq τ hτ')
      have h₂ : C * ‖u τ‖ * ‖L (u τ)‖ ^ 2 ≤ C * M * ‖L (u τ)‖ ^ 2 := by
        gcongr
        exact hM τ hτ'
      exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) zero_le_two).trans_eq (by ring))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  have hexp : Real.exp (C * M * t) ^ 2 = Real.exp (t * (2 * C * M)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hexp]
  exact h


omit hs in
/-- **The energy estimate for the truncated equations.** Let `s > d / 2 + 1`. There is `C ≥ 0` such
that every solution `v` of the truncated equations on `[0, T]`, `ν ≥ 0`, whose real fields `V τ`
satisfy `‖∇V(τ)‖ ≤ K τ` for a continuous `K`, has `‖v(t)‖ ≤ ‖v(0)‖ exp (C ∫₀ᵗ K)` on `[0, T]`,
uniformly in `N` and `ν`. -/
theorem exists_norm_le_mul_exp_integral_of_isTruncatedNavierStokesSolution
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) :
    ∃ C, 0 ≤ C ∧ ∀ {ν N T : ℝ} {v : ℝ → H^{s}(E, E_ℂ)} {V : ℝ → E → E} {K : ℝ → ℝ}, 0 ≤ ν →
      IsTruncatedNavierStokesSolution (by linarith) ν N T v →
      (∀ τ ∈ Icc 0 T, ∀ x, toZeroAtInfty (by linarith) (v τ) x =
        complexificationOfRealₗᵢ E (V τ x)) →
      ContinuousOn K (Icc 0 T) → (∀ τ ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (V τ) x‖ ≤ K τ) →
      ∀ t ∈ Icc 0 T, ‖v t‖ ≤ ‖v 0‖ * Real.exp (C * ∫ τ in 0..t, K τ) := by
  -- The argument of `exists_norm_truncationCLM_le_of_isTruncatedNavierStokesSolution`, with the
  -- constant coefficient `C M` replaced by the time-dependent gradient bound `C K`.
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  obtain ⟨C, hC, hE⟩ := exists_abs_re_inner_convectiveCLM_le hs
  refine ⟨C, hC, fun {ν N T v V K} hν hv hV hK hVK t ht ↦ ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  -- `‖v‖²` has derivative `2 Re ⟪v, F(v)⟫ ≤ 2 C K ‖v‖²`, where `F` is the truncated field.
  have hle (τ : ℝ) (hτ : τ ∈ Icc 0 T) : 2 * (⟪v τ, truncatedNavierStokesField hs0 ν N (v τ)⟫_ℂ).re ≤
      2 * (C * K τ) * ‖v τ‖ ^ 2 + 2 * 0 * ‖v τ‖ := by
    have he := hv.truncatedSolenoidalRealProjectionCLM_eq τ hτ
    obtain ⟨hN, hP, -⟩ := truncatedSolenoidalRealProjectionCLM_eq_self_iff.1 he
    set z := convectiveCLM hs0 (v τ) (truncationCLM N (s + 1) s (v τ))
    have hB : |(⟪z, v τ⟫_ℂ).re| ≤ C * K τ * ‖v τ‖ ^ 2 := hE hN (hV τ hτ) (hVK τ hτ)
      (trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self hs (hV τ hτ) hP)
    have hF := re_inner_neg_truncationCLM_lerayProjectionCLM_add_smul_laplacianTruncationCLM_le
      hν he z
    have hz : (⟪v τ, z⟫_ℂ).re = (⟪z, v τ⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [← truncatedNavierStokesField_def, hz] at hF
    linarith [neg_le_abs (⟪z, v τ⟫_ℂ).re]
  have h := le_mul_exp_integral_of_deriv_sq_le ht.1 (Y := fun τ ↦ ‖v τ‖) (c := 0)
    (K := fun τ ↦ C * K τ) (fun _ _ ↦ norm_nonneg _) ((hK.mono hsub).const_smul C)
    (fun τ hτ ↦ mul_nonneg hC ((norm_nonneg _).trans (hVK τ (hsub hτ) 0))) le_rfl
    (fun τ hτ ↦ ((hv.hasDerivWithinAt τ (hsub hτ)).norm_sq_re_inner ℂ).mono hsub)
    (fun τ hτ ↦ hle τ (hsub hτ))
  simpa only [zero_mul, add_zero, intervalIntegral.integral_const_mul] using h

end TauCeti
