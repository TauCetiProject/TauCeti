/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Complex
public import TauCeti.Analysis.Sobolev.BesselPotential.Complexification
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierOperatorMultiplier
public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
import TauCeti.Analysis.PDE.Incompressible.Solenoidal
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

/-!
# The Leray projection on the Bessel-potential spaces `Hˢ`

Let `E` be a finite-dimensional real inner product space with Lebesgue measure, and let
`E_ℂ = WithLp 2 (Complexification E)` be the Hilbert-space complexification of `E`. The complex
Leray projection `TauCeti.complexLerayProjection E` is the Fourier multiplier on `L²(E; E_ℂ)` with
the matrix symbol `P(ξ) = 1 - ξ ⊗ ξ / ‖ξ‖²` (`TauCeti.lerayProjectionSymbol`). This symbol is
bounded by `1`, so `ℙ` acts on the Hilbert Bessel-potential space `Hˢ(E; E_ℂ)` of every real order
`s`, including negative orders where the elements are genuine tempered distributions, as an
orthogonal projection of norm at most `1`, and it commutes with the Bessel potentials `J^r`.

`BesselPotentialSpace.lerayProjectionCLM s` is the operator-valued Fourier multiplier
`BesselPotentialSpace.fourierOperatorMultiplierCLM` with the symbol `P(ξ)`, that is the transport
of the complex Leray projection to `Hˢ(E; E_ℂ)` through the isometry `u ↦ J^s u` onto `L²`.

The operators of different orders are one operator: if `u ∈ Hˢ` and `v ∈ Hᵗ` are the same
tempered distribution, so are their projections
(`BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_of_toDistr_eq`), and on a square integrable
field the projection is the one on `L²`
(`BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_complexLerayProjection`). In particular the
projection of a real square integrable field, in any `Hˢ` containing it, is the real field
`ℙu` (`BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_compLpₗᵢ_lerayProjection`).

## Main declarations

* `BesselPotentialSpace.lerayProjectionCLM s : Hˢ(E; E_ℂ) →L[ℂ] Hˢ(E; E_ℂ)`, with
  `BesselPotentialSpace.norm_lerayProjectionCLM_le` (`‖ℙ‖ ≤ 1` for every real `s`) and
  `BesselPotentialSpace.isStarProjection_lerayProjectionCLM`.
* `BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_besselPotential`: `ℙ` commutes with the
  Bessel potential `J^r : Hˢ → H^{s - r}` for every real `r`, and more generally
  `ℙ J^r u = J^r ℙ u` whenever `J^r u` lies in some `Hᵗ`.
* `BesselPotentialSpace.lerayProjectionCLM_inclusion`: `ℙ` commutes with the inclusions
  `Hˢ ⊆ Hʳ`, `r ≤ s`, and `BesselPotentialSpace.inclusionLp_lerayProjectionCLM`: for `s ≥ 0` it
  commutes with the inclusion `Hˢ ⊆ L²`.
* `BesselPotentialSpace.lerayProjectionCLM_eq_self_iff` and
  `BesselPotentialSpace.lerayProjectionCLM_eq_zero_iff`: the solenoidal fields and the gradients of
  `Hˢ` on the Fourier side.
* `BesselPotentialSpace.lerayProjectionCLM_truncationCLM` and
  `BesselPotentialSpace.lerayProjectionCLM_complexConjCLM`: `ℙ` commutes with the Fourier
  truncations and with conjugation, so it maps real fields to real fields.
* `BesselPotentialSpace.trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self`: for
  `s > d / 2 + 1`, the real continuous representative of a field fixed by `ℙ` is divergence-free.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018 (the
  Leray projection as a Fourier multiplier, bounded on the Sobolev spaces).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, AMS, 2022, (1.42)–(1.43) (the symbol of `ℙ`).
-/

public section

noncomputable section

open MeasureTheory Module WithLp
open FourierTransform
open scoped ENNReal InnerProductSpace

namespace BesselPotentialSpace

open TauCeti TemperedDistribution
open scoped BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r s t : ℝ}

local notation "E_ℂ" => WithLp 2 (Complexification E)

variable (s) in
/-- The **Leray projection on the Bessel-potential space** `Hˢ(E; E_ℂ)`, for every real order `s`:
the Fourier multiplier `BesselPotentialSpace.fourierOperatorMultiplierCLM` with the symbol
`1 - ξ ⊗ ξ / ‖ξ‖²` (`TauCeti.lerayProjectionSymbol`), that is the complex Leray projection
`TauCeti.complexLerayProjection` transported through the isometry `u ↦ J^s u` of `Hˢ` onto `L²`.
It has norm at most `1` (`BesselPotentialSpace.norm_lerayProjectionCLM_le`) and it commutes with the
Bessel potentials (`BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_besselPotential`). The
projections of different orders agree
(`BesselPotentialSpace.toDistr_lerayProjectionCLM_eq_of_toDistr_eq`). -/
def lerayProjectionCLM : H^{s}(E, E_ℂ) →L[ℂ] H^{s}(E, E_ℂ) :=
  fourierOperatorMultiplierCLM s (lerayProjectionSymbolLinfty E)

/-- The Leray projection on `Hˢ` is the operator-valued Fourier multiplier with symbol
`TauCeti.lerayProjectionSymbol`. -/
theorem lerayProjectionCLM_eq_fourierOperatorMultiplierCLM :
    lerayProjectionCLM s = fourierOperatorMultiplierCLM s (lerayProjectionSymbolLinfty E) := by
  rw [lerayProjectionCLM]

/-- `J^s ℙ u = ℙ J^s u`: the `L²` part of `ℙu ∈ Hˢ` is the complex Leray projection of the `L²`
part of `u`. -/
@[simp]
theorem toLp_lerayProjectionCLM (u : H^{s}(E, E_ℂ)) :
    (lerayProjectionCLM s u).toLp = complexLerayProjection E u.toLp := by
  rw [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM, toLp_fourierOperatorMultiplierCLM,
    complexLerayProjection_eq_fourierOperatorMultiplierCLM]

/-- `ℙu = v` in `Hˢ` exactly when the complex Leray projection maps the `L²` part of `u` to that
of `v`. -/
theorem lerayProjectionCLM_eq_iff {u v : H^{s}(E, E_ℂ)} :
    lerayProjectionCLM s u = v ↔ complexLerayProjection E u.toLp = v.toLp := by
  rw [← toLp_lerayProjectionCLM]
  exact (injective_toLp E E_ℂ s 2).eq_iff.symm

/-- **The symbol of the Leray projection on `Hˢ`.** The weighted Fourier transform
`⟨ξ⟩ ^ s (ℙu)^(ξ)` of `ℙu` is `P(ξ)` applied to that of `u`, for almost every `ξ`. -/
theorem coeFn_fourier_toLp_lerayProjectionCLM (u : H^{s}(E, E_ℂ)) :
    𝓕 (lerayProjectionCLM s u).toLp =ᵐ[volume] fun ξ ↦ lerayProjectionSymbol E ξ (𝓕 u.toLp ξ) := by
  rw [toLp_lerayProjectionCLM]
  exact coeFn_fourier_complexLerayProjection _

/-- The Leray projection is an orthogonal projection of the Hilbert space `Hˢ(E; E_ℂ)`, since its
symbol `P(ξ)` is an orthogonal projection at every frequency. -/
theorem isStarProjection_lerayProjectionCLM :
    IsStarProjection (lerayProjectionCLM s (E := E)) := by
  rw [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM]
  refine isStarProjection_fourierOperatorMultiplierCLM ?_
  filter_upwards [coeFn_lerayProjectionSymbolLinfty] with ξ h
  rw [h]
  exact isStarProjection_lerayProjectionSymbol ξ

/-- The Leray projection on `Hˢ` is idempotent. -/
@[simp]
theorem lerayProjectionCLM_lerayProjectionCLM (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM s (lerayProjectionCLM s u) = lerayProjectionCLM s u :=
  DFunLike.congr_fun (isStarProjection_lerayProjectionCLM (E := E)).isIdempotentElem.eq u

/-- **The Leray projection on `Hˢ` has norm at most `1`**, for every real `s`. -/
theorem norm_lerayProjectionCLM_le : ‖lerayProjectionCLM s (E := E)‖ ≤ 1 :=
  IsStarProjection.norm_le (E := H^{s}(E, E_ℂ) →L[ℂ] H^{s}(E, E_ℂ))
    isStarProjection_lerayProjectionCLM

/-- The Leray projection does not increase `Hˢ` norms, for every real `s`. -/
theorem norm_lerayProjectionCLM_apply_le (u : H^{s}(E, E_ℂ)) : ‖lerayProjectionCLM s u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (lerayProjectionCLM s).le_of_opNorm_le norm_lerayProjectionCLM_le u

/-- **Solenoidal fields of `Hˢ` on the Fourier side.** The Leray projection fixes exactly the
`u ∈ Hˢ` whose Fourier transform is orthogonal to the frequency almost everywhere. -/
theorem lerayProjectionCLM_eq_self_iff {u : H^{s}(E, E_ℂ)} :
    lerayProjectionCLM s u = u ↔
      ∀ᵐ ξ, ⟪WithLp.toLp 2 (Complexification.ofReal ξ), 𝓕 u.toLp ξ⟫_ℂ = 0 := by
  rw [lerayProjectionCLM_eq_iff, complexLerayProjection_eq_self_iff]

/-- **Gradients of `Hˢ` on the Fourier side.** The Leray projection annihilates exactly the
`u ∈ Hˢ` whose Fourier transform is a complex multiple of the frequency almost everywhere. -/
theorem lerayProjectionCLM_eq_zero_iff {u : H^{s}(E, E_ℂ)} :
    lerayProjectionCLM s u = 0 ↔
      ∀ᵐ ξ, 𝓕 u.toLp ξ ∈ ℂ ∙ WithLp.toLp 2 (Complexification.ofReal ξ) := by
  rw [lerayProjectionCLM_eq_iff, toLp_zero, complexLerayProjection_eq_zero_iff]

/-- **The Leray projection commutes with the inclusions** `Hˢ ⊆ Hʳ`, `r ≤ s`. -/
theorem lerayProjectionCLM_inclusion (h : r ≤ s) (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM r (inclusion h u) = inclusion h (lerayProjectionCLM s u) := by
  simp only [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM]
  exact fourierOperatorMultiplierCLM_inclusion _ h u

/-- **The Leray projections of all orders agree.** If `u ∈ Hˢ` and `v ∈ Hᵗ` are the same tempered
distribution, then so are `ℙu` and `ℙv`. -/
theorem toDistr_lerayProjectionCLM_eq_of_toDistr_eq {u : H^{s}(E, E_ℂ)} {v : H^{t}(E, E_ℂ)}
    (h : u.toDistr = v.toDistr) :
    (lerayProjectionCLM s u).toDistr = (lerayProjectionCLM t v).toDistr := by
  simp only [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM]
  exact toDistr_fourierOperatorMultiplierCLM_eq_of_toDistr_eq _ h

/-- On a square integrable field `f ∈ Hˢ`, the Leray projection of `Hˢ` is the complex Leray
projection of `L²`. -/
theorem toDistr_lerayProjectionCLM_eq_complexLerayProjection {u : H^{s}(E, E_ℂ)}
    {f : Lp E_ℂ 2 (volume : Measure E)} (h : u.toDistr = f) :
    (lerayProjectionCLM s u).toDistr = complexLerayProjection E f := by
  rw [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM,
    complexLerayProjection_eq_fourierOperatorMultiplierCLM]
  exact toDistr_fourierOperatorMultiplierCLM_eq_lp_of_toDistr_eq _ h

/-- **The Leray projection on `Hˢ` extends the real one.** If `u ∈ Hˢ` is the complexification of
a real field `v ∈ L²(E; E)`, then `ℙu` is the complexification of the real Leray projection `ℙv`.
-/
theorem toDistr_lerayProjectionCLM_eq_compLpₗᵢ_lerayProjection {u : H^{s}(E, E_ℂ)}
    {v : Lp E 2 (volume : Measure E)}
    (h : u.toDistr = (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume v) :
    (lerayProjectionCLM s u).toDistr =
      (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (TauCeti.lerayProjection volume v) := by
  rw [toDistr_lerayProjectionCLM_eq_complexLerayProjection h,
    complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ]

/-- For `s ≥ 0`, the Leray projection commutes with the inclusion `Hˢ ⊆ L²`. -/
theorem inclusionLp_lerayProjectionCLM (hs : 0 ≤ s) (u : H^{s}(E, E_ℂ)) :
    inclusionLp hs (lerayProjectionCLM s u) = complexLerayProjection E (inclusionLp hs u) := by
  rw [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM,
    complexLerayProjection_eq_fourierOperatorMultiplierCLM]
  exact inclusionLp_fourierOperatorMultiplierCLM _ hs u

/-- **The Leray projection commutes with the Bessel potentials.** If `v ∈ Hᵗ` is the Bessel
potential `J^r u` of `u ∈ Hˢ`, then `ℙv = J^r ℙu`. Every `J^r u` lies in `H^{s - r}`, and this holds
in each `Hᵗ` that contains it. -/
theorem toDistr_lerayProjectionCLM_eq_besselPotential {u : H^{s}(E, E_ℂ)} {v : H^{t}(E, E_ℂ)}
    (h : v.toDistr = besselPotential E E_ℂ r u.toDistr) :
    (lerayProjectionCLM t v).toDistr =
      besselPotential E E_ℂ r (lerayProjectionCLM s u).toDistr := by
  simp only [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM]
  exact toDistr_fourierOperatorMultiplierCLM_eq_besselPotential _ h

/-- The Leray projection is symmetric. -/
theorem inner_lerayProjectionCLM_left (u v : H^{s}(E, E_ℂ)) :
    ⟪lerayProjectionCLM s u, v⟫_ℂ = ⟪u, lerayProjectionCLM s v⟫_ℂ :=
  isStarProjection_lerayProjectionCLM.isSelfAdjoint.isSymmetric u v

/-- For `0 ≤ s` and `0 ≤ t`, the Leray projections on `Hˢ` and `Hᵗ` are symmetric to each other for
the `L²` inner product. -/
theorem inner_inclusionLp_lerayProjectionCLM_left (hs : 0 ≤ s) (ht : 0 ≤ t) (u : H^{s}(E, E_ℂ))
    (v : H^{t}(E, E_ℂ)) :
    ⟪inclusionLp hs (lerayProjectionCLM s u), inclusionLp ht v⟫_ℂ =
      ⟪inclusionLp hs u, inclusionLp ht (lerayProjectionCLM t v)⟫_ℂ := by
  rw [inner_inclusionLp_inclusionLp, inner_inclusionLp_inclusionLp,
    ← lerayProjectionCLM_inclusion, ← lerayProjectionCLM_inclusion, inner_lerayProjectionCLM_left]

/-- The Leray projection commutes with the Fourier truncations. -/
theorem lerayProjectionCLM_truncationCLM (N : ℝ) (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM r (truncationCLM N r s u) =
      truncationCLM N r s (lerayProjectionCLM s u) := by
  rw [lerayProjectionCLM_eq_fourierOperatorMultiplierCLM,
    lerayProjectionCLM_eq_fourierOperatorMultiplierCLM, fourierOperatorMultiplierCLM_truncationCLM]

/-- For `0 ≤ s` and `0 ≤ t`, the projections `P_N ℙ` on `Hˢ` and `Hᵗ` are symmetric to each other
for the `L²` inner product. -/
theorem inner_inclusionLp_truncationCLM_lerayProjectionCLM_left (hs : 0 ≤ s) (ht : 0 ≤ t) (N : ℝ)
    (u : H^{s}(E, E_ℂ)) (v : H^{t}(E, E_ℂ)) :
    ⟪inclusionLp hs (truncationCLM N s s (lerayProjectionCLM s u)), inclusionLp ht v⟫_ℂ =
      ⟪inclusionLp hs u, inclusionLp ht (truncationCLM N t t (lerayProjectionCLM t v))⟫_ℂ := by
  rw [inner_inclusionLp_truncationCLM_left hs ht, inner_inclusionLp_lerayProjectionCLM_left hs ht,
    lerayProjectionCLM_truncationCLM]

/-! ### Real fields -/

/-- **The Leray projection commutes with conjugation**, so it maps real fields to real fields. -/
theorem lerayProjectionCLM_complexConjCLM (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM s (complexConjCLM E s u) = complexConjCLM E s (lerayProjectionCLM s u) := by
  refine injective_toLp E E_ℂ s 2 ?_
  rw [toLp_lerayProjectionCLM, toLp_complexConjCLM, toLp_complexConjCLM, toLp_lerayProjectionCLM,
    complexLerayProjection_conj_compLp]

/-- The Leray projection commutes with the real part. -/
theorem lerayProjectionCLM_complexRealPartCLM (u : H^{s}(E, E_ℂ)) :
    lerayProjectionCLM s (complexRealPartCLM E s u) =
      complexRealPartCLM E s (lerayProjectionCLM s u) :=
  map_complexRealPartCLM lerayProjectionCLM_complexConjCLM u

/-- **Fields fixed by the Leray projection are divergence-free.** If `ℙu = u` for `u ∈ Hˢ`,
`s > d / 2 + 1`, with real continuous representative `U`, then `div U = 0` everywhere. -/
theorem trace_fderiv_eq_zero_of_lerayProjectionCLM_eq_self
    (hs : (finrank ℝ E : ℝ) + 2 < 2 * s) {u : H^{s}(E, E_ℂ)} {U : E → E}
    (hu : ∀ x, toZeroAtInfty (by linarith) u x = complexificationOfRealₗᵢ E (U x))
    (hP : lerayProjectionCLM s u = u) (x : E) : LinearMap.trace ℝ E (fderiv ℝ U x) = 0 := by
  have hs0 : (finrank ℝ E : ℝ) < 2 * s := by linarith
  have h0 : 0 ≤ s := nonneg_of_finrank_lt_two_mul hs0
  have hU : ContDiff ℝ 1 U :=
    contDiff_of_toZeroAtInfty_eq_complexificationOfReal hs0 (by push_cast; linarith) hu
  have hU2 : MemLp U 2 volume := memLp_two_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu
  have hL : inclusionLp h0 u = (complexificationOfRealₗᵢ E).compLpₗᵢ 2 volume (hU2.toLp U) := by
    rw [inclusionLp_eq_compLp_toLp_of_toZeroAtInfty_eq_complexificationOfReal hs0 hu,
      ← ContinuousLinearMap.compLpL_apply, ← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
      LinearIsometry.coe_toContinuousLinearMap]
  have hsol : hU2.toLp U ∈ solenoidalLp E 2 volume := by
    rw [← lerayProjection_eq_self_iff]
    apply ((complexificationOfRealₗᵢ E).compLpₗᵢ 2 (volume : Measure E)).injective
    rw [← complexLerayProjection_compLpₗᵢ_complexificationOfRealₗᵢ, ← hL,
      ← inclusionLp_lerayProjectionCLM h0 u, hP]
  have hweak : IsSolenoidalOn volume ⊤ U := by
    rw [isSolenoidalOn_iff]
    refine ⟨(hU2.locallyIntegrable one_le_two).locallyIntegrableOn _, fun φ ↦ ?_⟩
    rw [mem_solenoidalLp_iff_integral_inner_eq_zero] at hsol
    rw [← hsol φ]
    refine integral_congr_ae ?_
    filter_upwards [hU2.coeFn_toLp] with y hy
    rw [hy]
  exact hU.contDiffOn.isSolenoidalOn_iff.1 hweak x (by simp)

end BesselPotentialSpace
