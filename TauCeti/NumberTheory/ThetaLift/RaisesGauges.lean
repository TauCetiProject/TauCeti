/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gauge

/-!
# Data that raise the gauges of dual Weyl modules by a bounded factor

Let `ω` be a representation of `G × H` on a space of data `S` over `R`, and `J` a linear map
from data to linear maps between the coordinate vectors of two products of dual Weyl modules (the
jet matrix of a theta kernel). Let `γ_g = weylGauge ι μ e π g` and `γ'_h = weylGauge ι μ' e' π' h`
be the gauges (`TauCeti.DualWeylModule.weylGauge`) of these modules over the normed field `K` at
points `g : G`, `h : H`, read through a ring homomorphism `ι : R →+* K`; the intended case is
`p`-adic, e.g. `K = ℂ_p`. For base points `d : G`, `d' : H` and `C : ℝ`, a datum `Φ`
**raises gauges by at most `C` from `d` to `d'`** (`TauCeti.ThetaLift.RaisesGauges`) if

`γ'_{h d'} (J (ω (g, h) Φ) ξ) ≤ max C 0 * γ_{g d} ξ`

for all `g`, `h` and `ξ`. The factor is `max C 0`, so that the condition with `C ≥ 0` is the
one with factor `C`, and `0` raises gauges by at most every `C`.

## Main definitions and results

* `TauCeti.ThetaLift.RaisesGauges`: the condition above, unfolded by
  `TauCeti.ThetaLift.raisesGauges_iff`.
* `TauCeti.ThetaLift.raisesGaugesSubmonoid`: if `K` is ultrametric, the data that raise gauges
  by at most `C` form an additive submonoid (`RaisesGauges.add`).
* `TauCeti.ThetaLift.RaisesGauges.mono`, `TauCeti.ThetaLift.RaisesGauges.smul`: monotonicity in
  `C`, and `c • Φ` raises gauges by at most `‖ι c‖ * C`.
* `TauCeti.ThetaLift.RaisesGauges.apply_iff`: translating the datum by `(g₀, h₀)` amounts to
  translating the base points.
* `TauCeti.ThetaLift.raisesGauges_mul_integral_iff`: base points matter only up to right
  multiplication by points whose images are integral together with their inverses.
* `TauCeti.ThetaLift.raisesGauges_of_norm_apply_single_le`: the **entrywise criterion**. If all
  points of `G` and `H` are integral and the jet matrices of all translates `ω (g, h) Φ` have
  entries `J (ω (g, h) Φ) (Pi.single i 1) i'` with `‖ι entry‖ ≤ C`, then `Φ` raises gauges by at
  most `C`; `TauCeti.ThetaLift.raisesGauges_of_mapsTo_of_norm_apply_single_le`: the same for every
  datum of an `ω`-stable set whose jet matrices have such entries.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Kernels/ThetaLiftGauge.lean`, declarations `New.Kernel.raises`,
`New.Kernel.smul_mem_raises`, `New.Kernel.omega_mem_raises_iff` and the final estimate of
`New.Parameters.omega_mem_raises_of_schurJet_le`. There the kernel `New.Kernel` is abstract too (a
representation `ω` with an equivariant jet map) and the gauges are `New.weylGauge`. The source's
criterion is for the theta kernel of a pair of definite spaces: it uses weak approximation and
rational points to move arbitrary points to integral ones, and allows a diagonal base point that
weights the rows of the jet matrix. Here the points are assumed integral and the weights are `1`.
-/

public section

open Matrix TauCeti.DualWeylModule

namespace TauCeti.ThetaLift

variable {R K G H S : Type*} [CommRing R] [NormedField K] [Group G] [Group H]
  [AddCommGroup S] [Module R S]
  {T : Type*} [Fintype T] [DecidableEq T] {N : T → ℕ} {μ : T → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
  {T' : Type*} [Fintype T'] [DecidableEq T'] {N' : T' → ℕ} {μ' : T' → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N' τ) (μ' τ))]

variable (ι : R →+* K) (e : T → ℤ) (π : G →* ∀ τ, GL (Fin (N τ)) K) (e' : T' → ℤ)
  (π' : H →* ∀ τ, GL (Fin (N' τ)) K) (ω : Representation R (G × H) S)
  (J : S →ₗ[R] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) →ₗ[R] ((∀ τ, BoundedSSYT (N' τ) (μ' τ)) → R))

/-- A datum `Φ` **raises gauges by at most `C` from `d` to `d'`** for the representation `ω` and
the jet map `J` if for all `g`, `h` and `ξ`, the gauge `weylGauge ι μ' e' π'` at `h * d'` of
`J (ω (g, h) Φ) ξ` is at most `max C 0` times the gauge `weylGauge ι μ e π` at `g * d` of `ξ`. -/
def RaisesGauges (d : G) (d' : H) (C : ℝ) (Φ : S) : Prop :=
  ∀ (g : G) (h : H) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
    weylGauge ι μ' e' π' (h * d') (J (ω (g, h) Φ) ξ) ≤ max C 0 * weylGauge ι μ e π (g * d) ξ

variable {ι e π e' π' ω J} {d : G} {d' : H} {C C' : ℝ} {Φ Ψ : S}

/-- The defining property of `RaisesGauges`, for use outside this file. -/
theorem raisesGauges_iff : RaisesGauges ι e π e' π' ω J d d' C Φ ↔
    ∀ (g : G) (h : H) (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
      weylGauge ι μ' e' π' (h * d') (J (ω (g, h) Φ) ξ) ≤ max C 0 * weylGauge ι μ e π (g * d) ξ :=
  Iff.rfl

namespace RaisesGauges

/-- The zero datum raises gauges by at most every `C`. -/
theorem zero : RaisesGauges ι e π e' π' ω J d d' C 0 := fun g _ ξ ↦ by
  simpa using mul_nonneg (le_max_right C 0) (apply_nonneg (weylGauge ι μ e π (g * d)) ξ)

/-- If `K` is ultrametric, sums of data that raise gauges by at most `C` raise gauges by at
most `C`. -/
theorem add [IsUltrametricDist K] (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ)
    (hΨ : RaisesGauges ι e π e' π' ω J d d' C Ψ) :
    RaisesGauges ι e π e' π' ω J d d' C (Φ + Ψ) := fun g h ξ ↦ by
  simp only [map_add, LinearMap.add_apply]
  exact (isNonarchimedean_weylGauge _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))

/-- Raising gauges by at most `C` is monotone in `C`. -/
theorem mono (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ) (hC : C ≤ C') :
    RaisesGauges ι e π e' π' ω J d d' C' Φ := fun g h ξ ↦
  (hΦ g h ξ).trans (by gcongr)

/-- If `Φ` raises gauges by at most `C` and `‖ι c‖ * C ≤ C'`, then `c • Φ` raises gauges by at
most `C'`. -/
theorem smul (c : R) (hΦ : RaisesGauges ι e π e' π' ω J d d' C Φ) (hC : ‖ι c‖ * C ≤ C') :
    RaisesGauges ι e π e' π' ω J d d' C' (c • Φ) := fun g h ξ ↦ by
  rw [map_smul, map_smul, LinearMap.smul_apply, weylGauge_smul]
  calc
    _ ≤ ‖ι c‖ * (max C 0 * weylGauge ι μ e π (g * d) ξ) := by gcongr; exact hΦ g h ξ
    _ = max (‖ι c‖ * C) 0 * weylGauge ι μ e π (g * d) ξ := by
      rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _), mul_zero]
    _ ≤ max C' 0 * weylGauge ι μ e π (g * d) ξ := by gcongr

/-- Translating the datum by `(g₀, h₀)` amounts to translating the base points: `ω (g₀, h₀) Φ`
raises gauges by at most `C` from `g₀ * d` to `h₀ * d'` exactly when `Φ` raises gauges by at most
`C` from `d` to `d'`. -/
theorem apply_iff {g₀ : G} {h₀ : H} :
    RaisesGauges ι e π e' π' ω J (g₀ * d) (h₀ * d') C (ω (g₀, h₀) Φ) ↔
      RaisesGauges ι e π e' π' ω J d d' C Φ := by
  have hω (a b : G × H) : ω a (ω b Φ) = ω (a * b) Φ := by rw [map_mul, mul_apply_eq_comp]
  refine ⟨fun hΦ g h ξ ↦ ?_, fun hΦ g h ξ ↦ ?_⟩
  · simpa [hω, mul_assoc] using hΦ (g * g₀⁻¹) (h * h₀⁻¹) ξ
  · simpa [hω, mul_assoc] using hΦ (g * g₀) (h * h₀) ξ

end RaisesGauges

variable [IsUltrametricDist K]

variable (ι e π e' π' ω J) in
/-- If `K` is ultrametric, the data that raise gauges by at most `C` from `d` to `d'` form an
additive submonoid. -/
def raisesGaugesSubmonoid (d : G) (d' : H) (C : ℝ) : AddSubmonoid S where
  carrier := {Φ | RaisesGauges ι e π e' π' ω J d d' C Φ}
  add_mem' := RaisesGauges.add
  zero_mem' := RaisesGauges.zero

/-- Membership in `raisesGaugesSubmonoid` is the condition `RaisesGauges`. -/
@[simp]
theorem mem_raisesGaugesSubmonoid :
    Φ ∈ raisesGaugesSubmonoid ι e π e' π' ω J d d' C ↔ RaisesGauges ι e π e' π' ω J d d' C Φ :=
  Iff.rfl

/-- Moving the base points on the right by points whose images are integral together with their
inverses does not change which data raise gauges by at most `C`. -/
theorem raisesGauges_mul_integral_iff {k₀ : G} {k₀' : H}
    (u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K))
    (hu : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π k₀ τ)
    (u' : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K))
    (hu' : ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u' τ) = π' k₀' τ) :
    RaisesGauges ι e π e' π' ω J (d * k₀) (d' * k₀') C Φ ↔
      RaisesGauges ι e π e' π' ω J d d' C Φ := by
  simp only [RaisesGauges, ← mul_assoc, weylGauge_mul_of_integral _ u hu,
    weylGauge_mul_of_integral _ u' hu']

/-- **The entrywise criterion.** Suppose that the images under `π` and `π'` of all points are
integral together with their inverses. If for all `g`, `h` the entries
`J (ω (g, h) Φ) (Pi.single i 1) i'` of the jet matrix of `ω (g, h) Φ` satisfy `‖ι entry‖ ≤ C`,
then `Φ` raises gauges by at most `C` from `d` to `d'`. -/
theorem raisesGauges_of_norm_apply_single_le
    (hπ : ∀ g, ∃ u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π g τ)
    (hπ' : ∀ h, ∃ u : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π' h τ)
    (hC : ∀ g h i' i, ‖ι (J (ω (g, h) Φ) (Pi.single i 1) i')‖ ≤ C) :
    RaisesGauges ι e π e' π' ω J d d' C Φ := by
  intro g h ξ
  obtain ⟨u, hu⟩ := hπ (g * d)
  obtain ⟨u', hu'⟩ := hπ' (h * d')
  rw [weylGauge_apply_of_integral u hu, weylGauge_apply_of_integral u' hu']
  -- At integral points the gauges are sup norms, and `J Ψ` is the matrix of its entries.
  have hJ : ι ∘ J (ω (g, h) Φ) ξ = (LinearMap.toMatrix' (J (ω (g, h) Φ))).map ι *ᵥ (ι ∘ ξ) := by
    ext i'
    rw [Function.comp_apply, ← LinearMap.toMatrix'_mulVec, RingHom.map_mulVec]
  rw [hJ]
  refine norm_mulVec_le_of_norm_le (le_max_right _ _) (fun i' i ↦ ?_) _
  rw [map_apply, LinearMap.toMatrix'_apply]
  exact (hC g h i' i).trans (le_max_left _ _)

/-- **The entrywise criterion for a stable set.** Suppose that the images under `π` and `π'` of
all points are integral together with their inverses, and that `s` is a set of data stable under
`ω`. If for every `Ψ ∈ s` the entries `J Ψ (Pi.single i 1) i'` of the jet matrix of `Ψ` satisfy
`‖ι entry‖ ≤ C`, then every datum in `s` raises gauges by at most `C` from `d` to `d'`. -/
theorem raisesGauges_of_mapsTo_of_norm_apply_single_le
    (hπ : ∀ g, ∃ u : ∀ τ, GL (Fin (N τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π g τ)
    (hπ' : ∀ h, ∃ u : ∀ τ, GL (Fin (N' τ)) (Subring.unitClosedBall K),
      ∀ τ, GeneralLinearGroup.map (Subring.unitClosedBall K).subtype (u τ) = π' h τ)
    {s : Set S} (hs : ∀ g h, Set.MapsTo (ω (g, h)) s s)
    (hC : ∀ Ψ ∈ s, ∀ i' i, ‖ι (J Ψ (Pi.single i 1) i')‖ ≤ C) (hΦ : Φ ∈ s) :
    RaisesGauges ι e π e' π' ω J d d' C Φ :=
  raisesGauges_of_norm_apply_single_le hπ hπ' fun g h ↦ hC _ (hs g h hΦ)

end TauCeti.ThetaLift
