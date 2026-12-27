/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Sobolev.BesselPotential.Duality

/-!
# Pairing the components of a space completed in Bessel-potential norms with Schwartz functions

Let `D` be a vector space of smooth objects measured through finitely many readings in the
Bessel-potential spaces `H^s(E; F)`, by a linear map `R : D → ⨁ᵢ H^s(E; F)`, and let `X` be the
completion of `D` in this norm, the closure of the range of `R` (`LinearMap.rangeClosure`). The
Sobolev spaces of functions and of sections on a compact manifold are of this form, with `R` the
readings in charts.

For an index `i` and a Schwartz function `c`, the `L²` pairing `x ↦ ⟪c, xᵢ⟫` of `c` with the `i`-th
component is a bounded functional on `X`, for every real order `s`
(`LinearMap.rangeClosurePairing`). An element of `X` is determined by its components, and each of
these by its pairings with the Schwartz functions, so these functionals separate the points of `X`
(`LinearMap.eq_zero_of_forall_rangeClosurePairing_eq_zero`).
-/

public section

open scoped SchwartzMap BesselPotentialSpace InnerProductSpace

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {ι : Type*} [Fintype ι] {s : ℝ} {D : Type*} [AddCommGroup D] [Module ℂ D]
  (R : D →ₗ[ℂ] PiLp 2 fun _ : ι ↦ H^{s}(E, F))

/-- **The `L²` pairing of a component with a Schwartz function.** On the closure of the range of
`R : D → ⨁ᵢ H^s(E; F)`, the bounded functional `x ↦ ⟪c, xᵢ⟫_{L²}`, the inner product of the `L²`
part of `c` in `H^{-s}` with that of the component `xᵢ ∈ H^s`. -/
noncomputable def rangeClosurePairing (i : ι) (c : 𝓢(E, F)) : StrongDual ℂ R.rangeClosure :=
  innerSL ℂ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 c).toLp ∘L
    (BesselPotentialSpace.toLpₗᵢ E F s 2).toLinearIsometry.toContinuousLinearMap ∘L
      PiLp.proj 2 _ i ∘L R.rangeClosure.subtypeL

@[simp]
theorem rangeClosurePairing_apply (i : ι) (c : 𝓢(E, F)) (x : R.rangeClosure) :
    R.rangeClosurePairing i c x = ⟪(SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 c).toLp,
      ((x : PiLp 2 fun _ : ι ↦ H^{s}(E, F)) i).toLp⟫_ℂ := by
  simp [rangeClosurePairing]

variable {R}

/-- **The pairings with Schwartz functions separate points.** An element of the closure of the range
of `R` whose components all have zero `L²` pairing with every Schwartz function is zero. -/
theorem eq_zero_of_forall_rangeClosurePairing_eq_zero {x : R.rangeClosure}
    (hx : ∀ i c, R.rangeClosurePairing i c x = 0) : x = 0 :=
  Subtype.ext <| PiLp.ext fun i ↦
    BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero _ fun c ↦ by
      rw [← rangeClosurePairing_apply, hx]

end LinearMap
