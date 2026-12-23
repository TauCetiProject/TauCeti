/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.Measure.Haar.ContinuousMulEquiv
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Average
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Tensor products of Bessel averages

Let `T` be a finite set and, for each `v ∈ T`, let `W_v = besselAverage ν_v j_v ρ_v c_v u_v x_v`
be a Bessel average with values in `ℂ^{I_v}`: the integral over a group `S_v` of
`c_v(x_v⁻¹ j_v(s) y) • ρ_v(s)⁻¹ u_v`. The coordinates of the tensor product of the `W_v` at a
point `y = (y_v)` are the products `∏_v W_v(y_v)_{i_v}`. By Fubini's theorem they are one integral
over the product group `∏_v S_v` against the product measure
(`TauCeti.prod_besselAverage_apply_eq_integral_pi`). If a topological group `R` is isomorphic to
`∏_v S_v`, with Haar measures on `R` and on every `S_v`, the integral moves to `R` at the cost of
one positive constant that does not depend on the data
(`TauCeti.exists_prod_besselAverage_apply_eq_smul_integral`).

This is how the tensor product of the local Bessel functions at the infinite places of a number
field becomes one integral over the real points of the Bessel group.

## Main results

* `TauCeti.prod_besselAverage_apply_eq_integral_pi`: the tensor product of Bessel averages as one
  integral against the product measure.
* `TauCeti.exists_prod_besselAverage_apply_eq_smul_integral`: the same integral over a group
  isomorphic to the product, against its Haar measure.

## Attribution

Adapted from `New.dotProduct_prod_integral`, `New.Filling.Fits.exists_integral_pi_eq` and the first
step of `New.Filling.Fits.exists_besselFn_eq_integral` in
`src/New/Spanning/Unfolding/BesselFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
factors are the local Bessel groups at the infinite places, with one integration space for all
places and the isomorphism of the real points of the Bessel group with their product; here the
factors, groups and representations are arbitrary.
-/

public section

open MeasureTheory

namespace TauCeti

variable {T : Type*} [Fintype T] {G S : T → Type*} [∀ v, Group (G v)] [∀ v, Group (S v)]
  [∀ v, MeasurableSpace (S v)] {I : T → Type*} [∀ v, Fintype (I v)]

/-- **A tensor product of Bessel averages is one integral.** Let `W_v` be the Bessel average of
`c_v` and `u_v` along `j_v : S_v →* G_v` against `ρ_v`, at the base point `x_v`. If each integrand
is integrable, the coordinate `∏_v W_v(y_v)_{i_v}` of the tensor product of the `W_v` is the
integral over `q ∈ ∏_v S_v`, against the product of the measures `ν_v`, of the product of the
coordinates `i_v` of the integrands at `q_v`. -/
theorem prod_besselAverage_apply_eq_integral_pi (ν : ∀ v, Measure (S v))
    [∀ v, SigmaFinite (ν v)] (j : ∀ v, S v →* G v)
    (ρ : ∀ v, S v →* EuclideanSpace ℂ (I v) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I v))
    (c : ∀ v, G v → ℂ) (u : ∀ v, EuclideanSpace ℂ (I v)) (x y : ∀ v, G v)
    (hc : ∀ v, Integrable (fun s ↦ c v ((x v)⁻¹ * j v s * y v) • ρ v s⁻¹ (u v)) (ν v))
    (i : ∀ v, I v) :
    ∏ v, besselAverage (ν v) (j v) (ρ v) (c v) (u v) (x v) (y v) (i v) =
      ∫ q : ∀ v, S v, ∏ v, (c v ((x v)⁻¹ * j v (q v) * y v) • ρ v (q v)⁻¹ (u v)) (i v)
        ∂Measure.pi ν := by
  rw [integral_fintype_prod_eq_prod
    (fun v s ↦ (c v ((x v)⁻¹ * j v s * y v) • ρ v s⁻¹ (u v)) (i v))]
  exact Finset.prod_congr rfl fun v _ ↦ by
    rw [besselAverage_def, eval_integral_piLp (hc v).eval_piLp]

/-- **A tensor product of Bessel averages as an integral over an isomorphic group.** Let `R` be a
topological group with a Haar measure `μ` and `e : R ≃ₜ* ∏_v S_v`, where each `S_v` is locally
compact and second countable with a Haar measure `ν_v`. There is a constant `C > 0` such that for
all Bessel averages `W_v` with integrable integrands, the coordinate `∏_v W_v(y_v)_{i_v}` of their
tensor product is `C` times the integral over `r ∈ R` of the product of the coordinates `i_v` of
the integrands at the components of `e r`. -/
theorem exists_prod_besselAverage_apply_eq_smul_integral [∀ v, TopologicalSpace (S v)]
    [∀ v, IsTopologicalGroup (S v)] [∀ v, LocallyCompactSpace (S v)]
    [∀ v, SecondCountableTopology (S v)] [∀ v, BorelSpace (S v)] {R : Type*} [Group R]
    [TopologicalSpace R] [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R]
    (e : R ≃ₜ* ∀ v, S v) (ν : ∀ v, Measure (S v)) [∀ v, (ν v).IsHaarMeasure] (μ : Measure R)
    [μ.IsHaarMeasure] :
    ∃ C : NNReal, 0 < C ∧ ∀ (j : ∀ v, S v →* G v)
      (ρ : ∀ v, S v →* EuclideanSpace ℂ (I v) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I v))
      (c : ∀ v, G v → ℂ) (u : ∀ v, EuclideanSpace ℂ (I v)) (x y : ∀ v, G v),
      (∀ v, Integrable (fun s ↦ c v ((x v)⁻¹ * j v s * y v) • ρ v s⁻¹ (u v)) (ν v)) →
      ∀ i : ∀ v, I v,
        ∏ v, besselAverage (ν v) (j v) (ρ v) (c v) (u v) (x v) (y v) (i v) =
          C • ∫ r, ∏ v, (c v ((x v)⁻¹ * j v (e r v) * y v) • ρ v (e r v)⁻¹ (u v)) (i v) ∂μ := by
  obtain ⟨C, hC, h_int⟩ := e.exists_integral_eq_smul_integral_comp μ (Measure.pi ν)
  exact ⟨C, hC, fun j ρ c u x y hc i ↦
    (prod_besselAverage_apply_eq_integral_pi ν j ρ c u x y hc i).trans (h_int _)⟩

end TauCeti
