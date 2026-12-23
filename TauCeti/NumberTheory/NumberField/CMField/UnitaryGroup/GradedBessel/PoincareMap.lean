/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PoincareMap
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Equivariant

/-!
# The Poincaré map of a Bessel period

Let `Fm` be a finite-dimensional inner product space of forms, read as functions on `G(𝔸)` through
a linear map `ev`, whose inner product is `⟪v, w⟫ = ∫ conj (v x) w x dν(x)` for a measure `ν` (the
Petersson product on `[G]`). Let `F` be a linear family of functions on `U(X)(𝔸)`, so that each
`f` gives the function `𝒲_{F f}` on the adelic Bessel group `R(𝔸)`
(`TauCeti.FramedHermitianSpace.besselSourceFnLinear`), and fix a point `g` and a measure `μ` on
`R(𝔸)` (the measure on `[R]`). The **Bessel period** of a form `v` against `f` is
`∫ 𝒲_{F f}(r) conj (v (r g)) dμ(r)`, and the **Poincaré map** of the period is its Riesz
representative `TauCeti.poincareMapOfPeriod`.

If a linear map `P` from the sources to the forms satisfies the period identity
`∫ conj (v x) (P f) x dν(x) = C ∫ 𝒲_{F f}(r) conj (v (r g)) dμ(r)` for every form `v`
(`hper`, which unfolding the Poincaré series gives with `P` the Poincaré series map), then `P` is
the Poincaré map of `C` times the period.

## Main results

* `TauCeti.FramedHermitianSpace.eq_poincareMapOfPeriod_besselSourceFnLinear`: a linear map that
  satisfies the period identity is the Poincaré map of the period.

## Attribution

Adapted from the final step of `New.Data.exists_poincareAt_eq_poincareMap_comp` in
`src/New/Spanning/Unfolding/SeriesPeriod.lean` of leanprover-community/riemann-hypothesis at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean. There the forms are those of the data object and `P` the
Poincaré series of the Bessel function; here both are parameters.
-/

public section

open MeasureTheory NumberField
open scoped InnerProductSpace ComplexConjugate NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- **A linear map satisfying the period identity is the Poincaré map of the Bessel period.** Let
the inner product of the forms `Fm` be `⟪v, w⟫ = ∫ conj (v x) w x dν(x)` (`hinner`) and let
`P` satisfy `∫ conj (v x) (P f) x dν(x) = C ∫ 𝒲_{F f}(r) conj (v (r g)) dμ(r)` for every
source `f` and form `v` (`hper`), the integrands on the right being integrable (`hint`). Then `P`
is the Poincaré map of `C 𝒲_F` against `v ↦ (r ↦ v (r g))`. -/
theorem eq_poincareMapOfPeriod_besselSourceFnLinear
    [MeasurableSpace (adelicUnitaryGroup E s)] (ν : Measure (adelicUnitaryGroup E s))
    [MeasurableSpace (V.besselGroup Y)] (μ : Measure (V.besselGroup Y))
    (g : adelicUnitaryGroup E s) {Fm : Type*} [NormedAddCommGroup Fm] [InnerProductSpace ℂ Fm]
    [FiniteDimensional ℂ Fm] (ev : Fm →ₗ[ℂ] (adelicUnitaryGroup E s → ℂ))
    (hinner : ∀ v w, ⟪v, w⟫_ℂ = ∫ x, conj (ev v x) * ev w x ∂ν) (ψ : AddChar 𝔸[E] ℂ)
    {S : Type*} [AddCommMonoid S] [Module ℂ S]
    (F : S →ₗ[ℂ] (adelicUnitaryGroup E (1 : X → ℤˣ) → ℂ)) (C : ℂ) (P : S →ₗ[ℂ] Fm)
    (hint : ∀ f v, Integrable (fun r ↦ V.besselSourceFn Y ψ (F f) r *
      conj (ev v ((r : adelicUnitaryGroup E s) * g))) μ)
    (hper : ∀ f v, ∫ x, conj (ev v x) * ev (P f) x ∂ν =
      C * ∫ r, V.besselSourceFn Y ψ (F f) r * conj (ev v ((r : adelicUnitaryGroup E s) * g)) ∂μ) :
    ∃ h, P = poincareMapOfPeriod (μ := μ)
      ((LinearMap.funLeft ℂ ℂ fun r : V.besselGroup Y ↦ (r : adelicUnitaryGroup E s) * g) ∘ₗ ev)
      (C • V.besselSourceFnLinear Y ψ F) h := by
  have h (f : S) (v : Fm) : Integrable (fun r ↦ (C • V.besselSourceFnLinear Y ψ F) f r *
      conj (((LinearMap.funLeft ℂ ℂ fun r : V.besselGroup Y ↦
        (r : adelicUnitaryGroup E s) * g) ∘ₗ ev) v r)) μ := by
    simpa only [LinearMap.smul_apply, besselSourceFnLinear_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, mul_assoc]
      using (hint f v).const_mul C
  refine ⟨h, (eq_poincareMapOfPeriod_iff _ _ h P).2 fun f v ↦ ?_⟩
  rw [hinner, hper, ← integral_const_mul]
  simp only [LinearMap.smul_apply, besselSourceFnLinear_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, mul_assoc]

end TauCeti.FramedHermitianSpace
