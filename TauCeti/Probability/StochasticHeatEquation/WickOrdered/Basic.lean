/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.WhiteNoise.Skorokhod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Wick-ordered mild solutions of linear equations with multiplicative noise

Let `W` be white noise on a measure space `(R, μ)`, let `(Z, κ)` be a space of points `z`, for
instance `z = (x, t)` with `t ∈ (0, T]`, and let `K` turn a function `f` on `Z` and a point `z` into
a function `K f z` on `R`. A *Wick-ordered mild solution* of the equation with free part `u₀`,
coupling `β` and integrand `K` is an integrable random field `u` on `Z`, a functional of the noise,
with

`u z = u₀ z + β ∫ K u z dW` almost surely, for almost every `z`,

the integral being the Skorokhod integral in `L¹` form of `TauCeti.WhiteNoise`. For the stochastic
heat equation `u₀` is the heat flow of the initial measure. For space-time white noise `K u (x, t)`
is a heat kernel times `u`, and for noise in space it is the integral of such a product over time.
The two equations are instances of the notion with different `(R, μ)`, `(Z, κ)`, `K` and `u₀`; this
file proves what they share.

## Main definitions

* `TauCeti.IsWickMildSolution P W b κ K β u₀ u`: the random field `u` is a Wick-ordered mild
  solution.
* `TauCeti.IsWickIntegrand P W κ K`: the properties of the integrand `K` that make solutions
  linear in their free part and independent of the choice of a version.

## Main results

* `TauCeti.IsWickMildSolution.ae_integral_eq`: the mean of a solution is its free part.
* `TauCeti.IsWickMildSolution.add`, `TauCeti.IsWickMildSolution.const_mul`: solutions are linear in
  the free part, for a fixed noise and basis.
* `TauCeti.IsWickMildSolution.congr_ae`: a jointly measurable functional of the noise that agrees
  with a solution almost everywhere is a solution.
* `TauCeti.IsWickMildSolution.ae_eq_of_coupling_zero` and
  `TauCeti.IsIsonormal.isWickMildSolution_coupling_zero`: for `β = 0` every solution is almost
  surely equal to its free part, at almost every point. The free part is a solution when it is
  measurable and integrable and its integrand is measurable and in `L¹ ∩ L²` at almost every point.

## References

* J. Quastel, A. Ramírez, B. Virág, *KPZ fluctuations in the planar stochastic heat equation*,
  Duke Math. J. 174 (2025), arXiv:2210.13607, Definitions 1 and 34.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

open WhiteNoise

variable {R Z Ω : Type*} [MeasurableSpace R] [MeasurableSpace Z] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {μ : Measure R} {W : Lp ℝ 2 μ → Ω → ℝ} {b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)}
  {κ : Measure Z} {K : (Z → ℝ) → Z → R → ℝ} {β : ℝ} {u₀ v₀ : Z → ℝ} {u v : Z → Ω → ℝ}

/-- The random field `u` on `(Z, κ)` is a **Wick-ordered mild solution** with free part `u₀`,
coupling `β` and integrand `K`, for the white noise `W` on `(R, μ)` and the orthonormal basis `b` of
bounded functions: it is a jointly measurable functional of the noise, integrable over `Z × Ω`, and
for almost every `z` the random function `K u z` on `R` has a Skorokhod integral `S` with
`u z = u₀ z + β S` almost surely. -/
structure IsWickMildSolution (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (κ : Measure Z) (K : (Z → ℝ) → Z → R → ℝ) (β : ℝ)
    (u₀ : Z → ℝ) (u : Z → Ω → ℝ) : Prop where
  /-- The field is jointly measurable, and a functional of the noise. -/
  measurable : Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)] (Function.uncurry u)
  /-- The field is integrable over the points and the probability space. -/
  integrable : Integrable (Function.uncurry u) (κ.prod P)
  /-- The mild equation holds almost surely at almost every point. -/
  ae_exists_isSkorokhodIntegralFun : ∀ᵐ z ∂κ, ∃ S : Ω → ℝ,
    IsSkorokhodIntegralFun P W b (fun y ω ↦ K (u · ω) z y) S ∧
      ∀ᵐ ω ∂P, u z ω = u₀ z + β * S ω

/-- The structural properties of an integrand `K` on which the general theory of
`TauCeti.IsWickMildSolution` rests: `K` turns jointly measurable functionals of the noise `W` into
such functionals, does not see changes of a function on null sets, is homogeneous, and is additive
on integrable random fields. -/
structure IsWickIntegrand (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (κ : Measure Z)
    (K : (Z → ℝ) → Z → R → ℝ) : Prop where
  /-- The integrand of a jointly measurable field is jointly measurable. -/
  measurable ⦃u : Z → Ω → ℝ⦄ :
    Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)] (Function.uncurry u) →
      ∀ z, Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)]
        fun q : R × Ω ↦ K (u · q.2) z q.1
  /-- Almost every integrand depends only on the almost everywhere class of the function. -/
  congr_ae : ∀ᵐ z ∂κ, ∀ ⦃f g : Z → ℝ⦄, f =ᵐ[κ] g → K f z =ᵐ[μ] K g z
  /-- The integrand is homogeneous. -/
  const_mul (c : ℝ) (f : Z → ℝ) (z : Z) (y : R) : K (fun z' ↦ c * f z') z y = c * K f z y
  /-- The integrand is additive on integrable random fields. -/
  add ⦃u v : Z → Ω → ℝ⦄ :
    Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)] (Function.uncurry u) →
    Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)] (Function.uncurry v) →
    Integrable (Function.uncurry u) (κ.prod P) → Integrable (Function.uncurry v) (κ.prod P) →
      ∀ᵐ z ∂κ, ∀ᵐ ω ∂P,
        K (fun z' ↦ u z' ω + v z' ω) z =ᵐ[μ] fun y ↦ K (u · ω) z y + K (v · ω) z y

namespace IsWickMildSolution

/-- **The mean of a Wick-ordered mild solution is its free part.** -/
theorem ae_integral_eq [IsProbabilityMeasure P] (hu : IsWickMildSolution P W b κ K β u₀ u) :
    ∀ᵐ z ∂κ, ∫ ω, u z ω ∂P = u₀ z := by
  filter_upwards [hu.ae_exists_isSkorokhodIntegralFun] with z ⟨S, hS, hz⟩
  rw [integral_congr_ae hz, integral_add (integrable_const _)
    (hS.isSkorokhodIntegral.integrable.const_mul β), integral_const_mul, hS.integral_eq_zero]
  simp

/-- For `β = 0` a solution is almost surely equal to its free part, at almost every point. -/
theorem ae_eq_of_coupling_zero (hu : IsWickMildSolution P W b κ K 0 u₀ u) :
    ∀ᵐ z ∂κ, ∀ᵐ ω ∂P, u z ω = u₀ z := by
  filter_upwards [hu.ae_exists_isSkorokhodIntegralFun] with z ⟨S, _, hz⟩
  simpa using hz

/-- **Superposition.** The sum of two solutions for the same noise and basis is a solution whose
free part is the sum of the free parts. -/
theorem add (hK : IsWickIntegrand P W κ K) (hW : ∀ n, Measurable (W (b n)))
    (hu : IsWickMildSolution P W b κ K β u₀ u)
    (hv : IsWickMildSolution P W b κ K β v₀ v) :
    IsWickMildSolution P W b κ K β (fun z ↦ u₀ z + v₀ z) (fun z ω ↦ u z ω + v z ω) where
  measurable := hu.measurable.add hv.measurable
  integrable := hu.integrable.add hv.integrable
  ae_exists_isSkorokhodIntegralFun := by
    filter_upwards [hu.ae_exists_isSkorokhodIntegralFun, hv.ae_exists_isSkorokhodIntegralFun,
      hK.add hu.measurable hv.measurable hu.integrable hv.integrable]
      with z ⟨S, hS, hz⟩ ⟨S', hS', hz'⟩ hadd
    have hsum := hS.add hW hS'
    have hm := hK.measurable (u := fun z ω ↦ u z ω + v z ω) (hu.measurable.add hv.measurable) z
    refine ⟨_, hsum.congr_ae hm (hadd.mono fun ω hω ↦ hω.symm)
      hsum.isSkorokhodIntegral.measurable .rfl, ?_⟩
    filter_upwards [hz, hz'] with ω h h'
    rw [h, h']
    ring

/-- For a homogeneous integrand, a multiple of a solution is a solution whose free part is the same
multiple. -/
theorem const_mul (hK : ∀ (c : ℝ) (f : Z → ℝ) z y, K (fun z' ↦ c * f z') z y = c * K f z y)
    (hu : IsWickMildSolution P W b κ K β u₀ u) (c : ℝ) :
    IsWickMildSolution P W b κ K β (fun z ↦ c * u₀ z) (fun z ω ↦ c * u z ω) where
  measurable := hu.measurable.const_mul c
  integrable := hu.integrable.const_mul c
  ae_exists_isSkorokhodIntegralFun := by
    filter_upwards [hu.ae_exists_isSkorokhodIntegralFun] with z ⟨S, hS, hz⟩
    refine ⟨_, by simpa only [hK] using hS.const_mul c, ?_⟩
    filter_upwards [hz] with ω h
    rw [h]
    ring

/-- **A solution is a class in `L¹`.** If `v` is a jointly measurable functional of the noise that
agrees with the solution `u` almost everywhere on `Z × Ω`, then `v` is a solution. The free part
may also be changed on a null set. -/
theorem congr_ae [SFinite κ] [SFinite P] (hK : IsWickIntegrand P W κ K)
    (hu : IsWickMildSolution P W b κ K β u₀ u)
    (hv : Measurable[Prod.instMeasurableSpace (m₂ := isonormalSigma W)] (Function.uncurry v))
    (huv : Function.uncurry u =ᵐ[κ.prod P] Function.uncurry v) (h₀ : u₀ =ᵐ[κ] v₀) :
    IsWickMildSolution P W b κ K β v₀ v where
  measurable := hv
  integrable := hu.integrable.congr huv
  ae_exists_isSkorokhodIntegralFun := by
    have hω : ∀ᵐ ω ∂P, (u · ω) =ᵐ[κ] (v · ω) :=
      Measure.ae_ae_snd_of_ae_prod κ P huv
    filter_upwards [hu.ae_exists_isSkorokhodIntegralFun, h₀, Measure.ae_ae_of_ae_prod huv,
      hK.congr_ae] with z ⟨S, hS, hz⟩ hz₀ hzv hKz
    refine ⟨S, hS.congr_ae (hK.measurable hv z) (hω.mono fun ω h ↦ hKz h)
      hS.isSkorokhodIntegral.measurable .rfl, ?_⟩
    filter_upwards [hz, hzv] with ω h h'
    rw [← hz₀, ← h]
    exact h'.symm

end IsWickMildSolution

/-- **Existence at zero coupling.** If the free part `u₀` is measurable and integrable, and its
integrand `K u₀ z` is measurable and in `L¹(μ) ∩ L²(μ)` for almost every `z`, then the deterministic
field `u₀` is a Wick-ordered mild solution for `β = 0`. -/
theorem IsIsonormal.isWickMildSolution_coupling_zero (hW : IsIsonormal W P)
    (hb : ∀ n, MemLp (b n) ∞ μ) (hm : Measurable u₀) (hint : Integrable u₀ κ)
    (hKm : ∀ᵐ z ∂κ, Measurable (K u₀ z)) (hK1 : ∀ᵐ z ∂κ, Integrable (K u₀ z) μ)
    (hK2 : ∀ᵐ z ∂κ, MemLp (K u₀ z) 2 μ) :
    IsWickMildSolution P W b κ K 0 u₀ fun z _ ↦ u₀ z where
  measurable := hm.comp measurable_fst
  integrable := by
    have := hW.isProbabilityMeasure
    exact hint.comp_fst P
  ae_exists_isSkorokhodIntegralFun := by
    filter_upwards [hKm, hK1, hK2] with z hKz h1 h2
    exact ⟨_, hW.isSkorokhodIntegralFun hb hKz h1 h2, by simp⟩

end TauCeti
