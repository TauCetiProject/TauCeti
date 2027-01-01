/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.DomainOfDependence

/-!
# Time functions on a subset of a manifold, and initial slices

Let `𝔤` be a time-oriented Lorentzian field on a subset `D` of a manifold. A *time function* on `D`
is a real function that is continuous on `D` and strictly increasing along every future causal curve
in `D`.

A curve that starts at a point where a time function attains its minimum over `D` is
past-inextendible in `D`. This applies to the one-point curves at the points of an initial slice
`{f = t₀}`, where `f ≥ t₀` on `D`. So if `S` is contained in this slice, no point of the slice
outside `S` belongs to the future domain of dependence of `S` in `D`.

## Main definitions

* `TauCeti.Manifold.TimeOrientedLorentzianFieldOn.IsTimeFunction`: time functions on `D`.

## Main results

In the namespace `TauCeti.Manifold.TimeOrientedLorentzianFieldOn`:

* `IsTimeFunction.isPastInextendibleIn`: curves from a minimum of a time function are
  past-inextendible.
* `IsTimeFunction.futureDomainOfDependenceIn_inter_eq`: the future domain of dependence of a
  subset of an initial slice meets the slice in that subset.
-/

public section

open Set

namespace TauCeti.Manifold.TimeOrientedLorentzianFieldOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {D : Set M}
  {𝔤 : TimeOrientedLorentzianFieldOn I D} {S : Set M} {γ : ℝ → M} {J : Set ℝ} {a : ℝ} {f : M → ℝ}

/-- A *time function* on `D` for a time-oriented Lorentzian field: a function that is continuous on
`D` and strictly increasing along every future causal curve in `D`. -/
structure IsTimeFunction (𝔤 : TimeOrientedLorentzianFieldOn I D) (f : M → ℝ) : Prop where
  /-- A time function is continuous on `D`. -/
  continuousOn : ContinuousOn f D
  /-- A time function is strictly increasing along future causal curves in `D`. -/
  strictMonoOn_comp : ∀ ⦃γ : ℝ → M⦄ ⦃J : Set ℝ⦄, 𝔤.IsFutureCausalCurveIn γ J →
    StrictMonoOn (f ∘ γ) J

/-- A time function on `D` is a time function on every subset of `D`. -/
theorem IsTimeFunction.restrict {D' : Set M} (hf : 𝔤.IsTimeFunction f) (h : D' ⊆ D) :
    (𝔤.restrict h).IsTimeFunction f :=
  ⟨hf.continuousOn.mono h, fun _ _ hγ ↦
    hf.strictMonoOn_comp ((isFutureCausalCurveIn_restrict_iff h).1 hγ).2⟩

/-- **Curves from a minimum of a time function are past-inextendible.** If a time function on `D`
attains its minimum over `D` at the starting point of a curve, the curve is past-inextendible in
`D`. -/
theorem IsTimeFunction.isPastInextendibleIn (hf : 𝔤.IsTimeFunction f) (ha : IsLeast J a)
    (hmin : IsMinOn f D (γ a)) : 𝔤.IsPastInextendibleIn γ J := by
  rw [isPastInextendibleIn_iff_of_isLeast ha]
  rintro ⟨δ, a', haa', hδ, hδa⟩
  have hlt := hf.strictMonoOn_comp hδ (left_mem_Icc.2 haa'.le) (right_mem_Icc.2 haa'.le) haa'
  have hle : f (γ a) ≤ f (δ a') := hmin (hδ.mapsTo (left_mem_Icc.2 haa'.le))
  rw [Function.comp_apply, Function.comp_apply, hδa] at hlt
  exact hlt.not_ge hle

/-- **Domains of dependence in a slab.** If a time function `f` on `D` satisfies `f ≥ t₀` on `D`,
and `S` is contained in the slice `{f = t₀}`, then the future domain of dependence of `S` in `D`
meets this slice exactly in `S ∩ D`. -/
theorem IsTimeFunction.futureDomainOfDependenceIn_inter_eq (hf : 𝔤.IsTimeFunction f) {t₀ : ℝ}
    (hD : ∀ x ∈ D, t₀ ≤ f x) (hS : ∀ x ∈ S, f x = t₀) :
    𝔤.futureDomainOfDependenceIn S ∩ {x | f x = t₀} = S ∩ D := by
  refine Subset.antisymm (fun p ⟨hp, hpt⟩ ↦ ?_) fun p hp ↦
    ⟨inter_subset_futureDomainOfDependenceIn hp, hS p hp.1⟩
  have hpD : p ∈ D := futureDomainOfDependenceIn_subset hp
  obtain ⟨_, _, hpS⟩ := (mem_futureDomainOfDependenceIn_iff.1 hp).2 (fun _ ↦ p) {0} 0
    isGreatest_singleton rfl
    (isFutureCausalCurveIn_singleton_iff.2 hpD)
    (hf.isPastInextendibleIn isLeast_singleton fun x hx ↦ hpt.trans_le (hD x hx))
  exact ⟨hpS, hpD⟩

end TauCeti.Manifold.TimeOrientedLorentzianFieldOn
