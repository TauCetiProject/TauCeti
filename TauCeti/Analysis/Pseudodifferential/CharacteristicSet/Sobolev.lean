/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.VectorValued
public import TauCeti.Analysis.Pseudodifferential.CharacteristicSet
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Localization
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Pseudodifferential.Microlocal
import TauCeti.Analysis.Pseudodifferential.MicrolocalCutoff

/-!
# Microlocal Sobolev regularity of systems

A symbol `a` of order `m` with values in `V →L[ℂ] W` and compact spatial support is a system of
pseudodifferential operators, the form in which an operator between vector bundles appears in local
frames; it acts on the Bessel-potential spaces `H^t(ℝⁿ; V)`. The `H^s` regularity of a
vector-valued distribution in a direction is measured by its `H^s` wave front set, the union of the
`H^s` wave front sets of its components (`Distribution.vectorSobolevWaveFrontSet`). This file proves
the two microlocal statements of the Sobolev calculus for systems:

* **the order shift**, `WF_{s - m}(Op(a) v) ⊆ WF_s(v)` for every `v ∈ H^t(ℝⁿ; V)`
  (`TauCeti.Symbol.vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`): a system of
  order `m` loses at most `m` orders of microlocal Sobolev regularity;
* **microlocal elliptic regularity**, `WF_{s + m}(v) ⊆ WF_s(Op(a) v) ∪ Char(a)`
  (`vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`):
  off its characteristic set a system gains back these `m` orders. Ellipticity of a system is
  invertibility of the matrix `a(x, ξ)`, not of its entries, so this does not follow entry by entry
  from the scalar statement
  `HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`.

These are the `H^s` refinements of the statements for the wave front set,
`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_quantizeSobolev_subset` and
`TauCeti.Symbol.vectorWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet`.

## The argument

The order shift is entrywise: the component of `Op(a) v` along a functional `ℓ` is a sum of scalar
quantizations of the coordinates of `v`
(`TauCeti.Symbol.mapCLM_toDistribution_quantizeSobolev_eq_sum`), and each of them loses at most `m`
orders (`HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`).

Elliptic regularity uses the microlocal parametrix of the system, with a scalar microlocal cutoff.
Let `a` be elliptic on the points `(x, ξ)` with `x ∈ U`, `ξ ∈ Γ` and `‖ξ‖ ≥ R`, and let
`(x₀, ξ₀) ∈ U × Γ`. A scalar symbol `c₁` of order `0`, the identity at large frequencies near
`(x₀, ξ₀)` and vanishing outside that set (`TauCeti.Symbol.exists_microlocalCutoff_of_mem`), gives
the cutoff `c = c₁ Id_V` and the parametrix identity

`Op(c) v = Op(q) (Op(a) v) - Op(e) v`, `q` of order `-m`, `e` smoothing

(`TauCeti.Symbol.exists_toDistr_quantizeSobolev_eq_sub`). The component of `Op(c) v` along `ℓ` is
`Op(c₁) (ℓ v)` (`TauCeti.Symbol.postcomp_quantizeSobolev_map_smulRight_id`). If `Op(a) v` is
microlocally `H^s` at `(x₀, ξ₀)`, then `Op(q) (Op(a) v)` is microlocally `H^{s + m}` there by the
order shift, and `Op(e) v` lies in every `H^r`. So `Op(c₁) (ℓ v)` is microlocally `H^{s + m}` at
`(x₀, ξ₀)`, and since `c₁` is elliptic of order `0` near `(x₀, ξ₀)`, so is `ℓ v`
(`HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §7
  (microlocal parametrices, `WF(u) ⊆ WF(Pu) ∪ Char(P)`).
* L. Hörmander, *Lectures on Nonlinear Hyperbolic Differential Equations*, Springer, 1997,
  §11.1 (the `H^s` wave front set and its behaviour under pseudodifferential operators).
-/

public section

noncomputable section

open Set TemperedDistribution Distribution
open scoped BesselPotentialSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*}

section OrderShift

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Systems lose their order microlocally.** For a symbol `a` of order `m` with values in
`V →L[ℂ] W` and compact spatial support, where `V` is finite-dimensional, and every
`v ∈ H^t(ℝⁿ; V)`, `WF_{s - m}(Op(a) v) ⊆ WF_s(v)`, for the `H^s` wave front sets of
vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet (s - m) ⊆
        (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet s := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  intro v p hp
  let b := Module.finBasis ℂ V
  obtain ⟨ℓ, hp⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  -- The component of `Op(a) v` along `ℓ` is a sum of scalar quantizations of components of `v`.
  rw [mapCLM_toDistribution_quantizeSobolev_eq_sum ha b ℓ t v] at hp
  obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 (sobolevWaveFrontSet_sum_subset _ _ _ hp)
  refine sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet s
    (b.coord j).toContinuousLinearMap _ ?_
  rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp]
  exact (ha.map _).sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset s _ hj

end OrderShift

section EllipticRegularity

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- **Microlocal Sobolev elliptic regularity for systems on a conic region.** Let the symbol `a` of
order `m` with values in `V →L[ℂ] W` and compact spatial support be elliptic on the points `(x, ξ)`
with `x ∈ U`, `ξ ∈ Γ` and `‖ξ‖ ≥ R`, for an open set `U` and an open cone `Γ`. Then for every
`v ∈ H^t(ℝⁿ; V)`, `WF_{s + m}(v) ∩ (U × Γ) ⊆ WF_s(Op(a) v)`, for the `H^s` wave front sets of
vector-valued distributions. -/
theorem vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ (v : H^{t}(CoordinateSpace n, V)) {U Γ : Set (CoordinateSpace n)}, IsOpen U → IsOpen Γ →
      (∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) → ∀ {R : ℝ},
        a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖} →
        (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet (s + m) ∩ U ×ˢ Γ ⊆
          (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet s := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  intro v U Γ hU hΓ hcone R hell
  rintro ⟨x₀, ξ₀⟩ ⟨hp, hx₀, hξ₀⟩
  by_contra hY
  -- A scalar microlocal cutoff `c₁`, the identity near `(x₀, ξ₀)` and supported where `a` is
  -- elliptic, and the microlocal parametrix identity `Op(c) v = Op(q) (Op(a) v) - Op(e) v` for
  -- `c = c₁ Id_V`.
  obtain ⟨c₁, hc₁, hc₁S, U', Γ', hU', hx₀', hΓ', hξ₀', hcone', R', hc₁1⟩ :=
    exists_microlocalCutoff_of_mem (V := ℂ) hU hx₀ hΓ hξ₀ hcone R
  set Ψ := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
    (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ
  obtain ⟨q, hq, e, he, hes, hid⟩ := exists_toDistr_quantizeSobolev_eq_sub ha hell
    (hc₁.map Ψ) (c := c₁.map Ψ) fun p hp ↦ by simp [Ψ, hc₁S p hp]
  -- A component `ℓ v` of `v` is not microlocally `H^{s + m}` at `(x₀, ξ₀)`, so neither is
  -- `Op(c₁) (ℓ v) = ℓ (Op(c) v)`, since `c₁` is elliptic of order `0` near `(x₀, ξ₀)`.
  obtain ⟨ℓ, hℓ⟩ := mem_vectorSobolevWaveFrontSet_iff.1 hp
  obtain ⟨-, hξ0, hℓ⟩ := mem_sobolevWaveFrontSet_iff.1 hℓ
  have h : (x₀, ξ₀) ∈ (toDistribution ⊤ (c₁.quantizeSobolev hc₁ t
      (BesselPotentialSpace.postcomp _ t 2 ℓ v)).toDistr).sobolevWaveFrontSet (s + m) := by
    refine mem_sobolevWaveFrontSet_iff.2 ⟨trivial, hξ0, fun h ↦ hℓ ?_⟩
    have h' := hc₁.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev
      (hU'.mem_nhds hx₀') hΓ' hcone' hξ₀'
      (isEllipticOn_of_coefficient_eq_id fun p hp ↦ hc₁1 p.1 hp.1 p.2 hp.2.1 hp.2.2) h
    rwa [add_zero, BesselPotentialSpace.toDistribution_toDistr_postcomp] at h'
  rw [← postcomp_quantizeSobolev_map_smulRight_id hc₁ ℓ t v,
    BesselPotentialSpace.toDistribution_toDistr_postcomp, hid t v, map_sub, map_sub] at h
  rcases sobolevWaveFrontSet_sub_subset _ _ _ h with h | h
  · -- The component of `Op(q) (Op(a) v)` is `H^{s + m}` wherever `Op(a) v` is `H^s`.
    rw [← sub_neg_eq_add] at h
    exact hY (vectorSobolevWaveFrontSet_toDistribution_quantizeSobolev_subset hq s (t - m) _
      (sobolevWaveFrontSet_mapCLM_subset_vectorSobolevWaveFrontSet _ ℓ _ h))
  · -- The component of `Op(e) v` lies in every `H^r`, since `e` is smoothing.
    rw [← BesselPotentialSpace.toDistribution_toDistr_postcomp,
      MemSobolev.sobolevWaveFrontSet_toDistribution_eq_empty (by
        rw [BesselPotentialSpace.toDistr_postcomp]
        exact (hes.memSobolev_toDistr_quantizeSobolev he t (s + m) v).postcomp ℓ)] at h
    exact h

/-- **Microlocal Sobolev elliptic regularity for systems.** For a symbol `a` of order `m` with
values in `V →L[ℂ] W` and compact spatial support, and every `v ∈ H^t(ℝⁿ; V)`, every direction in
which `v` is not `H^{s + m}` is one in which `Op(a) v` is not `H^s`, or a characteristic point of
`a`: `WF_{s + m}(v) ⊆ WF_s(Op(a) v) ∪ Char(a)`. -/
theorem vectorSobolevWaveFrontSet_toDistribution_subset_quantizeSobolev_union_characteristicSet
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (s t : ℝ) :
    haveI : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    ∀ v : H^{t}(CoordinateSpace n, V),
      (toDistribution ⊤ v.toDistr).vectorSobolevWaveFrontSet (s + m) ⊆
        (toDistribution ⊤ (a.quantizeSobolev ha t v).toDistr).vectorSobolevWaveFrontSet s ∪
          a.characteristicSet := by
  intro v
  exact subset_union_characteristicSet (fun _ hp ↦ (vectorSobolevWaveFrontSet_subset _ _ hp).2)
    (vectorSobolevWaveFrontSet_toDistribution_inter_subset_quantizeSobolev_of_isEllipticOn ha s t
      v)

end EllipticRegularity

end Symbol

end TauCeti
