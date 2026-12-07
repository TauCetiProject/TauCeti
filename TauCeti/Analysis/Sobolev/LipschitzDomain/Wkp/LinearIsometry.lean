/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
public import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.Wkp.Compactness

/-!
# Rellich–Kondrachov on isometric copies of Lipschitz domains

The higher-order Rellich–Kondrachov theorem
(`TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov`) is stated on the model space
`WithLp 2 (ℝ × E)`. Transporting `W^{k,p}` along a linear isometry
`e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` (`TauCeti.Wkp.compLinearIsometryEquiv`) carries it to any open
`Ω ⊆ F` whose image `e '' Ω` is a Lipschitz domain; by `TauCeti.isLipschitzDomainWith_image_iff`
this condition only involves local graph charts of `Ω` itself. For `F = ℂ` the isometries are
`Complex.equivRealProdL2` and `Complex.equivRealProdL2Swap`; the planar discs and half-discs are
treated in `TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Planar`.

This file proves, for a bounded such `Ω`, the higher-order Rellich–Kondrachov theorem: forgetting
the highest weak derivative is a compact operator `W^{k+1,p}(Ω) → W^{k,p}(Ω)` for every `k` and
every `1 ≤ p ≤ ∞`, and hence so are every truncation `W^{k,p}(Ω) → W^{j,p}(Ω)` with `j < k` and the
`Lᵖ` value map.

Such an `Ω` is a Lipschitz domain of `F` (`Set.IsLipschitzDomainWith.isLipschitzDomain` and
`Set.isLipschitzDomain_image_iff`), so the higher-order Morrey and Hölder embeddings and the zero
boundary values of `TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey` apply to it directly.

## Main declarations

* `TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image`: Rellich–Kondrachov
  on bounded open sets whose isometric image in the model space is a Lipschitz domain.
* `TauCeti.Wkp.isCompactOperator_toOrderL_of_isLipschitzDomainWith_image` and
  `TauCeti.Wkp.isCompactOperator_valueL_of_isLipschitzDomainWith_image`: truncation
  `W^{k,p}(Ω) → W^{j,p}(Ω)` for `j < k`, in particular the `Lᵖ` value map on `W^{k+1,p}(Ω)`, is
  compact.
* `TauCeti.Wkp.exists_subseq_tendsto_lowerOrder_of_isLipschitzDomainWith_image`: the
  sequential form.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Wkp

/-- **Rellich–Kondrachov on isometric copies of Lipschitz domains.** Let
`e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)` be a linear isometry and `Ω ⊆ F` a bounded open set whose image
`e '' Ω` is a Lipschitz domain. For `1 ≤ p ≤ ∞`, forgetting the highest weak derivative is a
compact operator `W^{k+1,p}(Ω) → W^{k,p}(Ω)` for every `k`. -/
theorem isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F}
    (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    IsCompactOperator (lowerOrderL (mu := volume) (Omega := Ω) (p := p) k) := by
  let W : Opens (WithLp 2 (ℝ × E)) := ⟨e '' (Ω : Set F), ((isLipschitzDomainWith_iff _ _).1 hΩ).1⟩
  have hUW : (Ω : Set F) = e ⁻¹' W := (e.toEquiv.preimage_image _).symm
  have hbW : IsBounded (W : Set (WithLp 2 (ℝ × E))) :=
    e.lipschitzWith.isBounded_image hb
  let T := compLinearIsometryEquiv (p := p) e.measurePreserving hUW
  have hK := ((isCompactOperator_lowerOrderL_of_isLipschitzDomainWith (p := p) hΩ hbW k).comp_clm
    (T (k + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (T k).toContinuousLinearEquiv.toContinuousLinearMap
  convert hK using 1
  ext1 u
  obtain ⟨v, rfl⟩ := (T (k + 1)).surjective u
  rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    lowerOrderL_apply, lowerOrderL_apply]
  exact lowerOrder_compLinearIsometryEquiv _ hUW k v

/-- **Compactness of truncation on Lipschitz domains.** Let `Ω` be a bounded open set whose
isometric image in the model space is a Lipschitz domain, and `1 ≤ p ≤ ∞`. For `j < k`, forgetting
the weak derivatives above order `j` is a compact operator `W^{k,p}(Ω) → W^{j,p}(Ω)`. -/
theorem isCompactOperator_toOrderL_of_isLipschitzDomainWith_image
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F}
    (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F))
    {j k : ℕ} (h : j < k) :
    IsCompactOperator (toOrderL (mu := volume) (Omega := Ω) (p := p) h.le) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact isCompactOperator_toOrderL_of_isCompactOperator_lowerOrderL (Nat.le_of_lt_succ h)
    (isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image e hΩ hb m)

/-- **Rellich–Kondrachov into `Lᵖ` at every order.** On a bounded open set whose isometric image in
the model space is a Lipschitz domain, the `Lᵖ` value map `W^{k+1,p}(Ω) → Lᵖ(Ω)` is compact, for
`1 ≤ p ≤ ∞`. -/
theorem isCompactOperator_valueL_of_isLipschitzDomainWith_image
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F}
    (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    IsCompactOperator (valueL (mu := volume) (Omega := Ω) (p := p) (k + 1)) :=
  isCompactOperator_valueL_of_isCompactOperator_lowerOrderL
    (isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image e hΩ hb k)

/-- On a bounded open set whose isometric image in the model space is a Lipschitz domain, a
bounded sequence in `W^{k+1,p}(Ω)` has a subsequence whose lower-order parts converge in
`W^{k,p}(Ω)`, for `1 ≤ p ≤ ∞`. -/
theorem exists_subseq_tendsto_lowerOrder_of_isLipschitzDomainWith_image
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) {Ω : Opens F}
    (hΩ : (e '' (Ω : Set F)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set F)) (k : ℕ)
    {u : ℕ → Wkp volume Ω p (k + 1)} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ w : Wkp volume Ω p k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ lowerOrder k (u (φ n))) atTop (𝓝 w) := by
  obtain ⟨w, φ, hφ, hw⟩ :=
    (isCompactOperator_lowerOrderL_of_isLipschitzDomainWith_image e hΩ hb k).exists_subseq_tendsto
      hu
  refine ⟨w, φ, hφ, ?_⟩
  simpa only [ContinuousLinearMap.coe_coe, lowerOrderL_apply k (u (φ _))] using hw

end Wkp

end TauCeti
