/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
import TauCeti.Data.ENNReal.Inv

/-!
# Higher-order Morrey embeddings on bounded Lipschitz domains

Let `Ω ⊆ ℝ × E` be a bounded Lipschitz domain of dimension `n`, let `1 ≤ p < ∞` and let `k ≥ 1`
with `n < k p`. Every `u ∈ W^{k,p}(Ω)` has a representative which extends continuously to the
closure of `Ω` and is Hölder there, and the resulting map `W^{k,p}(Ω) → C^{0,γ}(closure Ω)` is a
bounded linear map. In particular members of `W^{k,p}(Ω)` with `n < k p` have continuous
representatives up to the boundary.

The proof lowers the order to `W^{1,q}(Ω)` with `n < q < ∞` with the embedding
`TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomainWith`, which holds whenever
`1/p - k/n ≤ 1/q ≤ 1/p` and so also covers `k p ≥ n`, where the first-order Sobolev embedding
has no finite target, and then applies Morrey's embedding
`TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith`. The resulting Hölder exponent is
`1 - n/q`.

* If `k p < n < (k + 1) p`, the choice `1/q = 1/p - k/n` gives the sharp exponent
  `1 - n/q = k + 1 - n/p` for `W^{k+1,p}(Ω)`.
* If `k p ≥ n`, every `q > n` with `q ≥ p` is allowed and every exponent below `1` is reached.
* For `W^{k,p}(Ω)` with `n < k p`, the choice `q = k p` gives the exponent `1 - n/(k p)`.

Composed with the compact inclusion of Hölder spaces, the embedding into `C^{0,β}(closure Ω)` is a
compact operator for every `β` below the respective exponent.

## Main declarations

* `TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith`: the embedding
  `W^{k+1,p}(Ω) →L[ℝ] C^{0,1-n/q}(closure Ω)` for `1/p - k/n ≤ 1/q ≤ 1/p` and `n < q < ∞`.
* `TauCeti.Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomainWith`: the embedding into
  `C^{0,β}(closure Ω)` is compact for every `β < 1 - n/q`.
* `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith`: for `n < k p` the Hölder
  embedding `W^{k,p}(Ω) →L[ℝ] C^{0,1-n/(k p)}(closure Ω)`.
* `TauCeti.Wkp.exists_isCompactOperator_holder_of_isLipschitzDomainWith`: the embedding into
  `C^{0,β}(closure Ω)` is compact for every `β < 1 - n/(k p)`.
* `TauCeti.Wkp.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith`: for `n < k p` every
  `u ∈ W^{k,p}(Ω)` has a representative continuous on `closure Ω`.
* `TauCeti.fact_one_le_coe_two_mul`: the instance `Fact (1 ≤ 2 p)` from `Fact (1 ≤ p)`, so
  that `W^{1,2p}(Ω)` is a normed space.
* `TauCeti.Wkp.exists_sobolevEmbeddingL_two_mul_of_isLipschitzDomain`: for `n < 2 p` and `p < ∞`,
  the embedding `W^{2,p}(Ω) →L[ℝ] W^{1,2p}(Ω)` on a bounded Lipschitz domain of a Euclidean space,
  given intrinsically (`Set.IsLipschitzDomain`).
* `TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier`: for `n < 2 p` and `p < ∞`,
  every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` has a representative continuous on `closure Ω` that
  vanishes on `frontier Ω`.
* `TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain`: the
  same on a bounded Lipschitz domain of a Euclidean space, given intrinsically
  (`Set.IsLipschitzDomain`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.3, Theorem 6 (ii).
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.12, Part II, and
  Theorem 6.3, Part IV.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Higher-order Morrey embedding on bounded Lipschitz domains.** If `Ω ⊆ ℝ × E` is a bounded
Lipschitz domain of dimension `n`, `1 ≤ p`, and `1/p - k/n ≤ 1/q ≤ 1/p` with `n < q < ∞`, then
every `u ∈ W^{k+1,p}(Ω)` agrees almost everywhere on `Ω` with a function on `closure Ω` which is
Hölder of exponent `1 - n/q`, and this representative depends linearly and boundedly on `u`. At
`1/q = 1/p - k/n`, possible when `k p < n < (k + 1) p` (or `n < p` for `k = 0`), the exponent is
the sharp `1 - n/q = k + 1 - n/p`; when `k p ≥ n` every exponent below `1` is reached. By
`IsOpen.ext_closure_of_ae_eq` the representative is unique. -/
theorem Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith (k : ℕ) {q : ℝ≥0}
    (hq : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < q)
    (hq₁ : p⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + k * (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hq₂ : (q : ℝ≥0∞)⁻¹ ≤ p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : Wkp volume Ω p (k + 1) →L[ℝ] HolderSpace (1 - finrank ℝ (WithLp 2 (ℝ × E)) / q)
        (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) :=
    ⟨ENNReal.inv_le_one.1 (hq₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨T₁, hT₁⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomainWith k ENNReal.coe_ne_top hq₁ hq₂ hΩ hb
  obtain ⟨M, hM⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomainWith hq hΩ hb
  refine ⟨M.comp T₁, fun u ↦ ?_⟩
  filter_upwards [hM (T₁ u), (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hT₁ u)]
    with x h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, h₁ hx, h₂ hx]

/-- **Higher-order Morrey compactness on bounded Lipschitz domains.** Under the hypotheses of
`TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith`, for every `β < 1 - n/q` the
Hölder representative gives a compact operator `W^{k+1,p}(Ω) → C^{0,β}(closure Ω)`. -/
theorem Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomainWith (k : ℕ) {q : ℝ≥0}
    (hq : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < q)
    (hq₁ : p⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + k * (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (hq₂ : (q : ℝ≥0∞)⁻¹ ≤ p⁻¹)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {β : ℝ≥0}
    (hβ : β < 1 - finrank ℝ (WithLp 2 (ℝ × E)) / q) :
    ∃ T : Wkp volume Ω p (k + 1) →L[ℝ] HolderSpace β (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) :=
    ⟨ENNReal.inv_le_one.1 (hq₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨T₁, hT₁⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomainWith k ENNReal.coe_ne_top hq₁ hq₂ hΩ hb
  obtain ⟨K, hK, hKv⟩ := W1p.exists_isCompactOperator_holder_of_isLipschitzDomainWith hq hΩ hb hβ
  refine ⟨K.comp T₁, hK.comp_clm T₁, fun u ↦ ?_⟩
  filter_upwards [hKv (T₁ u), (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hT₁ u)]
    with x h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, h₁ hx, h₂ hx]

/-- **Hölder embedding of `W^{k,p}` with `n < k p` on bounded Lipschitz domains.** If
`Ω ⊆ ℝ × E` is a bounded Lipschitz domain of dimension `n`, `1 ≤ p < ∞` and `n < k p`, then
every `u ∈ W^{k,p}(Ω)` agrees almost everywhere on `Ω` with a function on `closure Ω` which is
Hölder of the positive exponent `1 - n/(k p)`, depending linearly and boundedly on `u`. This is
the case `q = k p` of `TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith`, which
gives larger exponents. -/
theorem Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {k : ℕ} (hkp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < k * p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : Wkp volume Ω p k →L[ℝ] HolderSpace (1 - finrank ℝ (WithLp 2 (ℝ × E)) / (k * p))
        (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value k u x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp.le
  exact Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith j hkp hq₁ hq₂ hΩ hb

/-- **Hölder compactness of `W^{k,p}` with `n < k p` on bounded Lipschitz domains.** Under the
hypotheses of `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith`, for every
`β < 1 - n/(k p)` the Hölder representative gives a compact operator
`W^{k,p}(Ω) → C^{0,β}(closure Ω)`. -/
theorem Wkp.exists_isCompactOperator_holder_of_isLipschitzDomainWith {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℕ} (hkp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < k * p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {β : ℝ≥0}
    (hβ : β < 1 - finrank ℝ (WithLp 2 (ℝ × E)) / (k * p)) :
    ∃ T : Wkp volume Ω p k →L[ℝ] HolderSpace β (closure (Ω : Set (WithLp 2 (ℝ × E)))) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value k u x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp.le
  exact Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomainWith j hkp hq₁ hq₂ hΩ hb hβ

/-- **Continuous representatives of `W^{k,p}` up to the boundary.** If `Ω ⊆ ℝ × E` is a bounded
Lipschitz domain of dimension `n`, `1 ≤ p < ∞` and `n < k p`, then every `u ∈ W^{k,p}(Ω)` agrees
almost everywhere on `Ω` with a function continuous on `closure Ω`. -/
theorem Wkp.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℕ} (hkp : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0) < k * p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : Wkp volume Ω p k) :
    ∃ f : WithLp 2 (ℝ × E) → ℝ, ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      Wkp.value k u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  -- Lower the order to `W^{1,k p}(Ω)` and use the first-order representative, `n < k p`.
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp.le
  have : Fact (1 ≤ ((((j + 1 : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞)) :=
    ⟨ENNReal.inv_le_one.1 (hq₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨T, hT⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomainWith j ENNReal.coe_ne_top hq₁ hq₂ hΩ hb
  obtain ⟨f, hf, hTf⟩ :=
    W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith hkp hΩ hb (T u)
  exact ⟨f, hf, (hT u).symm.trans hTf⟩

/-- The exponent `2 p` is at least `1` whenever `p` is: the instance that makes `W^{1,2p}` and
`L^{2p}` normed spaces in the embedding `W^{2,p} → W^{1,2p}`. -/
instance fact_one_le_coe_two_mul {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] :
    Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) :=
  ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact le_mul_of_one_le_left zero_le one_le_two)⟩

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {U : Opens F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The Sobolev embedding `W^{2,p} → W^{1,2p}` on a Euclidean Lipschitz domain.** Let `U` be a
bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, modelled on `E`, and let `n < 2 p` and `p < ∞`. Then `W^{2,p}(U)` embeds
continuously in `W^{1,2p}(U)`, preserving the value and the weak gradient: a subcritical gain,
since `1/p - 1/(2p) < 1/n`. -/
theorem Wkp.exists_sobolevEmbeddingL_two_mul_of_isLipschitzDomain {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))]
    (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) (hU : (U : Set F).IsLipschitzDomain E)
    (hb : IsBounded (U : Set F)) :
    ∃ T : Wkp volume U p 2 →L[ℝ] Wkp volume U ((2 * p : ℝ≥0) : ℝ≥0∞) 1,
      ∀ u, Wkp.value 1 (T u) =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u ∧
        Wkp.iteratedGradient 0 (T u) =ᵐ[volume.restrict (U : Set F)]
          Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hps : (p : ℝ≥0∞)⁻¹ < ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ := by
    have h2p : ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 * p : ℝ≥0) : ℝ≥0∞)⁻¹ = (p : ℝ≥0∞)⁻¹ := by
      simp [ENNReal.mul_inv, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel]
    rw [← h2p]
    refine ENNReal.add_lt_add_left (ENNReal.inv_ne_top.2 (by simpa using hp0))
      (ENNReal.inv_lt_inv.2 (by exact_mod_cast hpn))
  obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
    (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := volume)
      ENNReal.coe_ne_top hps hU hb)
  exact Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq le_rfl S hS 0

/-- **Continuous representatives with zero boundary values on a Euclidean Lipschitz domain.** Let
`U` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F`
of dimension `n`, modelled on `E`, and let `n < 2 p` and `p < ∞`. Every `u ∈ W^{2,p}(U)` whose
first-order part lies in `W^{1,p}_0(U)` agrees almost everywhere on `U` with a function continuous
on `closure U` that vanishes on `frontier U`. -/
theorem Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain
    (hp_top : p ≠ ⊤) (hpn : (finrank ℝ F : ℝ≥0∞) < 2 * p) (hU : (U : Set F).IsLipschitzDomain E)
    (hb : IsBounded (U : Set F)) {u : Wkp volume U p 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume U p) :
    ∃ ū : F → ℝ, ContinuousOn ū (closure (U : Set F)) ∧
      Wkp.value 2 u =ᵐ[volume.restrict (U : Set F)] ū ∧ EqOn ū 0 (frontier (U : Set F)) := by
  lift p to ℝ≥0 using hp_top
  -- `W^{2,p}(U)` embeds in `W^{1,2p}(U)`.
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_two_mul_of_isLipschitzDomain hpn hU hb
  -- Morrey's embedding for `W^{1,2p}(U)`, `n < 2 p`.
  obtain ⟨ū, hcont, hTū⟩ := W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain
    (by exact_mod_cast hpn) hU hb (Wkp.firstOrder 0 (T u))
  rw [Wkp.value_firstOrder] at hTū
  have huū : Wkp.value 2 u =ᵐ[volume.restrict (U : Set F)] ū := (hT u).1.symm.trans hTū
  refine ⟨ū, hcont, huū, ?_⟩
  rcases (frontier (U : Set F)).eq_empty_or_nonempty with hfr | hfr
  · rw [hfr]
    exact eqOn_empty _ _
  -- Carry `U` by an affine isometry `g` onto a Lipschitz domain of the model space.
  obtain ⟨g, L, hL⟩ := hU.exists_isLipschitzDomainWith_image hb hfr
  let V : Opens (WithLp 2 (ℝ × E)) := ⟨g '' U, g.toHomeomorph.isOpenMap _ U.isOpen⟩
  have hVU : (V : Set (WithLp 2 (ℝ × E))) = g.symm ⁻¹' U := g.toEquiv.image_eq_preimage_symm _
  have hVb : IsBounded (V : Set (WithLp 2 (ℝ × E))) :=
    g.lipschitzWith.isBounded_image hb
  exact (W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier_of_affineIsometryEquiv (p := p)
    (Ω := V) ENNReal.coe_ne_top hL hVb g hVU (v := 0) (f₂ := 0) hcont continuousOn_const
    (by rw [Wkp.value_firstOrder]; exact huū) (by
      rw [W1p.value_zero]
      exact Lp.coeFn_zero _ _ _)).1 (by rwa [sub_zero])

end Intrinsic

/-- **Continuous representatives with zero boundary values.** If `Ω ⊆ ℝ × E` is a bounded
Lipschitz domain of dimension `n` and `n < 2 p`, `p < ∞`, then every `u ∈ W^{2,p}(Ω)` whose
first-order part lies in `W^{1,p}_0(Ω)` agrees almost everywhere on `Ω` with a function continuous
on `closure Ω` that vanishes on `frontier Ω`. This is the case of the model space of
`TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain`. -/
theorem Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier (hp_top : p ≠ ⊤)
    (hpn : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞) < 2 * p)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : Wkp volume Ω p 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω p) :
    ∃ ū : WithLp 2 (ℝ × E) → ℝ, ContinuousOn ū (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      Wkp.value 2 u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] ū ∧
      EqOn ū 0 (frontier (Ω : Set (WithLp 2 (ℝ × E)))) :=
  Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain hp_top hpn
    hΩ.isLipschitzDomain hb hu0

end TauCeti

end
