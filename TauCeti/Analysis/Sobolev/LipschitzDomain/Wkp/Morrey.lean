/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
public import TauCeti.Data.ENNReal.Mul
import TauCeti.Data.ENNReal.Inv

/-!
# Higher-order Morrey embeddings on bounded Lipschitz domains

Let `Ω` be a bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space
`F` of dimension `n`, such as `EuclideanSpace ℝ (Fin n)`, let `μ` be an additive Haar measure on
`F`, let `1 ≤ p < ∞` and let `k ≥ 1` with `n < k p`. Every `u ∈ W^{k,p}(Ω)` has a representative
which extends continuously to the closure of `Ω` and is Hölder there, and the resulting map
`W^{k,p}(Ω) → C^{0,γ}(closure Ω)` is a bounded linear map. In particular members of `W^{k,p}(Ω)`
with `n < k p` have continuous representatives up to the boundary.

The proof lowers the order to `W^{1,q}(Ω)` with `n < q < ∞` with the embedding
`TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain`, which holds whenever
`1/p - k/n ≤ 1/q ≤ 1/p` and so also covers `k p ≥ n`, where the first-order Sobolev embedding
has no finite target, and then applies Morrey's embedding
`TauCeti.W1p.exists_morreyEmbeddingL_of_isLipschitzDomain`. The resulting Hölder exponent is
`1 - n/q`.

* If `k p < n < (k + 1) p`, the choice `1/q = 1/p - k/n` gives the sharp exponent
  `1 - n/q = k + 1 - n/p` for `W^{k+1,p}(Ω)`.
* If `k p ≥ n`, every `q > n` with `q ≥ p` is allowed and every exponent below `1` is reached.
* For `W^{k,p}(Ω)` with `n < k p`, the choice `q = k p` gives the exponent `1 - n/(k p)`.

Composed with the compact inclusion of Hölder spaces, the embedding into `C^{0,β}(closure Ω)` is a
compact operator for every `β` below the respective exponent. The compactness statements include
the infinite exponents: for `k p ≥ n`, and also for `p = ∞`, the embedding of
`W^{k+1,p}(Ω)` into `C^{0,β}(closure Ω)` is compact for every `β < 1`. At `p = ∞` the order is
lowered to `W^{1,∞}(Ω)` by forgetting derivatives, and the first-order theorem
`TauCeti.W1p.exists_isCompactOperator_holder_of_isLipschitzDomain` applies.

## Main declarations

* `TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomain`: the embedding
  `W^{k+1,p}(Ω) →L[ℝ] C^{0,1-n/q}(closure Ω)` for `1/p - k/n ≤ 1/q ≤ 1/p` and `n < q < ∞`.
* `TauCeti.Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomain`: the embedding into
  `C^{0,β}(closure Ω)` is compact for every `β < 1 - n/q`.
* `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomain`: for `n < k p` the Hölder
  embedding `W^{k,p}(Ω) →L[ℝ] C^{0,1-n/(k p)}(closure Ω)`.
* `TauCeti.Wkp.exists_isCompactOperator_holder_of_isLipschitzDomain`: the embedding into
  `C^{0,β}(closure Ω)` is compact for every `β < 1 - n/(k p)`.
* `TauCeti.Wkp.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain`: for `n < k p` every
  `u ∈ W^{k,p}(Ω)` has a representative continuous on `closure Ω`.
* `TauCeti.Wkp.exists_sobolevEmbeddingL_two_mul_of_isLipschitzDomain`: for `n < 2 p` and `p < ∞`,
  the embedding `W^{2,p}(Ω) →L[ℝ] W^{1,2p}(Ω)`, preserving the gradient.
* `TauCeti.Wkp.exists_continuousOn_closure_ae_eq_and_eqOn_frontier_of_isLipschitzDomain`: for
  `n < 2 p` and `p < ∞`, every `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` has a representative continuous on
  `closure Ω` that vanishes on `frontier Ω`.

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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {Ω U : Opens F} {mu : Measure F}
  [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- A target exponent `q = ∞` can be replaced by a finite one: if `β < 1`, some finite `q ≥ p` has
`β < 1 - n/q`. -/
private theorem exists_ne_top_le_and_lt_one_sub_div (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) {β : ℝ≥0∞}
    (hβ : β < 1) : ∃ q ≠ ∞, p ≤ q ∧ β < 1 - n / q := by
  have h0 : 1 - β ≠ 0 := (tsub_pos_of_lt hβ).ne'
  have hmax : max p (n / (1 - β)) < ∞ :=
    max_lt hp.lt_top (ENNReal.div_lt_top (ENNReal.natCast_ne_top n) h0)
  obtain ⟨q, hq, hq_top⟩ := exists_between hmax
  have hnq : (n : ℝ≥0∞) / q < 1 - β :=
    ENNReal.div_lt_of_lt_mul ((ENNReal.div_lt_iff (.inl h0)
      (.inl (ENNReal.sub_ne_top ENNReal.one_ne_top))).1 ((le_max_right _ _).trans_lt hq)
        |>.trans_eq (mul_comm _ _))
  exact ⟨q, hq_top.ne, (le_max_left _ _).trans hq.le,
    lt_tsub_iff_right.2 (by rw [add_comm]; exact lt_tsub_iff_right.1 hnq)⟩

/-- **Higher-order Morrey embedding on bounded Lipschitz domains.** Let `Ω` be a bounded Lipschitz
domain in a nontrivial finite-dimensional real inner product space `F` of dimension `n`, with an
additive Haar measure `μ`. If `1 ≤ p`, and `1/p - k/n ≤ 1/q ≤ 1/p` with `n < q < ∞`, then every
`u ∈ W^{k+1,p}(Ω)` agrees `μ`-almost everywhere on `Ω` with a function on `closure Ω` which is
Hölder of exponent `1 - n/q`, and this representative depends linearly and boundedly on `u`. At
`1/q = 1/p - k/n`, possible when `k p < n < (k + 1) p` (or `n < p` for `k = 0`), the exponent is
the sharp `1 - n/q = k + 1 - n/p`; when `k p ≥ n` every exponent below `1` is reached. By
`IsOpen.ext_closure_of_ae_eq` the representative is unique. -/
theorem Wkp.exists_morreyEmbeddingL_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0}
    (hq : (finrank ℝ F : ℝ≥0) < q) (hq₁ : p⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hq₂ : (q : ℝ≥0∞)⁻¹ ≤ p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] HolderSpace (1 - finrank ℝ F / q) (closure (Ω : Set F)) ℝ,
      ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  have : Fact (1 ≤ (q : ℝ≥0∞)) :=
    ⟨ENNReal.inv_le_one.1 (hq₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨T₁, hT₁⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k ENNReal.coe_ne_top hq₁ hq₂ hΩ hb
  obtain ⟨M, hM⟩ := W1p.exists_morreyEmbeddingL_of_isLipschitzDomain (mu := mu) hq hΩ hb
  refine ⟨M.comp T₁, fun u ↦ ?_⟩
  filter_upwards [hM (T₁ u), (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hT₁ u)]
    with x h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, h₁ hx, h₂ hx]

/-- **Higher-order Morrey compactness on bounded Lipschitz domains.** Let `Ω` be a bounded Lipschitz
domain in a nontrivial finite-dimensional real inner product space `F` of dimension `n`, with an
additive Haar measure. If `1 ≤ p` and `1/p - k/n ≤ 1/q ≤ 1/p` with `q ≤ ∞`, then for every
`β < 1 - n/q` the Hölder representative gives a compact operator
`W^{k+1,p}(Ω) → C^{0,β}(closure Ω)`. The bound on `β` forces `n < q`. When `k p ≥ n`, and also
when `p = ∞`, the choice `q = ∞` gives every `β < 1`. -/
theorem Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞}
    (hq₁ : p⁻¹ ≤ q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹) (hq₂ : q⁻¹ ≤ p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ F / q) :
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  have hβ1 : (β : ℝ≥0∞) < 1 := hβ.trans_le tsub_le_self
  -- It suffices to lower the order to `W^{1,r}(Ω)` for some `r` with `β < 1 - n/r`.
  suffices h : ∃ (r : ℝ≥0∞) (_ : Fact (1 ≤ r)) (S : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω r),
      (β : ℝ≥0∞) < 1 - finrank ℝ F / r ∧
        ∀ u, W1p.value (S u) =ᵐ[mu.restrict (Ω : Set F)] Wkp.value (k + 1) u by
    obtain ⟨r, _, S, hβr, hS⟩ := h
    obtain ⟨K, hK, hKv⟩ :=
      W1p.exists_isCompactOperator_holder_of_isLipschitzDomain (mu := mu) hΩ hb hβr
    refine ⟨K.comp S, hK.comp_clm S, fun u ↦ ?_⟩
    filter_upwards [hKv (S u), (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hS u)]
      with x h₁ h₂ hx
    rw [ContinuousLinearMap.comp_apply, h₁ hx, h₂ hx]
  rcases eq_or_ne p ∞ with rfl | hp
  · exact ⟨∞, inferInstance, Wkp.firstOrderL k, by simpa using hβ1, fun u ↦ by
      rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]⟩
  obtain ⟨r, hr, hr₁, hr₂, hβr⟩ : ∃ r ≠ ∞, p⁻¹ ≤ r⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ ∧ r⁻¹ ≤ p⁻¹ ∧
      (β : ℝ≥0∞) < 1 - finrank ℝ F / r := by
    rcases eq_or_ne q ∞ with rfl | hq
    · obtain ⟨r, hr, hpr, hβr⟩ := exists_ne_top_le_and_lt_one_sub_div (finrank ℝ F) hp hβ1
      exact ⟨r, hr, hq₁.trans (by gcongr; simp), ENNReal.inv_le_inv.2 hpr, hβr⟩
    · exact ⟨q, hq, hq₁, hq₂, hβ⟩
  have : Fact (1 ≤ r) := ⟨ENNReal.inv_le_one.1 (hr₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨S, hS⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k hr hr₁ hr₂ hΩ hb
  exact ⟨r, inferInstance, S, hβr, hS⟩

/-- **Hölder embedding of `W^{k,p}` with `n < k p` on bounded Lipschitz domains.** Let `Ω` be a
bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, with an additive Haar measure `μ`. If `1 ≤ p < ∞` and `n < k p`, then every
`u ∈ W^{k,p}(Ω)` agrees `μ`-almost everywhere on `Ω` with a function on `closure Ω` which is
Hölder of the positive exponent `1 - n/(k p)`, depending linearly and boundedly on `u`. This is
the case `q = k p` of `TauCeti.Wkp.exists_morreyEmbeddingL_of_isLipschitzDomain`, which gives
larger exponents. -/
theorem Wkp.exists_holderEmbeddingL_of_isLipschitzDomain {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {k : ℕ} (hkp : (finrank ℝ F : ℝ≥0) < k * p) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ T : Wkp mu Ω p k →L[ℝ] HolderSpace (1 - finrank ℝ F / (k * p)) (closure (Ω : Set F)) ℝ,
      ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value k u x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv hkp.le
  exact Wkp.exists_morreyEmbeddingL_of_isLipschitzDomain j hkp hq₁ hq₂ hΩ hb

/-- **Hölder compactness of `W^{k,p}` with `n < k p` on bounded Lipschitz domains.** Let `Ω` be a
bounded Lipschitz domain in a nontrivial finite-dimensional real inner product space `F` of
dimension `n`, with an additive Haar measure, and let `1 ≤ p ≤ ∞`. For every `β < 1 - n/(k p)` the
Hölder representative gives a compact operator `W^{k,p}(Ω) → C^{0,β}(closure Ω)`. The bound on `β`
forces `n < k p`, and at `p = ∞` it reads `β < 1`. -/
theorem Wkp.exists_isCompactOperator_holder_of_isLipschitzDomain {k : ℕ}
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < 1 - finrank ℝ F / (k * p)) :
    ∃ T : Wkp mu Ω p k →L[ℝ] HolderSpace β (closure (Ω : Set F)) ℝ,
      IsCompactOperator T ∧
        ∀ u, ∀ᵐ x ∂mu, ∀ hx : x ∈ Ω, T u ⟨x, subset_closure hx⟩ = Wkp.value k u x := by
  have hkp : (finrank ℝ F : ℝ≥0∞) < k * p := by
    have h : (finrank ℝ F : ℝ≥0∞) / (k * p) < 1 := tsub_pos_iff_lt.1 (zero_le.trans_lt hβ)
    rwa [ENNReal.div_lt_iff (.inr (Nat.cast_ne_zero.2 finrank_pos.ne'))
      (.inr (ENNReal.natCast_ne_top _)), one_mul] at h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  obtain ⟨hq₁, hq₂⟩ : p⁻¹ ≤ (((j + 1 : ℕ) : ℝ≥0∞) * p)⁻¹ + j * (finrank ℝ F : ℝ≥0∞)⁻¹ ∧
      (((j + 1 : ℕ) : ℝ≥0∞) * p)⁻¹ ≤ p⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · lift p to ℝ≥0 using hp
      exact_mod_cast ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv (by exact_mod_cast hkp.le)
  exact Wkp.exists_isCompactOperator_morrey_of_isLipschitzDomain j hq₁ hq₂ hΩ hb hβ

/-- **Continuous representatives of `W^{k,p}` up to the boundary.** Let `Ω` be a bounded Lipschitz
domain in a nontrivial finite-dimensional real inner product space `F` of dimension `n`, with an
additive Haar measure `μ`. If `1 ≤ p ≤ ∞` and `n < k p`, then every `u ∈ W^{k,p}(Ω)` agrees
`μ`-almost everywhere on `Ω` with a function continuous on `closure Ω`. -/
theorem Wkp.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain {k : ℕ}
    (hkp : (finrank ℝ F : ℝ≥0∞) < k * p) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : Wkp mu Ω p k) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      Wkp.value k u =ᵐ[mu.restrict (Ω : Set F)] f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hkp)
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain ⟨f, hf, huf⟩ := W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain
      (ENNReal.natCast_lt_top _) hΩ hb (Wkp.firstOrder j u)
    exact ⟨f, hf, by rwa [Wkp.value_firstOrder] at huf⟩
  lift p to ℝ≥0 using hp
  -- Lower the order to `W^{1,k p}(Ω)` and use the first-order representative, `n < k p`.
  obtain ⟨hq₁, hq₂⟩ :=
    ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv (j := j) (p := p) (by exact_mod_cast hkp.le)
  have : Fact (1 ≤ ((((j + 1 : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞)) :=
    ⟨ENNReal.inv_le_one.1 (hq₂.trans (ENNReal.inv_le_one.2 Fact.out))⟩
  obtain ⟨T, hT⟩ :=
    Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) j ENNReal.coe_ne_top hq₁ hq₂ hΩ hb
  obtain ⟨f, hf, hTf⟩ :=
    W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomain (by exact_mod_cast hkp) hΩ hb (T u)
  exact ⟨f, hf, (hT u).symm.trans hTf⟩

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
  exact ⟨ū, hcont, huū, (W1p.mem_w1p0Submodule_iff_eqOn_frontier_of_isLipschitzDomain
    ENNReal.coe_ne_top hU hb hcont (by rw [Wkp.value_firstOrder]; exact huū)).1 hu0⟩

end TauCeti

end
