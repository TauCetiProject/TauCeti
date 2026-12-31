/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.One
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.AlmostDiagonal
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Decay
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.SingleBlock
import TauCeti.Analysis.Normed.Lp.Holder
import TauCeti.MeasureTheory.Function.Holder

/-!
# Bony's paraproduct estimates on Besov spaces

For a bump function `φ` and gap `N : ℕ` with `φ.rOut ≤ 2 ^ N * φ.rIn`, the Littlewood–Paley blocks
of the products `S_{j - N} u · Δⱼ v` and `Δⱼ u · S_{j - N} v` decay rapidly away from the index `j`
(`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le` and
`TauCeti.BesovSpace.exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le`).
Reconstructing Besov norms from almost diagonal series
(`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le`) yields
Bahouri–Chemin–Danchin, Theorem 2.82. The condition includes the customary choice `N = 1`,
`φ.rOut = 2 * φ.rIn`, for which the products `S_{j - 1} u · Δⱼ v` are not spectrally supported in
annuli.

* **Boundedness from `L^{p₁}`:** `TauCeti.BesovSpace.paraproductLpCLM : L^{p₁} × B^β_{p₂,q} →`
  `B^β_{r,q}` and `TauCeti.BesovSpace.paraproductRightLpCLM : B^α_{p₁,q} × L^{p₂} → B^α_{r,q}` for
  every `α, β ∈ ℝ` and `1/r = 1/p₁ + 1/p₂`, with operator norms independent of `p₁, p₂, r, q`.
* **Negative regularity:** `TauCeti.BesovSpace.paraproductNegCLM` (`α < 0`) and
  `TauCeti.BesovSpace.paraproductRightNegCLM` (`β < 0`) mapping
  `B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α + β}_{r,q}` (`1/r = 1/p₁ + 1/p₂`, `1/q = 1/q₁ + 1/q₂`),
  proved via `TauCeti.BesovSpace.exists_lp_lowPass_sub_le_of_neg` and `lp.mulL`.
* **Vanishing and constant-`1` identities:** `paraproductLpCLM_eq_zero`,
  `paraproductRightLpCLM_eq_zero`, `paraproductNegCLM_eq_zero`, `paraproductRightNegCLM_eq_zero`
  (with single-block corollaries) and `toDistr_paraproductLpCLM_one_left`,
  `toDistr_paraproductNegCLM_one_left`, `paraproductRightLpCLM_one_left`,
  `paraproductLpCLM_one_right`, `paraproductRightNegCLM_one_left`, `paraproductNegCLM_one_right`.

## References

* J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées
  partielles non linéaires*, Ann. Sci. École Norm. Sup. (4) 14 (1981), 209–246.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Theorem 2.82.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Topology Distribution FourierTransform TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

section Helpers

variable {φ : ContDiffBump (0 : E)} {N : ℕ}

/-- A series of `Lʳ` functions `gⱼ` with `‖Δₖ gⱼ‖ ≤ C 2^{-M |k - j|} cⱼ`, where `M = ⌊|s|⌋ + 1`,
converges in `B^s_{r,q}` as soon as `2^{js} cⱼ` is dominated by a sequence in `ℓ^q`. -/
private theorem exists_hasSum_of_norm_littlewoodPaleyBlock_le {r q : ℝ≥0∞} [Fact (1 ≤ r)]
    [Fact (1 ≤ q)] {C : ℝ} (hC : 0 ≤ C) (s : ℝ) (g : ℕ → Lp F r (volume : Measure E)) {c : ℕ → ℝ}
    (hg : ∀ k j : ℕ, ∃ x : Lp F r (volume : Measure E),
      littlewoodPaleyBlock F φ k (g j : 𝓢'(E, F)) = x ∧
        ‖x‖ ≤ C * 2 ^ (-((⌊|s|⌋₊ + 1 : ℕ) * |(k : ℝ) - j|)) * c j)
    (w : lp (fun _ : ℕ ↦ ℝ) q) (hw : ∀ j : ℕ, 2 ^ (s * j) * c j ≤ w j) :
    ∃ y : BesovSpace F φ s r q, HasSum (fun j ↦ (g j : 𝓢'(E, F))) y.toDistr ∧
      ‖y‖ ≤ C * (∑' d : ℤ, ((2 : ℝ) ^ (|s| - (⌊|s|⌋₊ + 1 : ℕ))) ^ d.natAbs) * ‖w‖ := by
  refine exists_hasSum_toDistr_and_norm_le_of_littlewoodPaleyBlock_le
    (by exact_mod_cast Nat.lt_floor_add_one |s|) hC _ w fun k j ↦ ?_
  obtain ⟨x, hx, hxn⟩ := hg k j
  refine ⟨x, hx, (mul_le_mul_of_nonneg_left hxn (by positivity)).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw j) (by positivity)

/-- The paraproduct series `∑ⱼ S_{j-N} u · Δⱼ v` converges in `B^s_{r,q}` as soon as
`2^{js} ‖S_j u‖ ‖Δⱼ v‖` is dominated by a sequence in `ℓ^q`. -/
private theorem exists_hasSum_lowPass_smul_block_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q₁)
      (v : BesovSpace F φ β p₂ q₂) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, 2 ^ (s * j) * (‖u.lowPass j‖ * ‖v.block j‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) :
          𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    exists_littlewoodPaleyBlock_lowPass_smul_block_eq_and_norm_le (F := F) hN (⌊|s|⌋₊ + 1)
  exact ⟨_, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), fun u v w hw ↦
    exists_hasSum_of_norm_littlewoodPaleyBlock_le hC s _ (hdecay u v) w hw⟩

/-- The paraproduct series `∑ⱼ Δⱼ u · S_{j-N} v` converges in `B^s_{r,q}` as soon as
`2^{js} ‖Δⱼ u‖ ‖S_j v‖` is dominated by a sequence in `ℓ^q`. -/
private theorem exists_hasSum_block_smul_lowPass_and_norm_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α β : ℝ} (u : BesovSpace ℂ φ α p₁ q₁)
      (v : BesovSpace F φ β p₂ q₂) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, 2 ^ (s * j) * (‖u.block j‖ * ‖v.lowPass j‖) ≤ w j) →
      ∃ y : BesovSpace F φ s r q,
        HasSum (fun j ↦ ((u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) :
          𝓢'(E, F))) y.toDistr ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨C, hC, hdecay⟩ :=
    exists_littlewoodPaleyBlock_block_smul_lowPass_eq_and_norm_le (F := F) hN (⌊|s|⌋₊ + 1)
  exact ⟨_, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), fun u v w hw ↦
    exists_hasSum_of_norm_littlewoodPaleyBlock_le hC s _ (hdecay u v) w hw⟩

end Helpers

section ParaproductLp

variable {φ : ContDiffBump (0 : E)} {N : ℕ} {α β : ℝ} {p₁ p₂ r q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r]

variable (φ) in
/-- **The paraproduct estimate for a bounded low-frequency factor** (Bahouri–Chemin–Danchin,
Theorem 2.82). Let `φ.rOut ≤ 2^N φ.rIn`. There is `C ≥ 0`, depending only on `φ`, `N` and `β`, with
the following property for all exponents `1 ≤ p₁, p₂, r, q ≤ ∞` with `1/r = 1/p₁ + 1/p₂`. If the
tempered distribution of `u` is an `L^{p₁}` function `f` and `v ∈ B^β_{p₂,q}`, then the paraproduct
`T_u v = ∑ⱼ S_{j-N} u · Δⱼ v` converges in the tempered distributions to an element of
`B^β_{r,q}` of norm at most `C ‖f‖_{p₁} ‖v‖`. -/
private theorem exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (β : ℝ) {N : ℕ}
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] {α : ℝ} {q₁ : ℝ≥0∞} (u : BesovSpace ℂ φ α p₁ q₁)
      {f : Lp ℂ p₁ (volume : Measure E)}, u.toDistr = f → ∀ v : BesovSpace F φ β p₂ q,
      ∃ w : BesovSpace F φ β r q,
        HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) :
          𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖f‖ * ‖v‖ := by
  obtain ⟨C, hC, hCw⟩ := exists_hasSum_lowPass_smul_block_and_norm_le (F := F) hN β
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q} _ _ _ _ _ {α q₁} u f hf v ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v ((A * ‖f‖) • v.weightedBlockNorms) fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, weightedBlockNorms_apply, mul_left_comm]
    gcongr
    exact norm_lowPass_le_of_toDistr_eq u hf _
  refine ⟨w, hw, hwn.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_weightedBlockNorms]
  ring

variable (φ) in
/-- **The paraproduct estimate for a bounded low-frequency factor**, for the paraproduct
`T_v u = ∑ⱼ Δⱼ u · S_{j-N} v` whose low-frequency factor is vector-valued
(Bahouri–Chemin–Danchin, Theorem 2.82). Let `φ.rOut ≤ 2^N φ.rIn`. There is `C ≥ 0`, depending only
on `φ`, `N` and `α`, with the following property for all exponents `1 ≤ p₁, p₂, r, q ≤ ∞` with
`1/r = 1/p₁ + 1/p₂`. If `u ∈ B^α_{p₁,q}` and the tempered distribution of `v` is an `L^{p₂}`
function `g`, then `T_v u` converges in the tempered distributions to an element of `B^α_{r,q}` of
norm at most `C ‖u‖ ‖g‖_{p₂}`. -/
private theorem exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (α : ℝ) {N : ℕ}
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r] (u : BesovSpace ℂ φ α p₁ q) {β : ℝ} {q₂ : ℝ≥0∞}
      (v : BesovSpace F φ β p₂ q₂) {g : Lp F p₂ (volume : Measure E)}, v.toDistr = g →
      ∃ w : BesovSpace F φ α r q,
        HasSum (fun j ↦ ((u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) :
          𝓢'(E, F))) w.toDistr ∧ ‖w‖ ≤ C * ‖u‖ * ‖g‖ := by
  obtain ⟨C, hC, hCw⟩ := exists_hasSum_block_smul_lowPass_and_norm_le (F := F) hN α
  set A := ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖
  refine ⟨C * A, by positivity, fun {p₁ p₂ r q} _ _ _ _ _ u {β q₂} v g hg ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := hCw (r := r) u v ((A * ‖g‖) • u.weightedBlockNorms) fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, weightedBlockNorms_apply, ← mul_assoc,
      mul_comm (A * ‖g‖)]
    gcongr
    exact norm_lowPass_le_of_toDistr_eq v hg _
  refine ⟨w, hw, hwn.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_weightedBlockNorms]
  ring

private def paraproductNegTerm {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] (N j : ℕ) :
    BesovSpace ℂ φ α p₁ q₁ →ₗ[ℂ] BesovSpace F φ β p₂ q₂ →ₗ[ℂ] Lp F r (volume : Measure E) :=
  ((Lp.lpSMulₗ ℂ).comp (lowPassₗ ℂ φ α p₁ q₁ (j - N))).compl₂ (blockₗ F φ β p₂ q₂ j)

private theorem paraproductNegTerm_apply {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] (N j : ℕ)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    paraproductNegTerm (φ := φ) (F := F) (α := α) (β := β)
      (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (r := r) N j u v =
      u.lowPass (j - N) • v.block j := by
  simp only [paraproductNegTerm, LinearMap.compl₂_apply, LinearMap.comp_apply,
    Lp.lpSMulₗ_apply_apply, lowPassₗ_apply, blockₗ_apply]

private def paraproductRightNegTerm {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] (N j : ℕ) :
    BesovSpace ℂ φ α p₁ q₁ →ₗ[ℂ] BesovSpace F φ β p₂ q₂ →ₗ[ℂ] Lp F r (volume : Measure E) :=
  ((Lp.lpSMulₗ ℂ).comp (blockₗ ℂ φ α p₁ q₁ j)).compl₂ (lowPassₗ F φ β p₂ q₂ (j - N))

private theorem paraproductRightNegTerm_apply {α β : ℝ} {p₁ p₂ r q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r] (N j : ℕ)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    paraproductRightNegTerm (φ := φ) (F := F) (α := α) (β := β)
      (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (r := r) N j u v =
      u.block j • v.lowPass (j - N) := by
  simp only [paraproductRightNegTerm, LinearMap.compl₂_apply, LinearMap.comp_apply,
    Lp.lpSMulₗ_apply_apply, blockₗ_apply, lowPassₗ_apply]

private theorem paraproductLp_hasSum (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (f : Lp ℂ p₁ (volume : Measure E)) (v : BesovSpace F φ β p₂ q) :
    ∃ w : BesovSpace F φ β r q,
      HasSum (fun j ↦ ((((paraproductNegTerm (φ := φ) (F := F) (α := 0) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := q) (r := r) N j).comp
        (ofLpCLM ℂ φ p₁).toLinearMap f v : Lp F r (volume : Measure E)) : 𝓢'(E, F))))
        w.toDistr ∧
      ‖w‖ ≤ (exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (F := F) φ β hN).choose *
        ‖f‖ * ‖v‖ := by
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, paraproductNegTerm_apply] using
    (exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (F := F) φ β hN).choose_spec.2
      (ofLpCLM ℂ φ p₁ f) (toDistr_ofLpCLM f) v

variable (r) in
/-- **Bony's paraproduct with an `L^{p₁}` low-frequency factor** (Bahouri–Chemin–Danchin,
Theorem 2.82). For `φ.rOut ≤ 2 ^ N * φ.rIn` and any real smoothness `β`, the series
`T_f v = ∑ⱼ S_{j - N} f · Δⱼ v` defines a continuous bilinear map
`L^{p₁} × B^β_{p₂,q} → B^β_{r,q}` whenever `1/r = 1/p₁ + 1/p₂`, with operator norm bounded
independently of `p₁, p₂, r, q`. -/
def paraproductLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) :
    Lp ℂ p₁ (volume : Measure E) →L[ℂ] BesovSpace F φ β p₂ q →L[ℂ] BesovSpace F φ β r q :=
  mkContinuousOfHasSum₂
    (fun j ↦ (paraproductNegTerm (φ := φ) (F := F) (α := 0) (β := β)
      (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := q) (r := r) N j).comp
      (ofLpCLM ℂ φ p₁).toLinearMap)
    (paraproductLp_hasSum hN)

/-- The tempered distribution of `paraproductLpCLM r hN f v` is the sum of the series
`∑ⱼ S_{j - N} f · Δⱼ v`. -/
theorem hasSum_paraproductLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (f : Lp ℂ p₁ (volume : Measure E)) (v : BesovSpace F φ β p₂ q) :
    HasSum (fun j ↦ (((ofLpCLM ℂ φ p₁ f).lowPass (j - N) • v.block j :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) (paraproductLpCLM r hN f v).toDistr := by
  rw [paraproductLpCLM]
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, paraproductNegTerm_apply] using
    hasSum_mkContinuousOfHasSum₂ (X := Lp ℂ p₁ (volume : Measure E))
      (Y := BesovSpace F φ β p₂ q) (r := r) (q := q) (γ := β)
      (fun j ↦ (paraproductNegTerm (φ := φ) (F := F) (α := 0) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := ∞) (q₂ := q) (r := r) N j).comp
        (ofLpCLM ℂ φ p₁).toLinearMap)
      (paraproductLp_hasSum hN) f v

/-- When `f ∈ L^{p₁}` represents `u ∈ B^α_{p₁,q₁}`, `paraproductLpCLM r hN f v` sums
`S_{j - N} u · Δⱼ v`. -/
theorem hasSum_paraproductLpCLM_of_toDistr_eq {q₁ : ℝ≥0∞} (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    {u : BesovSpace ℂ φ α p₁ q₁} {f : Lp ℂ p₁ (volume : Measure E)} (huf : u.toDistr = f)
    (v : BesovSpace F φ β p₂ q) :
    HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) (paraproductLpCLM r hN f v).toDistr := by
  simpa only [lowPass_eq_of_toDistr_eq (huf.trans (toDistr_ofLpCLM f).symm)] using
    hasSum_paraproductLpCLM (r := r) hN f v

/-- **Uniform operator norm bound for `paraproductLpCLM`.** The operator norm of
`paraproductLpCLM` is bounded by a constant depending only on `E`, `F`, `φ`, `N` and `β`,
independently of `p₁, p₂, r, q`. -/
theorem exists_norm_paraproductLpCLM_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r],
      ‖paraproductLpCLM (F := F) (β := β) (p₁ := p₁) (p₂ := p₂) (q := q) r hN‖ ≤ C :=
  ⟨_, (exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (F := F) φ β hN).choose_spec.1,
    fun {_ _ _ _} _ _ _ _ _ ↦ by
      rw [paraproductLpCLM]
      exact norm_mkContinuousOfHasSum₂_le _ _
        (exists_hasSum_lowPass_smul_block_and_norm_le_of_toDistr_eq (F := F) φ β hN).choose_spec.1⟩

private theorem paraproductRightLp_hasSum (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (u : BesovSpace ℂ φ α p₁ q) (g : Lp F p₂ (volume : Measure E)) :
    ∃ w : BesovSpace F φ α r q,
      HasSum (fun j ↦ ((((paraproductRightNegTerm (φ := φ) (F := F) (α := α) (β := 0)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q) (q₂ := ∞) (r := r) N j).compl₂
        (ofLpCLM F φ p₂).toLinearMap u g : Lp F r (volume : Measure E)) : 𝓢'(E, F))))
        w.toDistr ∧
      ‖w‖ ≤ (exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (F := F) φ α hN).choose *
        ‖u‖ * ‖g‖ := by
  simpa only [LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe,
    paraproductRightNegTerm_apply] using
    (exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (F := F) φ α hN).choose_spec.2
      u (ofLpCLM F φ p₂ g) (toDistr_ofLpCLM g)

variable (r) in
/-- **Bony's right paraproduct with an `L^{p₂}` low-frequency factor** (Bahouri–Chemin–Danchin,
Theorem 2.82). For `φ.rOut ≤ 2 ^ N * φ.rIn` and any real smoothness `α`, the series
`T_g u = ∑ⱼ Δⱼ u · S_{j - N} g` defines a continuous bilinear map
`B^α_{p₁,q} × L^{p₂} → B^α_{r,q}` whenever `1/r = 1/p₁ + 1/p₂`, with operator norm bounded
independently of `p₁, p₂, r, q`. -/
def paraproductRightLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) :
    BesovSpace ℂ φ α p₁ q →L[ℂ] Lp F p₂ (volume : Measure E) →L[ℂ] BesovSpace F φ α r q :=
  mkContinuousOfHasSum₂
    (fun j ↦ (paraproductRightNegTerm (φ := φ) (F := F) (α := α) (β := 0)
      (p₁ := p₁) (p₂ := p₂) (q₁ := q) (q₂ := ∞) (r := r) N j).compl₂
      (ofLpCLM F φ p₂).toLinearMap)
    (paraproductRightLp_hasSum hN)

/-- The tempered distribution of `paraproductRightLpCLM r hN u g` is the sum of the series
`∑ⱼ Δⱼ u · S_{j - N} g`. -/
theorem hasSum_paraproductRightLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (u : BesovSpace ℂ φ α p₁ q) (g : Lp F p₂ (volume : Measure E)) :
    HasSum (fun j ↦ ((u.block j • (ofLpCLM F φ p₂ g).lowPass (j - N) :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) (paraproductRightLpCLM r hN u g).toDistr := by
  rw [paraproductRightLpCLM]
  simpa only [LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe,
    paraproductRightNegTerm_apply] using
    hasSum_mkContinuousOfHasSum₂ (X := BesovSpace ℂ φ α p₁ q)
      (Y := Lp F p₂ (volume : Measure E)) (r := r) (q := q) (γ := α)
      (fun j ↦ (paraproductRightNegTerm (φ := φ) (F := F) (α := α) (β := 0)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q) (q₂ := ∞) (r := r) N j).compl₂
        (ofLpCLM F φ p₂).toLinearMap)
      (paraproductRightLp_hasSum hN) u g

/-- When `g ∈ L^{p₂}` represents `v ∈ B^β_{p₂,q₂}`, `paraproductRightLpCLM r hN u g` sums
`Δⱼ u · S_{j - N} v`. -/
theorem hasSum_paraproductRightLpCLM_of_toDistr_eq {q₂ : ℝ≥0∞} (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (u : BesovSpace ℂ φ α p₁ q) {v : BesovSpace F φ β p₂ q₂} {g : Lp F p₂ (volume : Measure E)}
    (hvg : v.toDistr = g) :
    HasSum (fun j ↦ ((u.block j • v.lowPass (j - N) :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) (paraproductRightLpCLM r hN u g).toDistr := by
  simpa only [lowPass_eq_of_toDistr_eq (hvg.trans (toDistr_ofLpCLM g).symm)] using
    hasSum_paraproductRightLpCLM (r := r) hN u g

/-- **Uniform operator norm bound for `paraproductRightLpCLM`.** -/
theorem exists_norm_paraproductRightLpCLM_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
      [Fact (1 ≤ q)] [p₁.HolderTriple p₂ r],
      ‖paraproductRightLpCLM (F := F) (α := α) (p₁ := p₁) (p₂ := p₂) (q := q) r hN‖ ≤ C :=
  ⟨_, (exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (F := F) φ α hN).choose_spec.1,
    fun {_ _ _ _} _ _ _ _ _ ↦ by
      rw [paraproductRightLpCLM]
      exact norm_mkContinuousOfHasSum₂_le _ _
        (exists_hasSum_block_smul_lowPass_and_norm_le_of_toDistr_eq (F := F) φ α hN).choose_spec.1⟩

/-- For scalar-valued factors (`F = ℂ`), the right paraproduct `T_g u` coincides with the left
paraproduct `T_g u` defined by `paraproductLpCLM`. -/
theorem paraproductRightLpCLM_eq_paraproductLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (u : BesovSpace ℂ φ α p₁ q) (g : Lp ℂ p₂ (volume : Measure E)) :
    paraproductRightLpCLM r hN u g = paraproductLpCLM r hN g u :=
  ext <| (hasSum_paraproductRightLpCLM (r := r) hN u g).unique <|
    (hasSum_paraproductLpCLM (r := r) hN g u).congr_fun fun _ ↦
      congrArg _ (Lp.lpSMul_comm _ _)

end ParaproductLp

section ParaproductNeg

variable {φ : ContDiffBump (0 : E)} {N : ℕ} {α β : ℝ} {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]

/-- For `u ∈ B^α_{p₁,q₁}` with `α < 0` and `v ∈ B^β_{p₂,q₂}`, the sequence
`2^{(α+β)j} ‖S_j u‖ ‖Δⱼ v‖` is dominated by a sequence in `ℓ^q` of norm at most
`(2^{-α} - 1)⁻¹ ‖u‖ ‖v‖`, for `1/q = 1/q₁ + 1/q₂`. -/
private theorem exists_lp_lowPass_mul_block_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (hα : α < 0) (u : BesovSpace G φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    ∃ w : lp (fun _ : ℕ ↦ ℝ) q,
      (∀ j : ℕ, 2 ^ ((α + β) * j) * (‖u.lowPass j‖ * ‖v.block j‖) ≤ w j) ∧
        ‖w‖ ≤ (2 ^ (-α) - 1)⁻¹ * ‖u‖ * ‖v‖ := by
  obtain ⟨a, ha, han⟩ := exists_lp_lowPass_sub_le_of_neg hα 0 u
  refine ⟨lp.mulL ℝ ℝ q a v.weightedBlockNorms, fun j ↦ ?_, ?_⟩
  · rw [lp.mulL_apply_apply, add_mul, Real.rpow_add two_pos, mul_mul_mul_comm,
      weightedBlockNorms_apply]
    gcongr
    exact ha j
  · refine (lp.norm_mulL_apply_apply_le ℝ ℝ q a _).trans ?_
    rw [norm_weightedBlockNorms]
    gcongr

/-- Uniform existence and Besov bound for `T_u v = ∑ⱼ S_{j - N} u · Δⱼ v` when `α < 0`. -/
private theorem exists_paraproductNeg (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j :
          Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧
        ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_hasSum_lowPass_smul_block_and_norm_le (F := F) hN (α + β)
  have hden : 0 ≤ ((2 : ℝ) ^ (-α) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hα)).le)
  refine ⟨C₀ * (2 ^ (-α) - 1)⁻¹, by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := exists_lp_lowPass_mul_block_le (q := q) hα u v
  obtain ⟨y, hy, hyn⟩ := hsum (r := r) u v w hw
  exact ⟨y, hy, (hyn.trans (mul_le_mul_of_nonneg_left hwn hC₀)).trans_eq (by ring)⟩

private theorem paraproductNegTerm_hasSum (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    ∃ w : BesovSpace F φ (α + β) r q,
      HasSum (fun j ↦ ((paraproductNegTerm (φ := φ) (F := F) (α := α) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (r := r) N j u v :
        Lp F r (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧
      ‖w‖ ≤ (exists_paraproductNeg (F := F) hN hα β).choose * ‖u‖ * ‖v‖ := by
  simpa only [paraproductNegTerm_apply] using
    (exists_paraproductNeg (F := F) hN hα β).choose_spec.2 u v

variable (r q) in
/-- **Bony's paraproduct at negative regularity** (Bahouri–Chemin–Danchin, Theorem 2.82). For
`φ.rOut ≤ 2 ^ N * φ.rIn`, `α < 0`, any `β ∈ ℝ`, `1/r = 1/p₁ + 1/p₂`, and `1/q = 1/q₁ + 1/q₂`,
the series `T_u v = ∑ⱼ S_{j - N} u · Δⱼ v` defines a continuous bilinear map
`B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α + β}_{r,q}`, with operator norm bounded independently of
`p₁, p₂, r, q₁, q₂, q`. -/
def paraproductNegCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0) :
    BesovSpace ℂ φ α p₁ q₁ →L[ℂ] BesovSpace F φ β p₂ q₂ →L[ℂ] BesovSpace F φ (α + β) r q :=
  mkContinuousOfHasSum₂ (paraproductNegTerm N) (paraproductNegTerm_hasSum hN hα)

/-- The tempered distribution of `paraproductNegCLM r q hN hα u v` is the sum of the series
`∑ⱼ S_{j - N} u · Δⱼ v`. -/
theorem hasSum_paraproductNegCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j :
      Lp F r (volume : Measure E)) : 𝓢'(E, F))) (paraproductNegCLM r q hN hα u v).toDistr := by
  rw [paraproductNegCLM]
  simpa only [paraproductNegTerm_apply] using
    hasSum_mkContinuousOfHasSum₂ (X := BesovSpace ℂ φ α p₁ q₁)
      (Y := BesovSpace F φ β p₂ q₂) (r := r) (q := q) (γ := α + β)
      (paraproductNegTerm N) (paraproductNegTerm_hasSum hN hα) u v

/-- **Uniform operator norm bound for `paraproductNegCLM`.** The operator norm is bounded by a
constant depending only on `E`, `F`, `φ`, `N`, `α` and `β`, independently of
`p₁, p₂, r, q₁, q₂, q`. -/
theorem exists_norm_paraproductNegCLM_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖paraproductNegCLM (F := F) (α := α) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q hN hα‖ ≤ C :=
  ⟨_, (exists_paraproductNeg (F := F) hN hα β).choose_spec.1,
    fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
      rw [paraproductNegCLM]
      exact norm_mkContinuousOfHasSum₂_le _ _
        (exists_paraproductNeg (F := F) hN hα β).choose_spec.1⟩

/-- When `u ∈ B^α_{p₁,q₁}` (`α < 0`) also lies in `L^{p₁}` as `f`, `paraproductNegCLM` and
`paraproductLpCLM` define the same tempered distribution. -/
theorem toDistr_paraproductNegCLM_eq_paraproductLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0)
    {u : BesovSpace ℂ φ α p₁ q₁} {f : Lp ℂ p₁ (volume : Measure E)} (huf : u.toDistr = f)
    (v : BesovSpace F φ β p₂ q₂) :
    (paraproductNegCLM r q hN hα u v).toDistr = (paraproductLpCLM r hN f v).toDistr :=
  (hasSum_paraproductNegCLM (r := r) (q := q) hN hα u v).unique
    (hasSum_paraproductLpCLM_of_toDistr_eq (r := r) hN huf v)

/-- Uniform existence and Besov bound for `T_v u = ∑ⱼ Δⱼ u · S_{j - N} v` when `β < 0`. -/
private theorem exists_paraproductRightNeg (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (α : ℝ) (hβ : β < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q]
      (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂),
      ∃ y : BesovSpace F φ (α + β) r q,
        HasSum (fun j ↦ ((u.block j • v.lowPass (j - N) :
          Lp F r (volume : Measure E)) : 𝓢'(E, F))) y.toDistr ∧
        ‖y‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C₀, hC₀, hsum⟩ := exists_hasSum_block_smul_lowPass_and_norm_le (F := F) hN (α + β)
  have hden : 0 ≤ ((2 : ℝ) ^ (-β) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two (neg_pos.2 hβ)).le)
  refine ⟨C₀ * (2 ^ (-β) - 1)⁻¹, by positivity,
    fun {p₁ p₂ r q₁ q₂ q} _ _ _ _ _ _ _ _ u v ↦ ?_⟩
  have : q₂.HolderTriple q₁ q := .symm
  obtain ⟨w, hw, hwn⟩ := exists_lp_lowPass_mul_block_le (q := q) hβ v u
  obtain ⟨y, hy, hyn⟩ := hsum (r := r) u v w fun j ↦ by
    rw [add_comm α β, mul_comm ‖u.block j‖]
    exact hw j
  exact ⟨y, hy, (hyn.trans (mul_le_mul_of_nonneg_left hwn hC₀)).trans_eq (by ring)⟩

private theorem paraproductRightNegTerm_hasSum (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hβ : β < 0)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    ∃ w : BesovSpace F φ (α + β) r q,
      HasSum (fun j ↦ ((paraproductRightNegTerm (φ := φ) (F := F) (α := α) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (r := r) N j u v :
        Lp F r (volume : Measure E)) : 𝓢'(E, F))) w.toDistr ∧
      ‖w‖ ≤ (exists_paraproductRightNeg (F := F) hN α hβ).choose * ‖u‖ * ‖v‖ := by
  simpa only [paraproductRightNegTerm_apply] using
    (exists_paraproductRightNeg (F := F) hN α hβ).choose_spec.2 u v

variable (r q) in
/-- **Bony's right paraproduct at negative regularity** (Bahouri–Chemin–Danchin, Theorem 2.82). For
`φ.rOut ≤ 2 ^ N * φ.rIn`, any `α ∈ ℝ`, `β < 0`, `1/r = 1/p₁ + 1/p₂`, and `1/q = 1/q₁ + 1/q₂`,
the series `T_v u = ∑ⱼ Δⱼ u · S_{j - N} v` defines a continuous bilinear map
`B^α_{p₁,q₁} × B^β_{p₂,q₂} → B^{α + β}_{r,q}`, with operator norm bounded independently of
`p₁, p₂, r, q₁, q₂, q`. -/
def paraproductRightNegCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hβ : β < 0) :
    BesovSpace ℂ φ α p₁ q₁ →L[ℂ] BesovSpace F φ β p₂ q₂ →L[ℂ] BesovSpace F φ (α + β) r q :=
  mkContinuousOfHasSum₂ (paraproductRightNegTerm N) (paraproductRightNegTerm_hasSum hN hβ)

/-- The tempered distribution of `paraproductRightNegCLM r q hN hβ u v` is the sum of the series
`∑ⱼ Δⱼ u · S_{j - N} v`. -/
theorem hasSum_paraproductRightNegCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hβ : β < 0)
    (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace F φ β p₂ q₂) :
    HasSum (fun j ↦ ((u.block j • v.lowPass (j - N) :
      Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      (paraproductRightNegCLM r q hN hβ u v).toDistr := by
  rw [paraproductRightNegCLM]
  simpa only [paraproductRightNegTerm_apply] using
    hasSum_mkContinuousOfHasSum₂ (X := BesovSpace ℂ φ α p₁ q₁)
      (Y := BesovSpace F φ β p₂ q₂) (r := r) (q := q) (γ := α + β)
      (paraproductRightNegTerm N) (paraproductRightNegTerm_hasSum hN hβ) u v

/-- **Uniform operator norm bound for `paraproductRightNegCLM`.** -/
theorem exists_norm_paraproductRightNegCLM_le (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (α : ℝ) (hβ : β < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)] [q₁.HolderTriple q₂ q],
      ‖paraproductRightNegCLM (F := F) (α := α) (β := β)
        (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) r q hN hβ‖ ≤ C :=
  ⟨_, (exists_paraproductRightNeg (F := F) hN α hβ).choose_spec.1,
    fun {_ _ _ _ _ _} _ _ _ _ _ _ _ _ ↦ by
      rw [paraproductRightNegCLM]
      exact norm_mkContinuousOfHasSum₂_le _ _
        (exists_paraproductRightNeg (F := F) hN α hβ).choose_spec.1⟩

/-- When `v ∈ B^β_{p₂,q₂}` (`β < 0`) also lies in `L^{p₂}` as `g`, `paraproductRightNegCLM` and
`paraproductRightLpCLM` define the same tempered distribution. -/
theorem toDistr_paraproductRightNegCLM_eq_paraproductRightLpCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hβ : β < 0) (u : BesovSpace ℂ φ α p₁ q₁) {v : BesovSpace F φ β p₂ q₂}
    {g : Lp F p₂ (volume : Measure E)} (hvg : v.toDistr = g) :
    (paraproductRightNegCLM r q hN hβ u v).toDistr =
      (paraproductRightLpCLM r hN u g).toDistr :=
  (hasSum_paraproductRightNegCLM (r := r) (q := q) hN hβ u v).unique
    (hasSum_paraproductRightLpCLM_of_toDistr_eq (r := r) hN u hvg)

/-- For scalar-valued factors (`F = ℂ`), `paraproductRightNegCLM r q hN hβ u v` and
`paraproductNegCLM r q hN hβ v u` define the same tempered distribution. -/
theorem toDistr_paraproductRightNegCLM_eq_paraproductNegCLM (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hβ : β < 0) (u : BesovSpace ℂ φ α p₁ q₁) (v : BesovSpace ℂ φ β p₂ q₂) :
    (paraproductRightNegCLM r q hN hβ u v).toDistr =
      (paraproductNegCLM r q hN hβ v u).toDistr :=
  (hasSum_paraproductRightNegCLM (r := r) (q := q) hN hβ u v).unique <|
    (hasSum_paraproductNegCLM (r := r) (q := q) hN hβ v u).congr_fun fun _ ↦
      congrArg _ (Lp.lpSMul_comm _ _)

end ParaproductNeg

section Vanishing

variable {φ : ContDiffBump (0 : E)} {N : ℕ} {α β : ℝ} {p₁ p₂ r q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)] [p₁.HolderTriple p₂ r]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

/-- **Paraproduct vanishing under separated frequency support (`L^{p₁}` form).** If every pair
`(k, j)` with `k + N < j` has either `Δₖ f = 0` or `Δⱼ v = 0`, then
`paraproductLpCLM r hN f v = 0`. -/
theorem paraproductLpCLM_eq_zero (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    {f : Lp ℂ p₁ (volume : Measure E)} {v : BesovSpace F φ β p₂ q}
    (h : ∀ k j, k + N < j → littlewoodPaleyBlock ℂ φ k (f : 𝓢'(E, ℂ)) = 0 ∨ v.block j = 0) :
    paraproductLpCLM r hN f v = 0 := by
  refine ext <| ((hasSum_paraproductLpCLM (r := r) hN f v).congr_fun fun j ↦ ?_).unique hasSum_zero
  have h' : ∀ k, k + N < j → (ofLpCLM ℂ φ p₁ f).block k = 0 ∨ v.block j = 0 := fun k hkj ↦
    (h k j hkj).imp (fun hf ↦ Lp.toTemperedDistribution_injective (by simp [coe_block, hf])) id
  simp [lowPass_smul_block_eq_zero N j h']

/-- **Right-paraproduct vanishing under separated frequency support (`L^{p₂}` form).** -/
theorem paraproductRightLpCLM_eq_zero (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    {u : BesovSpace ℂ φ α p₁ q} {g : Lp F p₂ (volume : Measure E)}
    (h : ∀ j k, k + N < j → u.block j = 0 ∨ littlewoodPaleyBlock F φ k (g : 𝓢'(E, F)) = 0) :
    paraproductRightLpCLM r hN u g = 0 := by
  refine ext <| ((hasSum_paraproductRightLpCLM (r := r) hN u g).congr_fun fun j ↦ ?_).unique
    hasSum_zero
  have h' : ∀ k, k + N < j → u.block j = 0 ∨ (ofLpCLM F φ p₂ g).block k = 0 := fun k hkj ↦
    (h j k hkj).imp id fun hg ↦ Lp.toTemperedDistribution_injective (by simp [coe_block, hg])
  simp [block_smul_lowPass_eq_zero N j h']

/-- **Paraproduct vanishing under separated frequency support (`α < 0` form).** -/
theorem paraproductNegCLM_eq_zero [q₁.HolderTriple q₂ q] (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hα : α < 0) {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂}
    (h : ∀ k j, k + N < j → u.block k = 0 ∨ v.block j = 0) :
    paraproductNegCLM r q hN hα u v = 0 :=
  ext <| ((hasSum_paraproductNegCLM (r := r) (q := q) hN hα u v).congr_fun fun j ↦ by
    simp [lowPass_smul_block_eq_zero N j (h · j)]).unique hasSum_zero

/-- **Right-paraproduct vanishing under separated frequency support (`β < 0` form).** -/
theorem paraproductRightNegCLM_eq_zero [q₁.HolderTriple q₂ q] (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hβ : β < 0) {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂}
    (h : ∀ j k, k + N < j → u.block j = 0 ∨ v.block k = 0) :
    paraproductRightNegCLM r q hN hβ u v = 0 :=
  ext <| ((hasSum_paraproductRightNegCLM (r := r) (q := q) hN hβ u v).congr_fun fun j ↦ by
    simp [block_smul_lowPass_eq_zero N j (h j)]).unique hasSum_zero

/-- **Same-frequency paraproduct vanishing (`L^{p₁}` form).** When `f` and `v` are both carried by
the single dyadic block `j₀`, `paraproductLpCLM r hN f v = 0`. -/
theorem paraproductLpCLM_eq_zero_of_block_eq_zero (hN : φ.rOut ≤ 2 ^ N * φ.rIn) {j₀ : ℕ}
    {f : Lp ℂ p₁ (volume : Measure E)} {v : BesovSpace F φ β p₂ q}
    (hf : ∀ k ≠ j₀, littlewoodPaleyBlock ℂ φ k (f : 𝓢'(E, ℂ)) = 0)
    (hv : ∀ k ≠ j₀, v.block k = 0) :
    paraproductLpCLM r hN f v = 0 :=
  paraproductLpCLM_eq_zero hN fun k j hkj ↦ (eq_or_ne j j₀).imp (fun hj ↦ hf k (by omega)) (hv j)

/-- **Same-frequency right-paraproduct vanishing (`L^{p₂}` form).** -/
theorem paraproductRightLpCLM_eq_zero_of_block_eq_zero (hN : φ.rOut ≤ 2 ^ N * φ.rIn) {j₀ : ℕ}
    {u : BesovSpace ℂ φ α p₁ q} {g : Lp F p₂ (volume : Measure E)}
    (hu : ∀ k ≠ j₀, u.block k = 0)
    (hg : ∀ k ≠ j₀, littlewoodPaleyBlock F φ k (g : 𝓢'(E, F)) = 0) :
    paraproductRightLpCLM r hN u g = 0 :=
  paraproductRightLpCLM_eq_zero hN fun j k hkj ↦
    (eq_or_ne j j₀).symm.imp (hu j) fun hj ↦ hg k (by omega)

/-- **Same-frequency paraproduct vanishing (`α < 0` form).** -/
theorem paraproductNegCLM_eq_zero_of_block_eq_zero [q₁.HolderTriple q₂ q]
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hα : α < 0) {j₀ : ℕ}
    {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂}
    (hu : ∀ k ≠ j₀, u.block k = 0) (hv : ∀ k ≠ j₀, v.block k = 0) :
    paraproductNegCLM r q hN hα u v = 0 :=
  paraproductNegCLM_eq_zero hN hα fun k j hkj ↦
    (eq_or_ne j j₀).imp (fun hj ↦ hu k (by omega)) (hv j)

/-- **Same-frequency right-paraproduct vanishing (`β < 0` form).** -/
theorem paraproductRightNegCLM_eq_zero_of_block_eq_zero [q₁.HolderTriple q₂ q]
    (hN : φ.rOut ≤ 2 ^ N * φ.rIn) (hβ : β < 0) {j₀ : ℕ}
    {u : BesovSpace ℂ φ α p₁ q₁} {v : BesovSpace F φ β p₂ q₂}
    (hu : ∀ k ≠ j₀, u.block k = 0) (hv : ∀ k ≠ j₀, v.block k = 0) :
    paraproductRightNegCLM r q hN hβ u v = 0 :=
  paraproductRightNegCLM_eq_zero hN hβ fun j k hkj ↦
    (eq_or_ne j j₀).symm.imp (hu j) fun hj ↦ hv k (by omega)

end Vanishing

section One

variable {φ : ContDiffBump (0 : E)} {N : ℕ} {α β : ℝ} {p₁ p₂ q₁ q₂ q : ℝ≥0∞}
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]

/-- **Left paraproduct with the constant `1` (`L^∞` form).** Because `Δ₀ 1 = 1` and `Δₖ 1 = 0` for
`k ≥ 1`, `S_{j - N} 1` vanishes for `j ≤ N` and equals `1` for `j ≥ N + 1`, so `T_1^N v` sums the
blocks `j ≥ N + 1` and equals `v - S_{N + 1} v`. -/
theorem toDistr_paraproductLpCLM_one_left (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (v : BesovSpace F φ β p₂ q) :
    (paraproductLpCLM p₂ hN (1 : Lp ℂ ∞ (volume : Measure E)) v).toDistr =
      v.toDistr - (v.lowPass (N + 1) : 𝓢'(E, F)) :=
  (hasSum_paraproductLpCLM_of_toDistr_eq hN
    (u := (1 : BesovSpace ℂ φ 0 ∞ ∞)) (by simp) v).unique
    (by simpa [coe_lowPass, littlewoodPaleyLowPass_apply] using
      hasSum_lowPass_smul_block_of_toDistr_eq_volume toDistr_one N v)

/-- **Left paraproduct with `1` at negative regularity.** -/
theorem toDistr_paraproductNegCLM_one_left [q₁.HolderTriple q₂ q] (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hα : α < 0) (v : BesovSpace F φ β p₂ q₂) :
    (paraproductNegCLM p₂ q hN hα (1 : BesovSpace ℂ φ α ∞ q₁) v).toDistr =
      v.toDistr - (v.lowPass (N + 1) : 𝓢'(E, F)) := by
  rw [toDistr_paraproductNegCLM_eq_paraproductLpCLM hN hα
    (f := (1 : Lp ℂ ∞ (volume : Measure E))) (by simp) v, toDistr_paraproductLpCLM_one_left hN v]

/-- **Right paraproduct of `1` vanishes (`L^{p₂}` form).** Since `Δ₀ 1` meets `S_{0 - N} g = 0` and
`Δⱼ 1 = 0` for `j ≥ 1`, every term of `T_g^N 1` is zero. -/
@[simp] theorem paraproductRightLpCLM_one_left (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (g : Lp F p₂ (volume : Measure E)) :
    paraproductRightLpCLM p₂ hN (1 : BesovSpace ℂ φ α ∞ q) g = 0 :=
  paraproductRightLpCLM_eq_zero hN fun j k hkj ↦
    Or.inl (by cases j with | zero => omega | succ => simp)

/-- **Paraproduct onto `1` vanishes (`L^{p₁}` form).** -/
@[simp] theorem paraproductLpCLM_one_right (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (f : Lp ℂ p₁ (volume : Measure E)) :
    paraproductLpCLM p₁ hN f (1 : BesovSpace ℂ φ β ∞ q) = 0 :=
  paraproductLpCLM_eq_zero hN fun k j hkj ↦ Or.inr (by cases j with | zero => omega | succ => simp)

/-- **Right paraproduct of `1` vanishes (`β < 0` form).** -/
@[simp] theorem paraproductRightNegCLM_one_left [q₁.HolderTriple q₂ q] (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hβ : β < 0) (v : BesovSpace F φ β p₂ q₂) :
    paraproductRightNegCLM p₂ q hN hβ (1 : BesovSpace ℂ φ α ∞ q₁) v = 0 :=
  paraproductRightNegCLM_eq_zero hN hβ fun j k hkj ↦
    Or.inl (by cases j with | zero => omega | succ => simp)

/-- **Paraproduct onto `1` vanishes (`α < 0` form).** -/
@[simp] theorem paraproductNegCLM_one_right [q₁.HolderTriple q₂ q] (hN : φ.rOut ≤ 2 ^ N * φ.rIn)
    (hα : α < 0) (u : BesovSpace ℂ φ α p₁ q₁) :
    paraproductNegCLM p₁ q hN hα u (1 : BesovSpace ℂ φ β ∞ q₂) = 0 :=
  paraproductNegCLM_eq_zero hN hα fun k j hkj ↦
    Or.inr (by cases j with | zero => omega | succ => simp)

end One

end TauCeti.BesovSpace
