/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Isomorphism
public import TauCeti.Analysis.Normed.Module.UMD.Duality
public import TauCeti.Analysis.Normed.Module.UMD.ScalarField
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Probability.Martingale.PaleyWalsh.SupNorm
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import Mathlib.Data.Nat.Log

/-!
# Supremum-norm blocks obstruct unconditional martingale differences

The optimal real-sign cube constant of a finite supremum-norm space with `N` coordinates
is at least `⌊log₂ N⌋ / 2`, at every nonzero exponent. Consequently a normed space containing
all finite real supremum-norm spaces with uniformly bounded distortion has infinite cube
constant. Completeness of the ambient space is unnecessary.

On an infinite discrete index, the spaces `c₀`, `ℓ∞` and `ℓ¹` over either ℝ or ℂ therefore
fail UMD. The first two contain the finite supremum-norm blocks isometrically; conjugate
exponent duality gives the last assertion. For `c₀` and `ℓ∞` the result holds at every
nonzero exponent, while the duality argument for `ℓ¹` includes every exponent from one
through infinity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.2.19, pp. 294–296.

The finite binary witnesses are those of `TauCeti.paleyWalshSupAmplitudes`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ZeroAtInfty

namespace TauCeti.UMD

/-- A real-sign cube bound on a finite supremum-norm space with at least `2 ^ n`
coordinates is at least `n / 2`, at every nonzero exponent. -/
theorem CubeBound.div_two_le_of_pow_le_card {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} {C : ℝ≥0} (h : CubeBound ℝ (ι → ℝ) p C) (hp : p ≠ 0)
    {n : ℕ} (hn : 2 ^ n ≤ Fintype.card ι) : (n : ℝ) / 2 ≤ C := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n → Bool) (β := ι) (by simpa using hn)
  let T : ((Fin n → Bool) → ℝ) →ₗᵢ[ℝ] (ι → ℝ) :=
    { Function.ExtendByZero.linearMap ℝ ℝ e with
      norm_map' x := (e.injective.factorsThrough x).norm_extend (by simp) }
  apply div_two_le_of_paleyWalsh_sup_bound n (uniformOn Set.univ) hp
  intro v c hc
  simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
    Function.comp_def, bitPrefix_finiteWordBits] using
    cubeBound_iff.mp (h.of_linearIsometry T) n v c hc

/-- The optimal cube constant of a finite real supremum-norm space grows at least
logarithmically with its number of coordinates. The empty index gives the lower bound zero. -/
theorem log_div_two_le_beta_pi {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (Nat.log 2 (Fintype.card ι) : ℝ≥0∞) / 2 ≤ beta ℝ (ι → ℝ) p := by
  by_cases hi : Fintype.card ι = 0
  · simp [hi]
  apply le_beta_iff.mpr
  intro C hC
  have h := hC.div_two_le_of_pow_le_card hp (Nat.pow_log_le_self 2 hi)
  have he := (ENNReal.ofReal_le_ofReal h)
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using he

/-- A normed real space containing every finite supremum-norm space with a uniformly
bounded distortion has no finite cube bound. The embeddings are normalized to be expansive;
`D` bounds their norms independently of the dimension. -/
theorem beta_eq_top_of_linfty_blocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : p ≠ 0) (D : ℝ≥0)
    (h : ∀ n : ℕ, ∃ T : (Fin n → ℝ) →ₗ[ℝ] E,
      ∀ x, ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * ‖x‖) : beta ℝ E p = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp hfin
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ((C : ℝ) * D))
  obtain ⟨T, hT⟩ := h (2 ^ n)
  have hb : CubeBound ℝ (Fin (2 ^ n) → ℝ) p (C * D) := by
    simpa using hC.of_norm_bounds (A := 1) (B := D) T
      (fun x ↦ by simpa using (hT x).1) (fun x ↦ (hT x).2)
  have hlow := hb.div_two_le_of_pow_le_card hp (n := n) (by simp)
  simp only [NNReal.coe_mul] at hlow
  linarith

/-- On any infinite discrete index, scalar `c₀` has infinite cube constant at every nonzero
exponent, over either real or complex scalars. -/
@[simp] theorem beta_zeroAtInfty_eq_top {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι]
    [DiscreteTopology ι] [Infinite ι] {p : ℝ≥0∞} (hp : p ≠ 0) :
    beta 𝕜 C₀(ι, 𝕜) p = ∞ := by
  have hr : beta ℝ C₀(ι, 𝕜) p = ∞ := by
    apply beta_eq_top_of_linfty_blocks hp 1
    intro n
    let e : Fin n ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    have he : Topology.IsOpenEmbedding e :=
      .of_continuous_injective_isOpenMap continuous_of_discreteTopology e.injective
        (fun _ _ ↦ isOpen_discrete _)
    let L : (Fin n → ℝ) →ₗᵢ[ℝ] (Fin n → 𝕜) :=
      { LinearMap.piMap (fun _ ↦ (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toLinearMap) with
        norm_map' x := by simp [Pi.norm_def, LinearMap.piMap, RCLike.ofRealLI_apply] }
    let T := ((ZeroAtInftyContinuousMap.extendZeroₗᵢ ℝ he).comp
      (ZeroAtInftyContinuousMap.equivFunOnFintype ℝ 𝕜).symm.toLinearIsometry).comp L
    refine ⟨T.toLinearMap, fun x ↦ ⟨(T.norm_map x).ge, ?_⟩⟩
    simp
  exact top_unique (hr.symm.trans_le beta_real_le)

/-- Bounded scalar families on an infinite index have infinite cube constant at every
nonzero exponent, over either real or complex scalars. -/
@[simp] theorem beta_lp_top_eq_top {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι] {p : ℝ≥0∞}
    (hp : p ≠ 0) : beta 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) p = ∞ := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact top_unique ((beta_zeroAtInfty_eq_top (𝕜 := 𝕜) (ι := ι) hp).symm.trans_le
    ((ZeroAtInftyContinuousMap.toLpInfty 𝕜).beta_le p))

/-- Absolutely summable scalar families on an infinite index have infinite cube constant
for every exponent from one through infinity, over either real or complex scalars. -/
@[simp] theorem beta_lp_one_eq_top {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι] {p : ℝ≥0∞}
    (hp : 1 ≤ p) : beta 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) p = ∞ := by
  let q := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent hp
  let := hpq.symm
  have hq : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  rw [← beta_dual (q := q), ← (lp.dualEquiv 𝕜 ι ∞ 1 (by simp)).beta_eq q]
  exact beta_lp_top_eq_top hq

end TauCeti.UMD
