/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Duality
public import TauCeti.Analysis.Normed.Module.UMD.ScalarField
public import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Probability.Martingale.PaleyWalsh.SupNorm
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Supremum-norm blocks obstruct unconditional martingale differences

The optimal cube constant of a finite real or complex scalar supremum-norm space with `N`
coordinates is at least `⌊log₂ N⌋ / 2`, at every nonzero exponent. On a finite index, scalar
`ℓ¹` has the same constant at the conjugate exponent. Consequently a seminormed space containing
all finite real supremum-norm spaces with uniformly bounded distortion has infinite cube
constant. Completeness of the ambient space is unnecessary.

On an infinite discrete index, the spaces `c₀`, `ℓ∞` and `ℓ¹` over either ℝ or ℂ therefore
fail UMD. The first two contain the finite supremum-norm blocks isometrically; conjugate
exponent duality gives the last assertion. For `c₀` and `ℓ∞` the result holds at every
nonzero exponent, while the duality argument for `ℓ¹` includes every exponent from one
through infinity.

The same duality bounds the cube constant of any space in which scalar `ℓ¹` of a finite
dimension is finitely representable. Hence a finite cube constant at an exponent at least one
excludes almost isometric copies of `ℓ¹` of some finite dimension greater than one. This is
the input for nontrivial Rademacher type of UMD spaces.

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
    (PiLp.equivₗᵢ (𝕜 := ℝ) _).toLinearIsometry.comp
      ((LinearIsometry.piLpExtendByZero ∞ ℝ ℝ e).comp
        (PiLp.equivₗᵢ (𝕜 := ℝ) _).symm.toLinearIsometry)
  apply div_two_le_of_paleyWalsh_sup_bound n (uniformOn Set.univ) hp
  intro v c hc
  simpa only [paleyWalshProcess_finiteWordBits] using
    cubeBound_iff.mp (h.of_linearIsometry T) n v c hc

/-- The optimal cube constant of a finite real or complex supremum-norm space grows at least
logarithmically with its number of coordinates. The empty index gives the lower bound zero. -/
theorem log_div_two_le_beta_pi {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (Nat.log 2 (Fintype.card ι) : ℝ≥0∞) / 2 ≤ beta 𝕜 (ι → 𝕜) p := by
  by_cases hi : Fintype.card ι = 0
  · simp [hi]
  -- The real space embeds isometrically, so it suffices to treat real scalars.
  let L : (ι → ℝ) →ₗᵢ[ℝ] (ι → 𝕜) :=
    { LinearMap.piMap (fun _ ↦ (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).toLinearMap) with
      norm_map' x := by simp [Pi.norm_def, RCLike.ofRealLI_apply] }
  refine le_trans ?_ ((L.beta_le p).trans beta_real_le)
  apply le_beta_iff.mpr
  intro C hC
  have h := hC.div_two_le_of_pow_le_card hp (Nat.pow_log_le_self 2 hi)
  have he := (ENNReal.ofReal_le_ofReal h)
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using he

/-- A seminormed real space containing every finite supremum-norm space with a uniformly
bounded distortion has no finite cube bound. The embeddings are normalized to be expansive;
`D` bounds their norms independently of the dimension. -/
theorem beta_eq_top_of_linfty_blocks {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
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
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (r * 2)
  -- The supremum-norm space on `2 ^ n` points embeds isometrically by extension by zero.
  let e : Fin (2 ^ n) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  have he : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap continuous_of_discreteTopology e.injective
      (fun _ _ ↦ isOpen_discrete _)
  let T := (ZeroAtInftyContinuousMap.extendZeroₗᵢ 𝕜 he).comp
    (ZeroAtInftyContinuousMap.equivFunOnFintype 𝕜 𝕜).symm.toLinearIsometry
  refine le_trans ?_ ((log_div_two_le_beta_pi hp).trans (T.beta_le p))
  rw [Fintype.card_fin, Nat.log_pow one_lt_two,
    ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  exact_mod_cast hn

/-- Bounded scalar families on an infinite index have infinite cube constant at every
nonzero exponent, over either real or complex scalars. -/
@[simp] theorem beta_lp_top_eq_top {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι] {p : ℝ≥0∞}
    (hp : p ≠ 0) : beta 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞) p = ∞ := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact top_unique ((beta_zeroAtInfty_eq_top (𝕜 := 𝕜) (ι := ι) hp).symm.trans_le
    ((ZeroAtInftyContinuousMap.toLpInfty 𝕜).beta_le p))

/-- On a finite index, scalar `ℓ¹` and the scalar supremum-norm space have the same optimal
cube constant at conjugate exponents, over either real or complex scalars. -/
theorem beta_lp_one_eq_beta_pi {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p q : ℝ≥0∞}
    [p.HolderConjugate q] : beta 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) q = beta 𝕜 (ι → 𝕜) p := by
  rw [← beta_dual (q := p), ← (lp.dualEquiv 𝕜 ι ∞ 1 (by simp)).beta_eq p]
  exact ((lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).trans (PiLp.equivₗᵢ (𝕜 := 𝕜) _)).beta_eq p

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

/-- If scalar `ℓ¹` on a finite index is finitely representable in a normed space, then at
every exponent from one through infinity the optimal cube constant of the space is at least
half the integer part of the binary logarithm (`Nat.log 2`) of the number of coordinates, over
either real or complex scalars. -/
theorem _root_.TauCeti.FinitelyRepresentable.log_div_two_le_beta {𝕜 ι E : Type*} [RCLike 𝕜]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : FinitelyRepresentable 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) E) :
    (Nat.log 2 (Fintype.card ι) : ℝ≥0∞) / 2 ≤ beta 𝕜 E p := by
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  have hq : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  calc
    _ ≤ beta 𝕜 (ι → 𝕜) q := log_div_two_le_beta_pi hq
    _ = beta 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) p := beta_lp_one_eq_beta_pi.symm
    _ = beta 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) p := (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).beta_eq p
    _ ≤ beta 𝕜 E p := h.beta_le p

/-- A finite cube constant at an exponent from one through infinity excludes almost isometric
copies of scalar `ℓ¹` of some finite dimension greater than one. -/
theorem exists_not_finitelyRepresentable_piLp_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} (hp : 1 ≤ p) (h : beta 𝕜 E p ≠ ∞) :
    ∃ n : ℕ, 1 < n ∧ ¬ FinitelyRepresentable 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) E := by
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top h ENNReal.ofNat_ne_top :
    beta 𝕜 E p * 2 ≠ ∞)
  refine ⟨2 ^ (k + 1), Nat.one_lt_two_pow (Nat.succ_ne_zero k), fun hF ↦ ?_⟩
  have hlog := hF.log_div_two_le_beta hp
  rw [Fintype.card_fin, Nat.log_pow one_lt_two,
    ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)] at hlog
  exact absurd (hlog.trans_lt hk) (not_lt.mpr (by exact_mod_cast k.le_succ))

end TauCeti.UMD
