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
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.Probability.Independence.FairBits
import TauCeti.Probability.Martingale.PaleyWalsh.SupNorm
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.RCLike.Pi
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Finite ℓ∞ and ℓ¹ blocks obstruct unconditional martingale differences

On at least `2 ^ n` real or complex scalar coordinates the supremum-norm space has optimal
cube constant at least `(2 * n + 1) / 3` at every nonzero exponent. On a finite index, scalar
`ℓ¹` has the same constant at the conjugate exponent. Thus a space with cube bound `C` at
an exponent from one through infinity containing such an `ℓ¹` block with distortion at most
`D` satisfies `2 * n + 1 ≤ 3 * D * C`. Uniformly bounded distortion for arbitrarily large
`ℓ¹` blocks or for all finite real supremum-norm spaces forces the cube constant to be
infinite. Completeness of the ambient space is unnecessary.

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

We start the binary witness `TauCeti.paleyWalshSupAmplitudes` at the constant vector `-1/2`.
Negating the initial value and applying alternating signs to the jumps gives `n + 1/2` on
the sampled diagonal, while the original terminal norm is at most `3/2`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ZeroAtInfty

namespace TauCeti.UMD

private theorem shifted_sup_bound {n : ℕ} {p : ℝ≥0∞} {C : ℝ≥0}
    (h : CubeBound ℝ ((Fin n → Bool) → ℝ) p C) (hp : p ≠ 0) :
    2 * (n : ℝ) + 1 ≤ 3 * C := by
  let x : (Fin n → Bool) → ℝ := fun _ ↦ -(1 / 2)
  let v := paleyWalshSupAmplitudes n
  let c : ℕ → ℝ
    | 0 => -1
    | k + 1 => (-1) ^ k
  obtain ⟨Ω, m, μ, r, hr, hind, hfair, _⟩ := exists_independent_fair_bits ℕ
  have ht := (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mp h n x v c (by rintro (_ | k) <;> simp [c])
  rw [eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    ← paleyWalshProcess_finiteWordBits, ← paleyWalshProcess_finiteWordBits] at ht
  let Y := paleyWalshProcess (finiteWordBits n) ((-1 : ℝ) • x)
    (fun k a ↦ (-1 : ℝ) ^ k • v k a) n
  have hdiag (w : Fin n → Bool) : ‖(1 / 2 + n : ℝ)‖ ≤ ‖Y w‖ := by
    have hd := paleyWalshProcess_sup_alternating_diagonal n w
    simp only [paleyWalshProcess_apply, zero_add] at hd
    simpa only [Y, paleyWalshProcess_apply, Pi.add_apply, Pi.neg_apply, v, hd,
      neg_one_smul, x, neg_neg] using norm_le_pi_norm (Y w) w
  have hlow := eLpNorm_mono (p := p) (μ := uniformOn Set.univ)
    (f := fun _ : Fin n → Bool ↦ (1 / 2 + n : ℝ)) aestronglyMeasurable_const hdiag
  have hhigh := eLpNorm_le_of_ae_bound (p := p) (μ := uniformOn Set.univ)
    (f := paleyWalshProcess (finiteWordBits n) x v n)
    .of_discrete (.of_forall (norm_paleyWalshProcess_sup_shift_le n))
  simp only [measure_univ, ENNReal.one_rpow, one_mul] at hhigh
  have hcomp := hlow.trans (ht.trans (mul_le_mul_right hhigh _))
  rw [eLpNorm_const_of_isProbabilityMeasure _ hp,
    Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at hcomp
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomp]

/-- On at least `2 ^ n` scalar coordinates the supremum-norm cube constant is at least
`(2 * n + 1) / 3` at every nonzero exponent. -/
theorem le_beta_pi_of_pow_le_card {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞} {n : ℕ}
    (hp : p ≠ 0) (hn : 2 ^ n ≤ Fintype.card ι) :
    ENNReal.ofReal ((2 * (n : ℝ) + 1) / 3) ≤ beta 𝕜 (ι → 𝕜) p := by
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
    (ι := Fin n → Bool) (ι' := ι) (by simpa using hn)
  refine le_trans ?_ ((T.beta_le p).trans (((piOfRealLI 𝕜 ι).beta_le p).trans beta_real_le))
  refine le_beta_iff.mpr fun C hC ↦ ENNReal.ofReal_le_coe.mpr ?_
  linarith [shifted_sup_bound hC hp]

/-- A cube bound on a finite real or complex supremum-norm space with at least `2 ^ n`
coordinates is at least `n / 2` at every nonzero exponent. -/
theorem CubeBound.div_two_le_of_pow_le_card {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {p : ℝ≥0∞} {C : ℝ≥0} (h : CubeBound 𝕜 (ι → 𝕜) p C) (hp : p ≠ 0)
    {n : ℕ} (hn : 2 ^ n ≤ Fintype.card ι) : (n : ℝ) / 2 ≤ C := by
  have hb := (le_beta_pi_of_pow_le_card hp hn).trans h.beta_le
  linarith [ENNReal.ofReal_le_coe.mp hb, Nat.cast_nonneg (α := ℝ) n]

private theorem log_div_two_le_beta_of_pow_le {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} {N : ℕ}
    (h : ∀ {n : ℕ}, 2 ^ n ≤ N → ENNReal.ofReal ((2 * (n : ℝ) + 1) / 3) ≤ beta 𝕜 E p) :
    (Nat.log 2 N : ℝ≥0∞) / 2 ≤ beta 𝕜 E p := by
  by_cases hN : N = 0
  · simp [hN]
  refine le_trans ?_ (h (Nat.pow_log_le_self 2 hN))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)])

/-- The optimal cube constant of a finite real or complex supremum-norm space grows at least
logarithmically with its number of coordinates. The empty index gives the lower bound zero. -/
theorem log_div_two_le_beta_pi {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (Nat.log 2 (Fintype.card ι) : ℝ≥0∞) / 2 ≤ beta 𝕜 (ι → 𝕜) p := by
  exact log_div_two_le_beta_of_pow_le (fun hn ↦ le_beta_pi_of_pow_le_card hp hn)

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

section

variable {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞} {n : ℕ}

/-- On at least `2 ^ n` scalar coordinates the ℓ¹ cube constant is at least
`(2 * n + 1) / 3` at every exponent from one through infinity. -/
theorem le_beta_piLp_one_of_pow_le_card (hp : 1 ≤ p) (hn : 2 ^ n ≤ Fintype.card ι) :
    ENNReal.ofReal ((2 * (n : ℝ) + 1) / 3) ≤ beta 𝕜 (PiLp 1 (fun _ : ι ↦ 𝕜)) p := by
  let q := ENNReal.conjExponent p
  have : q.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  rw [← (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).beta_eq p, beta_lp_one_eq_beta_pi (p := q)]
  exact le_beta_pi_of_pow_le_card (ENNReal.HolderConjugate.ne_zero q p) hn

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For a finite ℓ¹ block, the product of its distortion bound `A * B` and any ambient
cube bound at an exponent from one through infinity grows at least logarithmically
with the dimension. The comparison constants `A` and `B` need not be normalized. -/
theorem CubeBound.le_mul_of_piLp_one {C A B : ℝ≥0} (h : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hn : 2 ^ n ≤ Fintype.card ι)
    (T : PiLp 1 (fun _ : ι ↦ 𝕜) →ₗ[𝕜] E)
    (hlo : ∀ x, ‖x‖ ≤ A * ‖T x‖) (hhi : ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    2 * (n : ℝ) + 1 ≤ 3 * (A * B : ℝ≥0) * C := by
  have hb := (le_beta_piLp_one_of_pow_le_card hp hn).trans (h.of_norm_bounds T hlo hhi).beta_le
  have hreal := ENNReal.ofReal_le_coe.mp hb
  push_cast at hreal ⊢
  linarith

/-- A seminormed space containing arbitrarily large finite ℓ¹ blocks with uniformly
bounded distortion fails UMD at every exponent from one through infinity. -/
theorem beta_eq_top_of_l1_blocks (hp : 1 ≤ p) (D : ℝ≥0)
    (h : ∀ N : ℕ, ∃ m ≥ N, ∃ (T : PiLp 1 (fun _ : Fin m ↦ 𝕜) →ₗ[𝕜] E) (A B : ℝ≥0),
      A * B ≤ D ∧ (∀ x, ‖x‖ ≤ A * ‖T x‖) ∧ (∀ x, ‖T x‖ ≤ B * ‖x‖)) :
    beta 𝕜 E p = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := beta_ne_top_iff.mp hfin
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * (D : ℝ) * C)
  obtain ⟨m, hm, T, A, B, hD, hlo, hhi⟩ := h (2 ^ k)
  have hbound := hC.le_mul_of_piLp_one hp (n := k) (by simpa using hm) T hlo hhi
  have hle : 3 * ((A * B : ℝ≥0) : ℝ) * C ≤ 3 * (D : ℝ) * C := by gcongr
  linarith

end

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
  refine le_trans ?_ (h.beta_le p)
  exact log_div_two_le_beta_of_pow_le (fun hn ↦ le_beta_piLp_one_of_pow_le_card hp hn)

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
