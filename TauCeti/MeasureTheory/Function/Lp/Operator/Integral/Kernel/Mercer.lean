/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Feature
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.InnerProductSpace.Adjoint.Eigenvalue
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Algebra.InfiniteSum.UniformTail

/-!
# Mercer's theorem

Let `D` be a compact space with a finite Borel measure `μ`, let `𝕜` be `ℝ` or `ℂ`, and let
`k : D → D → 𝕜` be continuous and positive semidefinite (`Matrix.PosSemidef k`: every finite Gram
matrix `(k (x i) (x j))` is positive semidefinite). Mercer's theorem states that the integral
operator `T` of `k` on `L²(μ)` is trace class with `Tr T = ∫ k x x ∂μ`, that its positive
eigenvalues `a n` have continuous orthonormal eigenfunctions `e n` with `∑ a n = ∫ k x x ∂μ`, and
that `k x y = ∑ a n * e n x * conj (e n y)` uniformly for `x` and `y` in the support of `μ`, with
uniformly small absolute tails there. Off the support the expansion can fail: for the point mass
at `x₀` on a two-point space and the identity kernel, every eigenfunction of positive eigenvalue
vanishes at the other point `x₁`, while `k x₁ x₁ = 1`. Finitely many or no positive eigenvalues
are allowed (`a n = 0` from some index on), which covers finite-rank and zero kernels.

## Main results

* `Matrix.PosSemidef.mercer_expansion`: Mercer's theorem.

## Implementation notes

The Kolmogorov feature map `Φ` of `k` (`Matrix.PosSemidef.kolmogorovFeature`) represents the
kernel by inner products, `k x y = ⟪Φ x, Φ y⟫`. With the feature operator
`J = Φ.featureToLp 𝕜 μ`, the integral operator of `k` is `J J†`, and the covariance `J† J` is a
compact positive operator. The covariance eigenvectors of positive eigenvalue, enumerated in
decreasing order of their eigenvalues (`TauCeti.exists_antitone_enumeration`), give Parseval
expansions of the kernel and its diagonal on the support of `μ`, where the eigenvectors in the
kernel of `J` are orthogonal to every feature vector
(`ContinuousMap.inner_eq_zero_of_featureToLp_eq_zero`). Dini's theorem, on the compact support,
makes the diagonal convergence uniform, and this bounds the absolute tails off the diagonal
(`TauCeti.exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq`).

The uniform absolute tail condition is the uniform Cauchy condition for the absolute series
`∑ |a n| |e n x| |e n y|`; it is weaker than summability of the supremum norms of the summands,
which Mercer's theorem does not give.

## References

* J. Mercer, *Functions of positive and negative type, and their connection with the theory of
  integral equations*, Philos. Trans. Roy. Soc. London Ser. A 209 (1909), 415–446.
* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, § 98.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Lemma 4.2.13.
* Ported from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
  `CKMA/Analysis/IntegralEquation/Mercer.lean`, `CKMA.mercer_expansion`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal

namespace TauCeti

variable {D H : Type*} [TopologicalSpace D] [CompactSpace D] [NormedAddCommGroup H]

/-- The `n`-th normalized Mercer function `x ↦ (√(a n))⁻¹ ⟪Φ x, u n⟫`. It is zero when
`a n = 0`. -/
private def mercerFunction (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H] (Φ : C(D, H))
    (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) : C(D, 𝕜) :=
  (((√(a n))⁻¹ : ℝ) : 𝕜) • Φ.featureToContinuousMap 𝕜 (u n)

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]

private theorem mercerFunction_apply (Φ : C(D, H)) (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) (x : D) :
    mercerFunction 𝕜 Φ a u n x = (((√(a n))⁻¹ : ℝ) : 𝕜) * ⟪Φ x, u n⟫_𝕜 := by
  rw [mercerFunction, smul_apply, ContinuousMap.featureToContinuousMap_apply,
    smul_eq_mul]

/-- The `n`-th Mercer term is `⟪Φ x, u n⟫ * conj ⟪Φ y, u n⟫`. -/
private theorem mercerTerm_eq (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H} {n : ℕ} (ha : 0 ≤ a n)
    (hu : a n = 0 → u n = 0) (x y : D) :
    (a n : 𝕜) * mercerFunction 𝕜 Φ a u n x * conj (mercerFunction 𝕜 Φ a u n y) =
      ⟪Φ x, u n⟫_𝕜 * conj ⟪Φ y, u n⟫_𝕜 := by
  rw [mercerFunction_apply, mercerFunction_apply, map_mul, RCLike.conj_ofReal]
  rcases ha.lt_or_eq with hn | hn
  · have h := Real.map_inv_sqrt_sq_mul (algebraMap ℝ 𝕜) hn
    simp only [RCLike.algebraMap_eq_ofReal] at h
    linear_combination (⟪Φ x, u n⟫_𝕜 * conj ⟪Φ y, u n⟫_𝕜) * h
  · simp [← hn, hu hn.symm]

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

private theorem toLp_mercerFunction (Φ : C(D, H)) (a : ℕ → ℝ) (u : ℕ → H) (n : ℕ) :
    ContinuousMap.toLp 2 μ 𝕜 (mercerFunction 𝕜 Φ a u n) =
      (((√(a n))⁻¹ : ℝ) : 𝕜) • Φ.featureToLp 𝕜 μ (u n) := by
  rw [mercerFunction, map_smul, ContinuousMap.featureToLp_apply]

variable [CompleteSpace H]

/-- A Hilbert basis of eigenvectors of the covariance `J† J`, with the eigenvalue of `b i` equal to
`‖J (b i)‖ ^ 2`. -/
private theorem exists_hilbertBasis_eigen (Φ : C(D, H)) :
    ∃ (ι : Set H) (b : HilbertBasis ι 𝕜 H), ∀ i,
      (Φ.featureToLp 𝕜 μ).adjoint (Φ.featureToLp 𝕜 μ (b i)) =
        ((‖Φ.featureToLp 𝕜 μ (b i)‖ ^ 2 : ℝ) : 𝕜) • b i := by
  let J := Φ.featureToLp 𝕜 μ
  obtain ⟨ι, b, ν, hb, hν⟩ :=
    (J.adjoint.comp J).exists_hilbertBasis_forall_hasEigenvector
      ((Φ.isCompactOperator_featureToLp 𝕜 μ).clm_comp J.adjoint)
      J.isPositive_adjoint_comp_self.isSymmetric
  refine ⟨ι, b, fun i ↦ ?_⟩
  have hEig : J.adjoint (J (b i)) = ν i • b i := by
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hb] using
      (hν i).apply_eq_smul
  rwa [J.eq_norm_sq_of_adjoint_apply_apply_eq_smul (b.orthonormal.1 i) hEig] at hEig

/-- The eigen-data of Mercer's theorem in the feature space: the positive eigenvalues
`a n = ‖J (u n)‖ ^ 2` of the covariance `J† J` in decreasing order, padded with zeros, with sum
`∫ ‖Φ x‖ ^ 2`; eigenvectors `u n`, orthonormal where `a n > 0` and zero where `a n = 0`; and the
Parseval expansions of `⟪Φ x, Φ y⟫` and `‖Φ x‖ ^ 2` for `x` in the support of `μ`. -/
private theorem exists_mercer_data (Φ : C(D, H)) :
    ∃ (a : ℕ → ℝ) (u : ℕ → H), (∀ n, a n = ‖Φ.featureToLp 𝕜 μ (u n)‖ ^ 2) ∧ Antitone a ∧
      HasSum a (∫ x, ‖Φ x‖ ^ 2 ∂μ) ∧ (∀ n, a n = 0 → u n = 0) ∧
      (∀ n, (Φ.featureToLp 𝕜 μ).adjoint (Φ.featureToLp 𝕜 μ (u n)) = (a n : 𝕜) • u n) ∧
      (∀ n m, 0 < a n → 0 < a m → ⟪u n, u m⟫_𝕜 = if n = m then 1 else 0) ∧
      (∀ x ∈ μ.support, ∀ y,
        HasSum (fun n ↦ ⟪Φ x, u n⟫_𝕜 * ⟪u n, Φ y⟫_𝕜) ⟪Φ x, Φ y⟫_𝕜) ∧
      ∀ x ∈ μ.support, HasSum (fun n ↦ ‖⟪Φ x, u n⟫_𝕜‖ ^ 2) (‖Φ x‖ ^ 2) := by
  classical
  obtain ⟨ι, b, hbEig⟩ := exists_hilbertBasis_eigen (𝕜 := 𝕜) μ Φ
  let J := Φ.featureToLp 𝕜 μ
  let P : Set ι := {i | 0 < ‖J (b i)‖ ^ 2}
  have hz {i : ι} (hi : i ∉ P) {x : D} (hx : x ∈ μ.support) : ⟪Φ x, b i⟫_𝕜 = 0 :=
    Φ.inner_eq_zero_of_featureToLp_eq_zero (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp
      ((sq_nonneg _).eq_of_not_lt hi).symm)) hx
  have hs := Φ.hasSum_norm_featureToLp_sq 𝕜 μ b
  obtain ⟨j, hj, ha⟩ := exists_antitone_enumeration (fun i : P ↦ ‖J (b i)‖ ^ 2)
    (fun i ↦ i.property) fun _ ↦ finite_setOf_le_of_tendsto_cofinite_zero
      (hs.summable.comp_injective Subtype.val_injective).tendsto_cofinite_zero
  let a : ℕ → ℝ := Sum.elim (fun i : P ↦ ‖J (b i)‖ ^ 2) (fun _ ↦ 0) ∘ j
  let u : ℕ → H := Sum.elim (fun i : P ↦ b i) (fun _ ↦ 0) ∘ j
  have hleft {n : ℕ} (hn : 0 < a n) : ∃ i, j n = Sum.inl i := by
    cases h : j n with
    | inl i => exact ⟨i, rfl⟩
    | inr i => simp [a, Function.comp_def, h] at hn
  have hsum : HasSum a (∫ x, ‖Φ x‖ ^ 2 ∂μ) :=
    hasSum_sumElim_zero_comp_subtype (f := fun i ↦ ‖J (b i)‖ ^ 2) j.injective hj
      (fun i hi ↦ ((sq_nonneg _).eq_of_not_lt hi).symm) hs
  refine ⟨a, u, fun n ↦ ?_, ha, hsum, fun n hn ↦ ?_, fun n ↦ ?_,
    fun n m hn hm ↦ ?_, fun x hx y ↦ ?_, fun x hx ↦ ?_⟩
  · cases h : j n with
    | inl i => simp only [a, u, Function.comp_apply, h, Sum.elim_inl, J]
    | inr i => simp [a, u, Function.comp_def, h]
  · cases h : j n with
    | inl i =>
      simp only [a, Function.comp_apply, h, Sum.elim_inl] at hn
      exact absurd hn (i.property : 0 < ‖J (b i)‖ ^ 2).ne'
    | inr i => simp [u, Function.comp_def, h]
  · cases h : j n with
    | inl i => simpa only [u, a, Function.comp_def, h, Sum.elim_inl] using hbEig i
    | inr i => simp [u, a, Function.comp_def, h]
  · obtain ⟨i, hi⟩ := hleft hn
    obtain ⟨i', hi'⟩ := hleft hm
    have he : i = i' ↔ n = m :=
      ⟨fun h ↦ j.injective (by rw [hi, hi', h]),
        fun h ↦ Sum.inl.inj (hi.symm.trans ((congrArg j h).trans hi'))⟩
    simp only [u, Function.comp_def, hi, hi', Sum.elim_inl, orthonormal_iff_ite.mp b.orthonormal,
      Subtype.coe_inj, he]
  · refine (hasSum_sumElim_zero_comp_subtype (f := fun i ↦ ⟪Φ x, b i⟫_𝕜 * ⟪b i, Φ y⟫_𝕜)
      j.injective hj (fun i hi ↦ by simp [hz hi hx])
      (b.hasSum_inner_mul_inner (Φ x) (Φ y))).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [u, Function.comp_def, h]
  · refine (hasSum_sumElim_zero_comp_subtype (f := fun i ↦ ‖⟪b i, Φ x⟫_𝕜‖ ^ 2)
      j.injective hj (fun i hi ↦ by simp [norm_inner_symm (𝕜 := 𝕜) (b i), hz hi hx])
      (b.hasSum_norm_inner_sq (Φ x))).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [u, Function.comp_def, h, norm_inner_symm (𝕜 := 𝕜) (Φ x)]

/-- The normalized Mercer functions satisfy the eigen-equation of the integral operator of
`⟪Φ x, Φ y⟫` at every point. -/
private theorem integral_inner_mul_mercerFunction (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H} {n : ℕ}
    (hu : (Φ.featureToLp 𝕜 μ).adjoint (Φ.featureToLp 𝕜 μ (u n)) = (a n : 𝕜) • u n) (x : D) :
    ∫ y, ⟪Φ x, Φ y⟫_𝕜 * mercerFunction 𝕜 Φ a u n y ∂μ = a n * mercerFunction 𝕜 Φ a u n x := by
  have hae : ∫ y, ⟪Φ x, Φ y⟫_𝕜 * mercerFunction 𝕜 Φ a u n y ∂μ =
      ∫ y, ⟪Φ x, Φ y⟫_𝕜 * ContinuousMap.toLp 2 μ 𝕜 (mercerFunction 𝕜 Φ a u n) y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(mercerFunction 𝕜 Φ a u n).coeFn_toLp (p := 2) (𝕜 := 𝕜) μ] with y hy
    rw [hy]
  rw [hae, ← Φ.inner_adjoint_featureToLp, toLp_mercerFunction, map_smul, hu, mercerFunction_apply]
  simp only [inner_smul_right]
  ring

/-- The normalized Mercer functions at positive values of `a` are orthonormal in `L²(μ)`. -/
private theorem integral_conj_mercerFunction_mul (Φ : C(D, H)) {a : ℕ → ℝ} {u : ℕ → H} {n m : ℕ}
    (hu : (Φ.featureToLp 𝕜 μ).adjoint (Φ.featureToLp 𝕜 μ (u m)) = (a m : 𝕜) • u m)
    (horth : ⟪u n, u m⟫_𝕜 = if n = m then 1 else 0) (hm : 0 < a m) :
    ∫ x, conj (mercerFunction 𝕜 Φ a u n x) * mercerFunction 𝕜 Φ a u m x ∂μ =
      if n = m then 1 else 0 := by
  -- the eigen-equation gives the inner products of the images `J (u n)`
  have hJ : ⟪Φ.featureToLp 𝕜 μ (u n), Φ.featureToLp 𝕜 μ (u m)⟫_𝕜 =
      a m * if n = m then 1 else 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hu, inner_smul_right, horth]
  have hinner : ∫ x, conj (mercerFunction 𝕜 Φ a u n x) * mercerFunction 𝕜 Φ a u m x ∂μ =
      ⟪ContinuousMap.toLp 2 μ 𝕜 (mercerFunction 𝕜 Φ a u n),
        ContinuousMap.toLp 2 μ 𝕜 (mercerFunction 𝕜 Φ a u m)⟫_𝕜 := by
    simp only [ContinuousMap.inner_toLp, mul_comm]
  rw [hinner, toLp_mercerFunction, toLp_mercerFunction, inner_smul_left, inner_smul_right, hJ,
    RCLike.conj_ofReal]
  -- it remains to normalize the scalars
  split_ifs with h
  · subst h
    have h := Real.map_inv_sqrt_sq_mul (algebraMap ℝ 𝕜) hm
    simp only [RCLike.algebraMap_eq_ofReal] at h
    linear_combination h
  · simp

/-- **Mercer's theorem.** For a continuous positive-semidefinite kernel `k` on a compact
space with a finite Borel measure `μ`, the integral operator `T` of `k` on `L²(μ)` is trace class
with `Tr T = ∫ x, k x x ∂μ`; there are eigenvalues `a n ≥ 0`, antitone and summable with
`∑' n, a n = ∫ x, re (k x x) ∂μ`, and continuous functions `e n`, orthonormal and eigenfunctions
of the kernel at each positive `a n`, such that `k x y = ∑ n, a n * e n x * conj (e n y)` uniformly
for `x` and `y` in the support of `μ`, with uniformly small absolute tails there. In particular the
partial sums converge uniformly on `μ.support ×ˢ μ.support`
(`HasSumUniformlyOn.tendstoUniformlyOn_finsetRange`), and the series converges pointwise
(`HasSumUniformlyOn.hasSum`). -/
theorem _root_.Matrix.PosSemidef.mercer_expansion {k : D → D → 𝕜} (hk : Matrix.PosSemidef k)
    (hc : Continuous fun p : D × D ↦ k p.1 p.2) (μ : Measure D) [IsFiniteMeasure μ] :
    ∃ (a : ℕ → ℝ) (e : ℕ → C(D, 𝕜)) (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ),
      (∀ n, 0 ≤ a n) ∧ Antitone a ∧ Summable a ∧ T.nuclearENorm ≠ ∞ ∧
      IsKernelOperatorL2 T (fun p ↦ k p.1 p.2) ∧
      (∀ n, 0 < a n → ∀ x, ∫ y, k x y * e n y ∂μ = a n * e n x) ∧
      (∀ n m, 0 < a n → 0 < a m →
        ∫ x, conj (e n x) * e m x ∂μ = if n = m then 1 else 0) ∧
      HasSumUniformlyOn (fun n p ↦ (a n : 𝕜) * e n p.1 * conj (e n p.2)) (fun p ↦ k p.1 p.2)
        (μ.support ×ˢ μ.support) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
        ∀ p ∈ μ.support ×ˢ μ.support, ∑ n ∈ s, ‖(a n : 𝕜) * e n p.1 * conj (e n p.2)‖ < ε) ∧
      ∑' n, a n = ∫ x, RCLike.re (k x x) ∂μ ∧ T.trace = ∫ x, k x x ∂μ := by
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_𝕜 := (hk.inner_kolmogorovFeature x y).symm
  simp only [hkΦ]
  obtain ⟨a, u, hau, ha, hsum, hu0, huEig, huOrth, hPars, hDiag⟩ := exists_mercer_data (𝕜 := 𝕜) μ Φ
  have ha0 (n : ℕ) : 0 ≤ a n := hau n ▸ sq_nonneg _
  have hTerm (n : ℕ) (p : D × D) := mercerTerm_eq (𝕜 := 𝕜) Φ (ha0 n) (hu0 n) p.1 p.2
  have htail (ε : ℝ) (hε : ε > 0) : ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) →
      ∀ p ∈ μ.support ×ˢ μ.support, ∑ n ∈ s, ‖(a n : 𝕜) * mercerFunction 𝕜 Φ a u n p.1 *
        conj (mercerFunction 𝕜 Φ a u n p.2)‖ < ε := by
    have : CompactSpace μ.support :=
      isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
    obtain ⟨N, hN⟩ := exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq
      (c := fun n (x : μ.support) ↦ ⟪Φ x, u n⟫_𝕜) (d := fun x ↦ ‖Φ x‖ ^ 2)
      (fun n ↦ (Φ.continuous.comp continuous_subtypeVal).inner continuous_const)
      ((Φ.continuous.comp continuous_subtypeVal).norm.pow 2) (fun x ↦ hDiag x x.property) hε
    exact ⟨N, fun s hs p hp ↦ by
      simpa only [hTerm, norm_mul, RCLike.norm_conj] using hN s hs ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩⟩
  refine ⟨a, mercerFunction 𝕜 Φ a u, (Φ.featureToLp 𝕜 μ).comp (Φ.featureToLp 𝕜 μ).adjoint, ha0, ha,
    hsum.summable, Φ.nuclearENorm_featureToLp_comp_adjoint 𝕜 μ ▸ ENNReal.ofReal_ne_top,
    Φ.isKernelOperatorL2_featureToLp_comp_adjoint 𝕜 μ,
    fun n _ ↦ integral_inner_mul_mercerFunction μ Φ (huEig n),
    fun n m hn hm ↦ integral_conj_mercerFunction_mul μ Φ (huEig m) (huOrth n m hn hm) hm,
    hasSumUniformlyOn_of_forall_exists_tail_sum_norm_lt (fun p hp ↦ ?_) htail, htail, ?_,
    Φ.trace_featureToLp_comp_adjoint 𝕜 μ⟩
  · simp only [hTerm, inner_conj_symm]
    exact hPars p.1 hp.1 p.2
  · rw [hsum.tsum_eq]
    exact integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) (Φ x)).symm)

end TauCeti
