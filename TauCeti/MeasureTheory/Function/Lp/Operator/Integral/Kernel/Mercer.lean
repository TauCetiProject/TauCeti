/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Feature
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Algebra.InfiniteSum.UniformTail
import TauCeti.Topology.Order.OrderClosed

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

The eigenfunctions need not be the ones that the theorem produces. For *every* Hilbert basis `(φ i)`
of `L²(μ)` consisting of eigenfunctions of `T`, the eigenvalues `ν i` are nonnegative with sum
`∫ k x x ∂μ`, each `φ i` with `ν i ≠ 0` has a continuous representative `g i`, and
`k x y = ∑ ν i * g i x * conj (g i y)` uniformly on the support, unconditionally along finite sets
of indices. Such a basis always exists. If `μ` is positive on nonempty open sets, its support is
all of `D`, and the expansion is uniform on `D × D`.

## Main results

* `Matrix.PosSemidef.nonneg_and_hasSum_eigenvalue_of_hilbertBasis`: the eigenvalues along a
  Hilbert basis of eigenfunctions are nonnegative and sum to `∫ k x x ∂μ`.
* `Matrix.PosSemidef.hasSumUniformlyOn_of_hilbertBasis`: the expansion of the kernel along a
  Hilbert basis of eigenfunctions, uniform on the support of `μ`.
* `Matrix.PosSemidef.mercer_of_hilbertBasis`: Mercer's theorem for an arbitrary Hilbert basis of
  eigenfunctions and a measure that is positive on nonempty open sets.
* `Matrix.PosSemidef.exists_hilbertBasis_ae_integral_mul_eq`: a Hilbert basis of eigenfunctions
  exists.
* `Matrix.PosSemidef.mercer_expansion`: Mercer's theorem, with the positive eigenvalues enumerated
  in decreasing order.

## Implementation notes

The Kolmogorov feature map `Φ` of `k` (`Matrix.PosSemidef.kolmogorovFeature`) represents the
kernel by inner products, `k x y = ⟪Φ x, Φ y⟫`. With the feature operator
`J = Φ.featureToLp 𝕜 μ`, the integral operator of `k` is `J J†`. If `φ` is a Hilbert basis of
eigenvectors of `J J†`, the vectors `J† (φ i)` are pairwise orthogonal with squared norms `ν i`.
For `y` in the support of `μ` the feature vector `Φ y` is orthogonal to the kernel of `J`
(`ContinuousMap.inner_eq_zero_of_featureToLp_eq_zero`), so it lies in the closure of the range of
`J†` and is the sum of its projections onto the lines spanned by the `J† (φ i)`
(`HilbertBasis.hasSum_inner_div_smul_apply`). Taking the inner product with `Φ x` gives the
expansion of the kernel, because `⟪Φ x, J† (φ i)⟫ = ν i * g i x` on the support. This holds for
every eigenbasis, so the multiplicities of the eigenvalues play no role. Dini's theorem, on the
compact support, makes the diagonal convergence uniform, and this bounds the absolute tails off the
diagonal (`TauCeti.exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq`).

The uniform absolute tail condition is the uniform Cauchy condition for the absolute series
`∑ |a n| |e n x| |e n y|`; it is weaker than summability of the supremum norms of the summands,
which Mercer's theorem does not give.

## References

* J. Mercer, *Functions of positive and negative type, and their connection with the theory of
  integral equations*, Philos. Trans. Roy. Soc. London Ser. A 209 (1909), 415–446.
* F. Riesz and B. Sz.-Nagy, *Functional Analysis*, Ungar, 1955, § 98.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Lemma 4.2.13.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Springer, 2015, Theorem 11.3.
* G. J. Lord, C. E. Powell and T. Shardlow, *An Introduction to Computational Stochastic PDEs*,
  Cambridge University Press, 2014, Theorem 1.80.
* `Matrix.PosSemidef.mercer_expansion` is adapted from B. Braams, `lean-CKMA`
  (<https://github.com/bjbraams/lean-CKMA>), `CKMA/Analysis/IntegralEquation/Mercer.lean`,
  `CKMA.mercer_expansion`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal

namespace TauCeti

variable {D 𝕜 : Type*} [TopologicalSpace D] [RCLike 𝕜]

/-- **Uniform tails of a Mercer series.** Let `a i ≥ 0` and let `e i` be continuous functions such
that `∑ i, a i * e i x * conj (e i x) = k x x` for every `x` in a compact set `K`, with `k`
continuous. Then the finite sums of `‖a i * e i x * conj (e i y)‖` over indices outside a suitable
finite set are uniformly small for `x`, `y` in `K`. -/
private theorem exists_forall_tail_sum_norm_mercerTerm_lt {κ : Type*} {K : Set D}
    (hK : IsCompact K) {k : D → D → 𝕜} (hc : Continuous fun p : D × D ↦ k p.1 p.2) {a : κ → 𝕜}
    (ha : ∀ i, 0 ≤ a i) (e : κ → C(D, 𝕜))
    (h : ∀ x ∈ K, HasSum (fun i ↦ a i * e i x * conj (e i x)) (k x x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset κ, ∀ s : Finset κ, Disjoint s t → ∀ p ∈ K ×ˢ K,
      ∑ i ∈ s, ‖a i * e i p.1 * conj (e i p.2)‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hnorm (i : κ) (x y : D) :
      ‖(√‖a i‖ : 𝕜) * e i x‖ * ‖(√‖a i‖ : 𝕜) * e i y‖ = ‖a i * e i x * conj (e i y)‖ := by
    simp only [norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)]
    linear_combination (‖e i x‖ * ‖e i y‖) * Real.mul_self_sqrt (norm_nonneg (a i))
  have hdiag (x : K) : HasSum (fun i ↦ ‖(√‖a i‖ : 𝕜) * e i x‖ ^ 2) (RCLike.re (k x x)) := by
    refine (RCLike.hasSum_re 𝕜 (h x x.property)).congr_fun fun i ↦ ?_
    -- the diagonal terms are nonnegative, so they equal their norms
    have hterm : 0 ≤ a i * e i x * conj (e i x) := by
      rw [mul_assoc, RCLike.mul_conj]
      exact mul_nonneg (ha i) (by positivity)
    rw [sq, hnorm, ← RCLike.ofReal_re (K := 𝕜) ‖_‖, RCLike.norm_of_nonneg' hterm]
  obtain ⟨t, ht⟩ := exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq
    (fun i ↦ by fun_prop)
    (RCLike.continuous_re.comp (hc.comp (continuous_subtypeVal.prodMk continuous_subtypeVal)))
    hdiag hε
  exact ⟨t, fun s hs p hp ↦ by simpa only [hnorm] using ht s hs ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩⟩

variable [CompactSpace D] [MeasurableSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]

section Feature

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (Φ : C(D, H))

/-- An almost-everywhere eigenfunction of the kernel `⟪Φ x, Φ y⟫` is an eigenvector of `J J†`, for
the feature operator `J` of `Φ`. -/
private theorem featureToLp_adjoint_apply_eq_smul {f : Lp 𝕜 2 μ} {r : 𝕜}
    (hf : ∀ᵐ x ∂μ, ∫ y, ⟪Φ x, Φ y⟫_𝕜 * f y ∂μ = r * f x) :
    Φ.featureToLp 𝕜 μ ((Φ.featureToLp 𝕜 μ).adjoint f) = r • f := by
  refine Lp.ext ?_
  filter_upwards [isKernelOperatorL2_def.1 (Φ.isKernelOperatorL2_featureToLp_comp_adjoint 𝕜 μ) f,
    Lp.coeFn_smul r f, hf] with x h₁ h₂ h₃
  rw [← ContinuousLinearMap.comp_apply, h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul]

/-- For a unit eigenvector `f` of `J J†`, the eigenvalue is `‖J† f‖ ^ 2`. -/
private theorem norm_adjoint_featureToLp_sq {f : Lp 𝕜 2 μ} (hf1 : ‖f‖ = 1) {r : 𝕜}
    (hf : Φ.featureToLp 𝕜 μ ((Φ.featureToLp 𝕜 μ).adjoint f) = r • f) :
    ((‖(Φ.featureToLp 𝕜 μ).adjoint f‖ ^ 2 : ℝ) : 𝕜) = r := by
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, ContinuousLinearMap.adjoint_inner_left,
    hf, inner_smul_right, inner_self_eq_one_of_norm_eq_one hf1, mul_one]

/-- **Expansion of the kernel along the images of an eigenbasis.** Let `φ` be a Hilbert basis of
eigenvectors of `J J†` with eigenvalues `ν`, and let `y` be in the support of `μ`. If
`ν i * u i = ⟪Φ x, J† (φ i)⟫` and `ν i * v i = ⟪Φ y, J† (φ i)⟫` for every `i`, then
`∑ i, ν i * u i * conj (v i) = ⟪Φ x, Φ y⟫`. -/
private theorem hasSum_mul_mul_conj_of_eigenbasis {ι : Type*} (φ : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))
    {ν : ι → 𝕜} (hφ : ∀ i, Φ.featureToLp 𝕜 μ ((Φ.featureToLp 𝕜 μ).adjoint (φ i)) = ν i • φ i)
    {x y : D} (hy : y ∈ μ.support) {u v : ι → 𝕜}
    (hu : ∀ i, ν i * u i = ⟪Φ x, (Φ.featureToLp 𝕜 μ).adjoint (φ i)⟫_𝕜)
    (hv : ∀ i, ν i * v i = ⟪Φ y, (Φ.featureToLp 𝕜 μ).adjoint (φ i)⟫_𝕜) :
    HasSum (fun i ↦ ν i * u i * conj (v i)) ⟪Φ x, Φ y⟫_𝕜 := by
  set J := Φ.featureToLp 𝕜 μ
  have hnorm (i : ι) : ((‖J.adjoint (φ i)‖ ^ 2 : ℝ) : 𝕜) = ν i :=
    norm_adjoint_featureToLp_sq Φ (φ.orthonormal.1 i) (hφ i)
  have hconj (i : ι) : conj (ν i) = ν i := by rw [← hnorm, RCLike.conj_ofReal]
  have horth : Pairwise fun i j ↦ ⟪J.adjoint (φ i), J.adjoint (φ j)⟫_𝕜 = 0 := fun i j hij ↦ by
    simp [ContinuousLinearMap.adjoint_inner_left, hφ, inner_smul_right, φ.orthonormal.2 hij]
  -- on the support, `Φ y` is orthogonal to the kernel of `J`
  have hmem : Φ y ∈ J.adjoint.range.topologicalClosure := by
    rw [← ContinuousLinearMap.orthogonal_ker, Submodule.mem_orthogonal']
    exact fun h hh ↦ Φ.inner_eq_zero_of_featureToLp_eq_zero hh hy
  refine ((φ.hasSum_inner_div_smul_apply horth hmem).mapL (innerSL 𝕜 (Φ x))).congr_fun fun i ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, ← hu, ← inner_conj_symm, ← hv, hnorm, map_mul, hconj]
  rcases eq_or_ne (ν i) 0 with h | h
  · simp [h]
  · field_simp

end Feature

section Eigenbasis

variable {k : D → D → 𝕜}

variable {ι : Type*} {ν : ι → 𝕜}

omit [BorelSpace D] in
/-- Eigenfunctions of a continuous kernel have continuous representatives `g i`, for the nonzero
eigenvalues `ν i`, that satisfy the eigenvalue equation at every point. -/
private theorem exists_continuousMap_eigenfunction [OpensMeasurableSpace D]
    (hc : Continuous fun p : D × D ↦ k p.1 p.2) {f : ι → Lp 𝕜 2 μ}
    (hf : ∀ i, ∀ᵐ x ∂μ, ∫ y, k x y * f i y ∂μ = ν i * f i x) :
    ∃ g : ι → C(D, 𝕜), ∀ i, ν i ≠ 0 →
      f i =ᵐ[μ] g i ∧ ∀ x, ∫ y, k x y * g i y ∂μ = ν i * g i x := by
  choose! g hg using fun i (hi : ν i ≠ 0) ↦
    exists_continuousMap_ae_eq_of_ae_integral_kernel_smul_eq hc
      ((Lp.memLp (f i)).integrable one_le_two) hi (hf i)
  exact ⟨g, hg⟩

variable (φ : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ))

/-- **The eigenvalues are nonnegative and sum to the trace.** For a Hilbert basis of `L²(μ)`
consisting of eigenfunctions of the integral operator of a continuous positive-semidefinite kernel
`k`, the eigenvalues are nonnegative real numbers with sum `∫ x, k x x ∂μ`. -/
theorem _root_.Matrix.PosSemidef.nonneg_and_hasSum_eigenvalue_of_hilbertBasis
    (hk : Matrix.PosSemidef k) (hc : Continuous fun p : D × D ↦ k p.1 p.2)
    (hφ : ∀ i, ∀ᵐ x ∂μ, ∫ y, k x y * φ i y ∂μ = ν i * φ i x) :
    (∀ i, 0 ≤ ν i) ∧ HasSum ν (∫ x, k x x ∂μ) := by
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_𝕜 := (hk.inner_kolmogorovFeature x y).symm
  simp only [hkΦ] at hφ ⊢
  have hev (i : ι) := featureToLp_adjoint_apply_eq_smul Φ (hφ i)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [← norm_adjoint_featureToLp_sq Φ (φ.orthonormal.1 i) (hev i)]
    exact RCLike.ofReal_nonneg.2 (sq_nonneg _)
  · rw [← Φ.trace_featureToLp_comp_adjoint 𝕜 μ]
    refine (ContinuousLinearMap.hasSum_inner_apply_trace φ
      ((OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top _).2
        (Φ.nuclearENorm_featureToLp_comp_adjoint 𝕜 μ ▸ ENNReal.ofReal_ne_top))).congr_fun fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hev, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one (φ.orthonormal.1 i), mul_one]

/-- **Mercer's expansion along an arbitrary eigenbasis.** Let `k` be a continuous
positive-semidefinite kernel on a compact space with a finite Borel measure `μ`, let `φ` be a
Hilbert basis of `L²(μ)` consisting of eigenfunctions of the integral operator of `k`, with
eigenvalues `ν i`, and let `g i` be a continuous representative of `φ i` for each `ν i ≠ 0`. Then
`k x y = ∑ i, ν i * g i x * conj (g i y)`, with unconditional convergence along finite sets of
indices, uniform for `x` and `y` in the support of `μ`. -/
theorem _root_.Matrix.PosSemidef.hasSumUniformlyOn_of_hilbertBasis (hk : Matrix.PosSemidef k)
    (hc : Continuous fun p : D × D ↦ k p.1 p.2)
    (hφ : ∀ i, ∀ᵐ x ∂μ, ∫ y, k x y * φ i y ∂μ = ν i * φ i x) {g : ι → C(D, 𝕜)}
    (hg : ∀ i, ν i ≠ 0 → φ i =ᵐ[μ] g i) :
    HasSumUniformlyOn (fun i p ↦ ν i * g i p.1 * conj (g i p.2)) (fun p ↦ k p.1 p.2)
      (μ.support ×ˢ μ.support) := by
  have hν := (hk.nonneg_and_hasSum_eigenvalue_of_hilbertBasis φ hc hφ).1
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_𝕜 := (hk.inner_kolmogorovFeature x y).symm
  simp only [hkΦ] at hφ
  -- both sides are continuous and agree almost everywhere, hence on the support
  have hgΦ {x : D} (hx : x ∈ μ.support) (i : ι) :
      ν i * g i x = ⟪Φ x, (Φ.featureToLp 𝕜 μ).adjoint (φ i)⟫_𝕜 := by
    refine Measure.eqOn_support_of_ae_eq (f := fun z ↦ ν i * g i z)
      (g := fun z ↦ ⟪Φ z, (Φ.featureToLp 𝕜 μ).adjoint (φ i)⟫_𝕜) (by fun_prop) (by fun_prop) ?_ hx
    filter_upwards [hφ i, eventually_imp_distrib_left.2 (hg i)] with z hz hz'
    rw [Φ.inner_adjoint_featureToLp, hz]
    rcases eq_or_ne (ν i) 0 with h | h
    · simp [h]
    · rw [hz' h]
  have hsum : ∀ x ∈ μ.support, ∀ y ∈ μ.support,
      HasSum (fun i ↦ ν i * g i x * conj (g i y)) (k x y) := fun x hx y hy ↦ by
    rw [hkΦ]
    exact hasSum_mul_mul_conj_of_eigenbasis Φ φ
      (fun i ↦ featureToLp_adjoint_apply_eq_smul Φ (hφ i)) hy (hgΦ hx) (hgΦ hy)
  refine hasSumUniformlyOn_of_forall_exists_tail_norm_sum_lt
    (fun p hp ↦ hsum p.1 hp.1 p.2 hp.2) fun ε hε ↦ ?_
  obtain ⟨t, ht⟩ := exists_forall_tail_sum_norm_mercerTerm_lt
    Measure.isClosed_support.isCompact hc hν g (fun x hx ↦ hsum x hx x hx) hε
  exact ⟨t, fun s hs p hp ↦ (norm_sum_le _ _).trans_lt (ht s hs p hp)⟩

/-- **Mercer's theorem for an arbitrary eigenbasis.** Let `k` be a continuous
positive-semidefinite kernel on a compact space with a finite Borel measure `μ` that is positive on
nonempty open sets, and let `φ` be a Hilbert basis of `L²(μ)` consisting of eigenfunctions of the
integral operator of `k`, with eigenvalues `ν i`. Then the `ν i` are nonnegative with sum
`∫ x, k x x ∂μ`; each `φ i` with `ν i ≠ 0` has a continuous representative; and for any choice of
continuous functions `g i` that represent `φ i` whenever `ν i ≠ 0`,
`k x y = ∑ i, ν i * g i x * conj (g i y)` uniformly on `D × D`, unconditionally. -/
theorem _root_.Matrix.PosSemidef.mercer_of_hilbertBasis [μ.IsOpenPosMeasure]
    (hk : Matrix.PosSemidef k) (hc : Continuous fun p : D × D ↦ k p.1 p.2)
    (hφ : ∀ i, ∀ᵐ x ∂μ, ∫ y, k x y * φ i y ∂μ = ν i * φ i x) :
    (∀ i, 0 ≤ ν i) ∧ HasSum ν (∫ x, k x x ∂μ) ∧
      (∀ i, ν i ≠ 0 → ∃ g : C(D, 𝕜), φ i =ᵐ[μ] g) ∧
      ∀ g : ι → C(D, 𝕜), (∀ i, ν i ≠ 0 → φ i =ᵐ[μ] g i) →
        HasSumUniformly (fun i (p : D × D) ↦ ν i * g i p.1 * conj (g i p.2))
          (fun p ↦ k p.1 p.2) := by
  obtain ⟨hν, hsum⟩ := hk.nonneg_and_hasSum_eigenvalue_of_hilbertBasis φ hc hφ
  refine ⟨hν, hsum, fun i hi ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, hg⟩ := exists_continuousMap_eigenfunction hc hφ
    exact ⟨g i, (hg i hi).1⟩
  · simpa only [Measure.support_eq_univ, univ_prod_univ, hasSumUniformlyOn_univ_iff] using
      hk.hasSumUniformlyOn_of_hilbertBasis φ hc hφ hg

end Eigenbasis

section Expansion

variable {k : D → D → 𝕜} (hk : Matrix.PosSemidef k) (hc : Continuous fun p : D × D ↦ k p.1 p.2)
include hk hc

variable (μ) in
/-- **Existence of an eigenbasis.** For a continuous positive-semidefinite kernel on a compact
space with a finite Borel measure `μ`, some Hilbert basis of `L²(μ)` consists of eigenfunctions of
the integral operator of the kernel. The eigenvalues `ν i` are real; they are nonnegative by
`Matrix.PosSemidef.nonneg_and_hasSum_eigenvalue_of_hilbertBasis`. -/
theorem _root_.Matrix.PosSemidef.exists_hilbertBasis_ae_integral_mul_eq :
    ∃ (s : Set (Lp 𝕜 2 μ)) (φ : HilbertBasis s 𝕜 (Lp 𝕜 2 μ)) (ν : s → ℝ),
      ∀ i, ∀ᵐ x ∂μ, ∫ y, k x y * φ i y ∂μ = (ν i : 𝕜) * φ i x := by
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_𝕜 := (hk.inner_kolmogorovFeature x y).symm
  set J := Φ.featureToLp 𝕜 μ
  obtain ⟨s, φ, -, hφ⟩ := (IsCompactOperator.adjoint
    (Φ.isCompactOperator_featureToLp 𝕜 μ)).exists_hilbertBasis_pairwise_inner_eq_zero
  refine ⟨s, φ, fun i ↦ ‖J.adjoint (φ i)‖ ^ 2, fun i ↦ ?_⟩
  have h := φ.adjoint_apply_apply hφ i
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  filter_upwards
    [isKernelOperatorL2_def.1 (Φ.isKernelOperatorL2_featureToLp_comp_adjoint 𝕜 μ) (φ i),
    Lp.coeFn_smul ((‖J.adjoint (φ i)‖ ^ 2 : ℝ) : 𝕜) (φ i)] with x h₁ h₂
  simp only [hkΦ]
  rw [← h₁, ContinuousLinearMap.comp_apply, h, h₂, Pi.smul_apply, smul_eq_mul]

variable (μ) in
/-- The eigen-data of Mercer's theorem, enumerated by `ℕ`: the positive eigenvalues `a n` in
decreasing order, padded with zeros, with sum `∫ re (k x x)`; continuous eigenfunctions `e n`,
orthonormal where `a n > 0`; and the pointwise expansion of `k` on the support of `μ`. -/
private theorem exists_mercer_data :
    ∃ (a : ℕ → ℝ) (e : ℕ → C(D, 𝕜)), (∀ n, 0 ≤ a n) ∧ Antitone a ∧
      HasSum a (∫ x, RCLike.re (k x x) ∂μ) ∧
      (∀ n, 0 < a n → ∀ x, ∫ y, k x y * e n y ∂μ = a n * e n x) ∧
      (∀ n m, 0 < a n → 0 < a m →
        ∫ x, conj (e n x) * e m x ∂μ = if n = m then 1 else 0) ∧
      ∀ x ∈ μ.support, ∀ y ∈ μ.support,
        HasSum (fun n ↦ (a n : 𝕜) * e n x * conj (e n y)) (k x y) := by
  classical
  obtain ⟨s, φ, ν, hφ⟩ := hk.exists_hilbertBasis_ae_integral_mul_eq hc (μ := μ)
  obtain ⟨hν', hsum'⟩ := hk.nonneg_and_hasSum_eigenvalue_of_hilbertBasis φ hc hφ
  have hν (i : s) : 0 ≤ ν i := RCLike.ofReal_nonneg.1 (hν' i)
  obtain ⟨g, hg⟩ := exists_continuousMap_eigenfunction hc hφ
  have hsum : HasSum ν (∫ x, RCLike.re (k x x) ∂μ) := by
    have hint : Integrable (fun x ↦ k x x) μ :=
      (hc.comp (continuous_id.prodMk continuous_id)).integrable_of_compactSpace
    simpa only [RCLike.ofReal_re, integral_re hint] using
      RCLike.hasSum_re 𝕜 hsum'
  have hexp := hk.hasSumUniformlyOn_of_hilbertBasis φ hc hφ fun i hi ↦ (hg i hi).1
  obtain ⟨j, hj, ha⟩ := exists_antitone_enumeration (fun i : {i | 0 < ν i} ↦ ν i)
    (fun i ↦ i.property) fun _ ↦
      (hsum.summable.comp_injective Subtype.val_injective).tendsto_cofinite_zero.finite_setOf_le
  let a : ℕ → ℝ := Sum.elim (fun i : {i | 0 < ν i} ↦ ν i) (fun _ ↦ 0) ∘ j
  let e : ℕ → C(D, 𝕜) := Sum.elim (fun i : {i | 0 < ν i} ↦ g i) (fun _ ↦ 0) ∘ j
  have hz {i : s} (hi : i ∉ {i | 0 < ν i}) : ν i = 0 := ((hν i).eq_of_not_lt hi).symm
  have hleft {n : ℕ} (hn : 0 < a n) : ∃ i, j n = Sum.inl i ∧ a n = ν i ∧ e n = g i := by
    cases h : j n with
    | inl i => exact ⟨i, rfl, by simp [a, h], by simp [e, h]⟩
    | inr i => simp [a, h] at hn
  have hne (i : {i | 0 < ν i}) : (ν i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 i.property.ne'
  refine ⟨a, e, fun n ↦ ?_, ha, hasSum_sumElim_zero_comp_subtype j.injective hj (fun _ ↦ hz) hsum,
    fun n hn x ↦ ?_, fun n m hn hm ↦ ?_, fun x hx y hy ↦ ?_⟩
  · cases h : j n with
    | inl i => simpa [a, h] using hν i
    | inr i => simp [a, h]
  · obtain ⟨i, -, hai, hei⟩ := hleft hn
    rw [hai, hei]
    exact (hg i (hne i)).2 x
  · obtain ⟨i, hi, -, hei⟩ := hleft hn
    obtain ⟨i', hi', -, hei'⟩ := hleft hm
    have he : (i : s) = i' ↔ n = m := by
      rw [Subtype.coe_inj, ← Sum.inl.injEq (β := ℕ), ← hi, ← hi', j.injective.eq_iff]
    rw [hei, hei', ← if_congr he rfl rfl, ← orthonormal_iff_ite.1 φ.orthonormal, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hg i (hne i)).1, (hg i' (hne i')).1] with x hx hx'
    rw [hx, hx', RCLike.inner_apply']
  · refine (hasSum_sumElim_zero_comp_subtype (f := fun i ↦ (ν i : 𝕜) * g i x * conj (g i y))
      j.injective hj (fun i hi ↦ by simp [hz hi])
      (hexp.hasSum (x := (x, y)) ⟨hx, hy⟩)).congr_fun fun n ↦ ?_
    cases h : j n <;> simp [a, e, h]

end Expansion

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
  obtain ⟨a, e, ha0, ha, hsum, heig, horth, hexp⟩ := exists_mercer_data μ hk hc
  have htail (ε : ℝ) (hε : 0 < ε) := exists_forall_tail_sum_norm_mercerTerm_lt
    Measure.isClosed_support.isCompact hc (fun n ↦ RCLike.ofReal_nonneg.2 (ha0 n)) e
    (fun x hx ↦ hexp x hx x hx) hε
  let Φ : C(D, hk.KolmogorovSpace) := ⟨hk.kolmogorovFeature, hk.continuous_kolmogorovFeature hc⟩
  have hkΦ (x y : D) : k x y = ⟪Φ x, Φ y⟫_𝕜 := (hk.inner_kolmogorovFeature x y).symm
  refine ⟨a, e, (Φ.featureToLp 𝕜 μ).comp (Φ.featureToLp 𝕜 μ).adjoint, ha0, ha,
    hsum.summable, Φ.nuclearENorm_featureToLp_comp_adjoint 𝕜 μ ▸ ENNReal.ofReal_ne_top,
    ?_, heig, horth, hasSumUniformlyOn_of_forall_exists_tail_norm_sum_lt
      (fun p hp ↦ hexp p.1 hp.1 p.2 hp.2) fun ε hε ↦ (htail ε hε).imp fun _ ht s hs p hp ↦
        (norm_sum_le _ _).trans_lt (ht s hs p hp), fun ε hε ↦ ?_, hsum.tsum_eq, ?_⟩
  · simpa only [hkΦ] using Φ.isKernelOperatorL2_featureToLp_comp_adjoint 𝕜 μ
  · obtain ⟨t, ht⟩ := htail ε hε
    obtain ⟨N, hN⟩ := t.exists_nat_subset_range
    exact ⟨N, fun s hs ↦ ht s <| Finset.disjoint_left.2 fun n hn hn' ↦
      (hs n hn).not_gt (Finset.mem_range.1 (hN hn'))⟩
  · simpa only [hkΦ] using Φ.trace_featureToLp_comp_adjoint 𝕜 μ

end TauCeti
