/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Homogeneous Besov spaces

Let `φ : E → ℝ` be a smooth bump function on a finite-dimensional real inner product space of
dimension `n` and let `Pⱼ`, `j ∈ ℤ`, be the homogeneous Littlewood–Paley blocks built from it
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock`). For `s : ℝ` and `1 ≤ p ≤ ∞`, the
**homogeneous Besov space** `\dot B^s_{p,q}`, `0 ≤ q ≤ ∞`, consists of the tempered distributions
`u` whose blocks `Pⱼ u` are `Lᵖ` functions with

`‖u‖_{\dot B^s_{p,q}} = ‖(2^{js} ‖Pⱼ u‖_p)_{j ∈ ℤ}‖_{ℓ^q} < ∞`.

In contrast to the inhomogeneous space `B^s_{p,q}` of `TauCeti.BesovSpace`, every dyadic frequency
size `2^j`, down to `j → -∞`, carries its own weight, and no block collects the low frequencies.
The blocks do not see the frequency `0`: a tempered distribution whose Fourier transform vanishes
on `E \ {0}`, such as a polynomial, has no homogeneous blocks
(`TemperedDistribution.homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero`). So
for `1 ≤ q` the quantity `‖·‖_{\dot B^s_{p,q}}` is only a seminorm, and its null space is exactly
the space of distributions with spectrum at the origin
(`TauCeti.HomogeneousBesovSpace.norm_eq_zero_iff`). Two elements are inseparable, that is at
distance zero, exactly when their difference has spectrum at the origin
(`TauCeti.HomogeneousBesovSpace.inseparable_iff`), so the normed space `\dot B^s_{p,q}` of
distributions modulo those with spectrum at the origin is the separation quotient
`SeparationQuotient (TauCeti.HomogeneousBesovSpace F φ s p q)`.

The space is defined relative to the bump function `φ`, but membership is not: the homogeneous
blocks of two bump functions interact only at nearby indices
(`TemperedDistribution.exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico`), so
`u ∈ \dot B^s_{p,q}` for one bump function implies the same for every other
(`TemperedDistribution.MemHomogeneousBesov.of_bump`), and the seminorms are equivalent: a weighted
block for one bump function is at most a constant times a window sum of `2L` weighted blocks for
the other, and over `ℤ` such window sums have `ℓ^q` norm at most `2L` times that of the sequence
(`lp.exists_eq_sum_Ico_add_and_norm_le`). The bundled spaces for two bump functions are therefore
isomorphic seminormed spaces (`TauCeti.HomogeneousBesovSpace.bumpEquiv`).

The decomposition of `u ∈ \dot B^s_{p,q}` into its blocks converges up to the critical regularity
`n / p`. If `s < n / p`, or `s = n / p` and `q ≤ 1`, the two-sided partial sums
`∑_{a < j ≤ b} Pⱼ u` converge in the tempered distributions as `a → -∞` and `b → ∞`, to a
distribution `v` whose difference with `u` has spectrum at the origin
(`TemperedDistribution.MemHomogeneousBesov.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock`).
This is the reconstruction `u = ∑_{j ∈ ℤ} Pⱼ u` modulo distributions with spectrum at the origin.
The high-frequency partial sums `∑_{0 < j ≤ b} Pⱼ u` always converge, to `u` minus a low-pass
truncation of `u`. For the low frequencies Bernstein's inequality
(`TemperedDistribution.exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le`) gives

`‖Pⱼ u‖_∞ ≤ C 2^{jn/p} ‖Pⱼ u‖_p = C 2^{j(n/p - s)} (2^{js} ‖Pⱼ u‖_p)`,

which is summable over `j ≤ 0`: geometrically when `s < n / p`, since the weighted block norms are
bounded, and by the summability of the weighted block norms when `s = n / p` and `q ≤ 1`. So the
low-frequency blocks sum in `L^∞`
(`TemperedDistribution.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock_of_summable`).

## Main declarations

* `TemperedDistribution.MemHomogeneousBesov φ s p q u`: the unbundled predicate
  `u ∈ \dot B^s_{p,q}`, and its characterisation `TemperedDistribution.memHomogeneousBesov_iff`
  by `Lᵖ` blocks with weighted `ℓ^q` norms.
* `TemperedDistribution.MemHomogeneousBesov.of_isVanishingOn_fourier_sub`: membership depends on
  `u` only modulo distributions with spectrum at the origin, and
  `TemperedDistribution.memHomogeneousBesov_of_isVanishingOn_fourier`: these lie in every
  `\dot B^s_{p,q}`.
* `TemperedDistribution.memHomogeneousBesov_of_homogeneousLittlewoodPaleyBlock_eq_ite`: a
  distribution with a single homogeneous block in `Lᵖ` lies in every `\dot B^s_{p,q}`.
* `TemperedDistribution.MemHomogeneousBesov.mono`: `\dot B^s_{p,q} ⊆ \dot B^s_{p,q'}` for `q ≤ q'`.
* `TemperedDistribution.MemHomogeneousBesov.of_lt_of_lt`:
  `\dot B^{s₀}_{p,q₀} ∩ \dot B^{s₁}_{p,q₁} ⊆ \dot B^s_{p,q}` for `s₀ < s < s₁` and every `q ≠ 0`.
* `TemperedDistribution.MemHomogeneousBesov.of_bump`: membership does not depend on the bump
  function.
* `TemperedDistribution.MemHomogeneousBesov.mono_exponent`: the Bernstein embedding
  `\dot B^s_{p,q} ⊆ \dot B^{s - n (1/p - 1/r)}_{r,q}` for `p ≤ r`.
* `TemperedDistribution.MemBesov.memHomogeneousBesov`: the inclusion
  `B^s_{p,q} ⊆ \dot B^s_{p,q}` for `s > 0` and `q ≠ 0`.
* `TemperedDistribution.MemHomogeneousBesov.exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_eq`:
  the blocks are bounded functions, with norms `2^{j (n/p - s)}` times an `ℓ^q` sequence.
* `TemperedDistribution.MemHomogeneousBesov.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock`:
  the reconstruction modulo distributions with spectrum at the origin, for `s < n / p`, or
  `s = n / p` and `q ≤ 1`.
* `TauCeti.HomogeneousBesovSpace F φ s p q`: the bundled space, a complex seminormed space whose
  elements carry their tempered distribution `toDistr` (as a linear map,
  `TauCeti.HomogeneousBesovSpace.toDistrₗ`) and weighted blocks `weightedBlocks`. The
  weighted blocks form a linear isometry `TauCeti.HomogeneousBesovSpace.weightedBlocksₗᵢ` into
  `ℓ^q(ℤ, Lᵖ)`, and `TauCeti.HomogeneousBesovSpace.block` is the block `Pⱼ u` as an `Lᵖ` function.
* `TauCeti.HomogeneousBesovSpace.isVanishingOn_fourier_block`: the spectrum of the block `Pⱼ u`
  lies in the dyadic annulus `2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`.
* `TauCeti.HomogeneousBesovSpace.eNorm_eq_tsum_rpow`: for `q < ∞` the seminorm is the `ℓ^q` norm
  of the weighted block norms in `[0, ∞]`.
* `TauCeti.HomogeneousBesovSpace.tsum_eNorm_weightedBlocks`: for `q = 1` the seminorm is the sum
  of the weighted block norms.
* `TauCeti.HomogeneousBesovSpace.norm_eq_of_block_eq_zero`: an element with the single block
  `Pₘ u` has seminorm `2^{ms} ‖Pₘ u‖_p`.
* `TauCeti.HomogeneousBesovSpace.block_eq_fourierMultiplierCLM`: the blocks of an `L²` element of
  `\dot B^s_{2,q}` are its `L²` Fourier multiplier blocks.
* `TauCeti.HomogeneousBesovSpace.exists_sum_fourierMultiplierCLM_block_eq`: the blocks of an element
  of `\dot B^s_{2,q}` are reproduced by their neighbouring blocks, acting as `L²` Fourier
  multipliers.
* `TauCeti.HomogeneousBesovSpace.fourierMultiplierCLM_block_comm` and
  `TauCeti.HomogeneousBesovSpace.hasSum_fourierMultiplierCLM_block`: for `u ∈ \dot B^s_{2,q}` the
  blocks, acting as `L²` Fourier multipliers, satisfy `Pₖ Pⱼ u = Pⱼ Pₖ u` and `∑ⱼ Pⱼ Pₖ u = Pₖ u`.
* `TauCeti.HomogeneousBesovSpace.norm_eq_zero_iff` and
  `TauCeti.HomogeneousBesovSpace.inseparable_iff`: the seminorm vanishes exactly on the
  distributions with spectrum at the origin.
* `TauCeti.HomogeneousBesovSpace.inseparable_iff_forall_block_eq`: two elements are inseparable
  exactly when they have the same blocks.
* `TauCeti.HomogeneousBesovSpace.norm_le_of_forall_norm_block_le`: a bound `‖Pⱼ v‖_p ≤ C ‖Pⱼ u‖_p`
  for every block bounds the seminorm of `v` by `C ‖u‖`.
* `exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq`, in the
  `TauCeti.HomogeneousBesovSpace` namespace: a tempered distribution whose blocks are `Lᵖ`
  functions with weighted norms bounded by a sequence `b ∈ ℓ^q(ℤ)` is an element of
  `\dot B^s_{p,q}` of seminorm at most `‖b‖`.
* `exists_toDistr_eq_and_norm_eq_tsum_of_homogeneousLittlewoodPaleyBlock_eq`, in the same
  namespace: if the weighted norms of these `Lᵖ` functions are summable, the distribution is an
  element of `\dot B^s_{p,1}` whose seminorm is their sum.
* `TauCeti.HomogeneousBesovSpace.exists_lp_eq_two_rpow_smul_and_norm_le_of_le_sum_Ico`: `Lᵖ`
  functions whose weighted norms are bounded by window sums of the weighted block norms of
  `u ∈ \dot B^s_{p,q}` form, once weighted, an `ℓ^q` sequence of norm at most a constant times
  `‖u‖`.
* `TauCeti.HomogeneousBesovSpace.inclusion`: `\dot B^s_{p,q} ⊆ \dot B^s_{p,q'}` for `q ≤ q'`, of
  norm at most one.
* `TauCeti.HomogeneousBesovSpace.inclusionOfExponentLE`: the Bernstein embedding
  `\dot B^s_{p,q} ⊆ \dot B^{s - n (1/p - 1/r)}_{r,q}` for `p ≤ r`, as a continuous linear map,
  bounded uniformly in `s` and `q`
  (`TauCeti.HomogeneousBesovSpace.exists_norm_inclusionOfExponentLE_le`).
* `TauCeti.HomogeneousBesovSpace.bumpEquiv`: the homogeneous Besov spaces built from two bump
  functions are isomorphic seminormed spaces, through the identity on tempered distributions.
* `TauCeti.two_rpow_mul_norm_sum_Ico_add_le`: the weighted estimate
  `2^{js} ‖∑_{-L ≤ i < L} g_{j + i}‖ ≤ max C 0 2^{|s| L} ∑_{-L ≤ i < L} 2^{(j + i)s} ‖x_{j + i}‖`
  over `ℤ` when `‖gⱼ‖ ≤ C ‖xⱼ‖`, by which a block of one bump function is controlled by the
  nearby blocks of another.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2
  (Definition 2.15 of `\dot B^s_{p,r}` and the convergence of the homogeneous decomposition below
  the critical regularity).
* H. Triebel, *Theory of Function Spaces*, Chapter 5 (homogeneous spaces as distributions modulo
  polynomials).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution Filter Topology
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Weighted window sums over `ℤ`.** If `‖gⱼ‖ ≤ C ‖xⱼ‖` for every `j : ℤ`, then
`2^{js} ‖∑_{-L ≤ i < L} g_{j + i}‖ ≤ max C 0 2^{|s| L} ∑_{-L ≤ i < L} 2^{(j + i)s} ‖x_{j + i}‖`.
This is the `ℤ`-indexed form of `TauCeti.two_rpow_mul_norm_sum_Ico_le`, with the window written as
the shifts `j + i` of its centre. -/
theorem TauCeti.two_rpow_mul_norm_sum_Ico_add_le {G H : Type*} [SeminormedAddCommGroup G]
    [SeminormedAddCommGroup H] (s : ℝ) {C : ℝ} {g : ℤ → G} {x : ℤ → H}
    (hg : ∀ j, ‖g j‖ ≤ C * ‖x j‖) (j : ℤ) (L : ℕ) :
    (2 : ℝ) ^ (s * j) * ‖∑ i ∈ Finset.Ico (-(L : ℤ)) L, g (j + i)‖ ≤
      max C 0 * 2 ^ (|s| * L) *
        ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖x (j + i)‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  have hji : |(j : ℝ) - ((j + i : ℤ) : ℝ)| ≤ L := by
    push_cast
    rw [sub_add_cancel_left, abs_neg]
    exact abs_le.2 ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2.le⟩
  calc 2 ^ (s * j) * ‖g (j + i)‖
      ≤ 2 ^ (|s| * L) * 2 ^ (s * (j + i : ℤ)) * (max C 0 * ‖x (j + i)‖) := by
        gcongr
        · exact Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s hji
        · exact (hg (j + i)).trans (by gcongr; exact le_max_left C 0)
    _ = _ := by ring

namespace TemperedDistribution

section MemHomogeneousBesov

variable (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A tempered distribution `u` lies in the **homogeneous Besov space** `\dot B^s_{p,q}` built from
the Littlewood–Paley partition of `φ` if its weighted homogeneous blocks `2^{js} Pⱼ u`, `j ∈ ℤ`,
are `Lᵖ` functions forming an `ℓ^q` sequence. See `TemperedDistribution.memHomogeneousBesov_iff` for
the formulation with the unweighted blocks. -/
def MemHomogeneousBesov (u : 𝓢'(E, F)) : Prop :=
  ∃ v : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
    ∀ j : ℤ, (v j : 𝓢'(E, F)) =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homogeneousLittlewoodPaleyBlock F φ j u

variable {φ s p q}

/-- `u ∈ \dot B^s_{p,q}` exactly when every homogeneous block `Pⱼ u` is an `Lᵖ` function `fⱼ` and
the sequence `2^{js} ‖fⱼ‖_p`, `j ∈ ℤ`, lies in `ℓ^q`. -/
theorem memHomogeneousBesov_iff {u : 𝓢'(E, F)} :
    u.MemHomogeneousBesov φ s p q ↔ ∃ f : ℤ → Lp F p (volume : Measure E),
      (∀ j, homogeneousLittlewoodPaleyBlock F φ j u = f j) ∧
        Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • v j, fun j ↦ ?_,
      (lp.memℓp v).norm.mono fun j ↦ le_of_eq ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hv,
        inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]
    · rw [Real.norm_of_nonneg (by positivity), norm_smul, norm_inv,
        Complex.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨f, hf, hmem⟩
    refine ⟨⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j, hmem.mono fun j ↦ le_of_eq ?_⟩,
      fun j ↦ ?_⟩
    · rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    · -- The `j`-th entry of the anonymous `lp` element is `2^{js} • f j` by definition: `lp`
      -- coerces through `Subtype.val` and has no lemma evaluating an anonymous constructor.
      rw [hf j]
      exact Lp.toTemperedDistribution_smul _ (f j)

/-- If the homogeneous blocks `Pⱼ u` are the `Lᵖ` functions `fⱼ`, then `u ∈ \dot B^s_{p,q}` exactly
when the sequence `2^{js} ‖fⱼ‖_p` lies in `ℓ^q`. -/
theorem memHomogeneousBesov_iff_memℓp {u : 𝓢'(E, F)} {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = f j) :
    u.MemHomogeneousBesov φ s p q ↔ Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) q := by
  refine ⟨fun hu ↦ ?_, fun h ↦ memHomogeneousBesov_iff.2 ⟨f, hf, h⟩⟩
  obtain ⟨g, hg, hmem⟩ := memHomogeneousBesov_iff.1 hu
  -- An `Lᵖ` function is determined by its tempered distribution, so `g = f`.
  have hgf : g = f := funext fun j ↦ Lp.toTemperedDistribution_injective <| by
    simp only [← hg, hf]
  rwa [hgf] at hmem

/-- **A single homogeneous block.** If every homogeneous block `Pₖ u` other than `Pₘ u` vanishes and
`Pₘ u` is an `Lᵖ` function, then `u ∈ \dot B^s_{p,q}` for every `s` and `q`. -/
theorem memHomogeneousBesov_of_homogeneousLittlewoodPaleyBlock_eq_ite {u : 𝓢'(E, F)} {m : ℤ}
    {f : Lp F p (volume : Measure E)}
    (hu : ∀ k, homogeneousLittlewoodPaleyBlock F φ k u = if k = m then (f : 𝓢'(E, F)) else 0) :
    u.MemHomogeneousBesov φ s p q := by
  refine memHomogeneousBesov_iff.2 ⟨fun k ↦ if k = m then f else 0, fun k ↦ ?_, ?_⟩
  · rw [hu k]
    by_cases hk : k = m <;> simp [hk]
  · refine (memℓp_zero ((Set.finite_singleton m).subset fun k hk ↦ ?_)).of_exponent_ge bot_le
    by_contra hkm
    exact hk (by simp [Set.mem_singleton_iff.not.1 hkm])

theorem MemHomogeneousBesov.zero : (0 : 𝓢'(E, F)).MemHomogeneousBesov φ s p q :=
  ⟨0, fun j ↦ by simp⟩

theorem MemHomogeneousBesov.add {u v : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (hv : v.MemHomogeneousBesov φ s p q) : (u + v).MemHomogeneousBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a + b, fun j ↦ ?_⟩
  rw [FunLike.coe_add, Pi.add_apply, Lp.toTemperedDistribution_add, ha, hb, map_add, smul_add]

theorem MemHomogeneousBesov.smul {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q) (c : ℂ) :
    (c • u).MemHomogeneousBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  refine ⟨c • a, fun j ↦ ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, ha, map_smul, smul_comm]

theorem MemHomogeneousBesov.neg {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q) :
    (-u).MemHomogeneousBesov φ s p q := by
  simpa using hu.smul (-1)

theorem MemHomogeneousBesov.sub {u v : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (hv : v.MemHomogeneousBesov φ s p q) : (u - v).MemHomogeneousBesov φ s p q := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- **Monotonicity in the fine index.** `\dot B^s_{p,q} ⊆ \dot B^s_{p,q'}` for `q ≤ q'`. Unlike the
inhomogeneous scale, the homogeneous scale is not monotone in `s`: lowering `s` increases the
weights of the low-frequency blocks. -/
theorem MemHomogeneousBesov.mono {u : 𝓢'(E, F)} {q' : ℝ≥0∞} (hu : u.MemHomogeneousBesov φ s p q)
    (hq : q ≤ q') : u.MemHomogeneousBesov φ s p q' := by
  obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 hu
  exact memHomogeneousBesov_iff.2 ⟨f, hf, hmem.of_exponent_ge hq⟩

/-- **Membership at an intermediate regularity.** If `u ∈ \dot B^{s₀}_{p,q₀}` and
`u ∈ \dot B^{s₁}_{p,q₁}` with `s₀ < s < s₁`, then `u ∈ \dot B^s_{p,q}` for every `q ≠ 0`. The
weighted blocks `2^{js} ‖Pⱼ u‖_p` are those of order `s₀` damped by `2^{j(s - s₀)}`, which decays
geometrically as `j → -∞`, and those of order `s₁` damped by `2^{-j(s₁ - s)}`, which decays
geometrically as `j → ∞`. -/
theorem MemHomogeneousBesov.of_lt_of_lt {u : 𝓢'(E, F)} {s₀ s₁ : ℝ} {q₀ q₁ : ℝ≥0∞}
    (h₀ : u.MemHomogeneousBesov φ s₀ p q₀) (h₁ : u.MemHomogeneousBesov φ s₁ p q₁) (hs₀ : s₀ < s)
    (hs₁ : s < s₁) (hq : q ≠ 0) : u.MemHomogeneousBesov φ s p q := by
  obtain ⟨f, hf, hm₀⟩ := memHomogeneousBesov_iff.1 h₀
  obtain ⟨K₀, hK₀⟩ := memℓp_infty_iff.1 (hm₀.of_exponent_ge le_top)
  obtain ⟨K₁, hK₁⟩ := memℓp_infty_iff.1 (((memHomogeneousBesov_iff_memℓp hf).1 h₁).of_exponent_ge
    le_top)
  set ε := min (s - s₀) (s₁ - s)
  have hε : 0 < ε := lt_min (sub_pos.2 hs₀) (sub_pos.2 hs₁)
  refine (memHomogeneousBesov_iff_memℓp hf).2 (Memℓp.of_norm_le_geometric_natAbs (C := max K₀ K₁)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hε))
    (fun j ↦ ?_) hq)
  -- The geometric factor is `(2^{-ε})^{|j|} = 2^{-ε |j|}`.
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_natAbs, Int.cast_abs,
    Real.norm_of_nonneg (by positivity)]
  -- Write `2^{js} ‖fⱼ‖ = 2^{j(s - t)} 2^{jt} ‖fⱼ‖`, with `t = s₁` for `j ≥ 0` and `t = s₀` for
  -- `j < 0`.
  have key (t : ℝ) (ht : (s - t) * j ≤ -ε * |(j : ℝ)|)
      (hK : ‖(2 : ℝ) ^ (t * j) * ‖f j‖‖ ≤ max K₀ K₁) :
      (2 : ℝ) ^ (s * j) * ‖f j‖ ≤ max K₀ K₁ * 2 ^ (-ε * |(j : ℝ)|) := by
    calc (2 : ℝ) ^ (s * j) * ‖f j‖ = 2 ^ ((s - t) * j) * (2 ^ (t * j) * ‖f j‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]
          ring_nf
      _ ≤ 2 ^ (-ε * |(j : ℝ)|) * max K₀ K₁ :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two ht)
            ((Real.le_norm_self _).trans hK) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  rcases le_or_gt 0 j with hj | hj
  · refine key s₁ ?_ ((hK₁ ⟨j, rfl⟩).trans (le_max_right K₀ K₁))
    rw [abs_of_nonneg (Int.cast_nonneg_iff.2 hj)]
    nlinarith [min_le_right (s - s₀) (s₁ - s), (Int.cast_nonneg_iff.2 hj : (0 : ℝ) ≤ j)]
  · refine key s₀ ?_ ((hK₀ ⟨j, rfl⟩).trans (le_max_left K₀ K₁))
    rw [abs_of_neg (Int.cast_lt_zero.2 hj)]
    nlinarith [min_le_left (s - s₀) (s₁ - s), (Int.cast_lt_zero.2 hj : (j : ℝ) < 0)]

/-- **Membership modulo spectrum at the origin.** If `u ∈ \dot B^s_{p,q}` and the Fourier transform
of `u - v` vanishes on `E \ {0}`, as when `u - v` is a polynomial, then `v ∈ \dot B^s_{p,q}`: the
two have the same homogeneous blocks. -/
theorem MemHomogeneousBesov.of_isVanishingOn_fourier_sub {u v : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q) (h : IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ) :
    v.MemHomogeneousBesov φ s p q := by
  obtain ⟨a, ha⟩ := hu
  refine ⟨a, fun j ↦ ?_⟩
  rw [ha, homogeneousLittlewoodPaleyBlock_eq_of_isVanishingOn_fourier_sub φ h]

/-- **Distributions with spectrum at the origin lie in every homogeneous Besov space.** If the
Fourier transform of `u` vanishes on `E \ {0}`, as for a polynomial, then `u ∈ \dot B^s_{p,q}` for
every `s`, `p` and `q`. -/
theorem memHomogeneousBesov_of_isVanishingOn_fourier {u : 𝓢'(E, F)}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) {0}ᶜ) : u.MemHomogeneousBesov φ s p q :=
  ⟨0, fun j ↦ by
    rw [homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ hu, smul_zero]
    simp⟩

/-- **The Bernstein embedding.** For `p ≤ r`, `\dot B^s_{p,q} ⊆ \dot B^{s - n (1/p - 1/r)}_{r,q}`,
where `n` is the dimension of `E` and `1/∞ = 0`: raising the integrability exponent of the blocks
from `p` to `r` costs exactly `n (1/p - 1/r)` orders of smoothness, at every frequency. -/
theorem MemHomogeneousBesov.mono_exponent {u : 𝓢'(E, F)} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hu : u.MemHomogeneousBesov φ s p q) (hpr : p ≤ r) :
    u.MemHomogeneousBesov φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q := by
  obtain ⟨C, _, hB⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le φ hpr
  set a : ℝ := Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)
  obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 hu
  choose g hg hgf using fun j ↦ hB j u (f j) (hf j)
  refine memHomogeneousBesov_iff.2 ⟨g, hg, (hmem.const_mul C).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ ((s - a) * j) * ‖g j‖
      ≤ 2 ^ ((s - a) * j) * (C * 2 ^ (a * j) * ‖f j‖) := by gcongr; exact hgf j
    _ = C * (2 ^ (s * j) * ‖f j‖) := by
        rw [← Real.rpow_sub_mul_mul_rpow_mul two_pos s a j]
        ring

/-- **Inhomogeneous Besov spaces of positive order are homogeneous Besov spaces.** For `s > 0` and
`q ≠ 0`, `B^s_{p,q} ⊆ \dot B^s_{p,q}`. The blocks `Pⱼ`, `j ≥ 1`, are the inhomogeneous blocks
`Δⱼ`, and the blocks `Pⱼ`, `j ≤ 0`, of `u` are blocks of the `Lᵖ` function `∑_{k ≤ N} Δₖ u`, so
they are bounded in `Lᵖ` and their weights `2^{js}` decay geometrically as `j → -∞`. -/
theorem MemBesov.memHomogeneousBesov {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) (hs : 0 < s)
    (hq : q ≠ 0) : u.MemHomogeneousBesov φ s p q := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  obtain ⟨B, G, hG⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_nonpos hf
  -- The blocks of `u`: inhomogeneous blocks for `j ≥ 1`, the bounded `G j` for `j ≤ 0`.
  refine memHomogeneousBesov_iff.2 ⟨fun j ↦ if 1 ≤ j then f j.toNat else G j, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · rw [← hf, ← homogeneousLittlewoodPaleyBlock_natCast φ (by omega), Int.toNat_of_nonneg
        (by omega)]
    · exact (hG j (by omega)).1
  -- Dominate the weighted blocks by the reindexed inhomogeneous ones plus a geometric tail.
  have h₁ : Memℓp ({j : ℤ | 1 ≤ j}.indicator
      ((fun k : ℕ ↦ (2 : ℝ) ^ (s * k) * ‖f k‖) ∘ Int.toNat)) q :=
    hmem.indicator_comp fun a ha b hb h ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb
      omega
  have hr : (0 : ℝ) ≤ 2 ^ (-s) := by positivity
  have hr1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs)
  have h₂ : Memℓp ({j : ℤ | j ≤ 0}.indicator
      ((fun i : ℕ ↦ B * ((2 : ℝ) ^ (-s)) ^ i) ∘ fun j ↦ (-j).toNat)) q :=
    (Memℓp.of_norm_le_geometric hr1 (C := |B|) (fun i ↦ by
      rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg hr]) hq).indicator_comp
      fun a ha b hb h ↦ by
      simp only [Set.mem_ofPred_eq] at ha hb h
      omega
  refine (h₁.add h₂).mono fun j ↦ ?_
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  split_ifs with hj hj' hj'
  · omega
  · have hcast : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast, add_zero]
  · rw [zero_add]
    -- For `j ≤ 0`, `2^{js} = (2^{-s})^{-j}`.
    have hpow : (2 : ℝ) ^ (s * j) = ((2 : ℝ) ^ (-s)) ^ (-j).toNat := by
      have hcast : (((-j).toNat : ℕ) : ℝ) = -j := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, hcast]
      ring_nf
    rw [hpow, mul_comm B]
    gcongr
    exact (hG j hj').2
  · omega

/-- **Operators localised in frequency act on weighted `Lᵖ` blocks.** Let `Tⱼ`, `j ∈ ℤ`, be
operators on tempered distributions that only see the blocks `Pₖ`, `j - L ≤ k < j + L`, of their
argument, and that are bounded on `Lᵖ` with norm at most `C 2^{jt}`. If the blocks `Pₖ u` are `Lᵖ`
functions `fₖ`, then the `Tⱼ u` are `Lᵖ` functions `f'ⱼ`, with
`2^{j(s-t)} ‖f'ⱼ‖_p ≤ max C 0 * 2^{|s| L} ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. -/
theorem exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico (φ : ContDiffBump (0 : E)) (s : ℝ)
    {t C : ℝ} {L : ℕ} {T : ℤ → 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)}
    (hL : ∀ (j : ℤ) (u : 𝓢'(E, F)), T j u =
      ∑ k ∈ Finset.Ico (j - L) (j + L), T j (homogeneousLittlewoodPaleyBlock F φ k u))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hC : ∀ (j : ℤ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E), T j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * 2 ^ (t * j) * ‖f‖)
    {u : 𝓢'(E, F)} (f : ℤ → Lp F p (volume : Measure E))
    (hf : ∀ k, homogeneousLittlewoodPaleyBlock F φ k u = f k) :
    ∃ f' : ℤ → Lp F p (volume : Measure E), (∀ j, T j u = f' j) ∧
      ∀ j : ℤ, 2 ^ ((s - t) * j) * ‖f' j‖ ≤ max C 0 * 2 ^ (|s| * L) *
        ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  choose g hg hgC using fun j k ↦ hC j (f k)
  refine ⟨fun j ↦ ∑ i ∈ Finset.Ico (-(L : ℤ)) L, g j (j + i), fun j ↦ ?_, fun j ↦ ?_⟩
  · have hI : Finset.Ico (j - L) (j + L) = Finset.Ico (-(L : ℤ) + j) (L + j) := by
      congr 1 <;> ring
    rw [hL j u, hI, ← Finset.sum_Ico_add]
    simp_rw [hf, hg]
    exact (map_sum (Lp.toTemperedDistributionCLM F volume p) _ _).symm
  · -- Move the factor `2^{-jt}` onto the pieces, which are then bounded uniformly.
    set c : ℂ := (((2 : ℝ) ^ (-(t * j)) : ℝ) : ℂ)
    have hc : ‖c‖ = 2 ^ (-(t * j)) := Complex.norm_of_nonneg (by positivity)
    have hbound (k : ℤ) : ‖c • g j k‖ ≤ C * ‖f k‖ := by
      rw [norm_smul, hc]
      calc _ ≤ 2 ^ (-(t * j)) * (C * 2 ^ (t * j) * ‖f k‖) := by gcongr; exact hgC j k
        _ = 2 ^ (-(t * j)) * 2 ^ (t * j) * (C * ‖f k‖) := by ring
        _ = C * ‖f k‖ := by
          rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    refine le_of_eq_of_le ?_ (TauCeti.two_rpow_mul_norm_sum_Ico_add_le s hbound j L)
    rw [← Finset.smul_sum, norm_smul, hc, ← mul_assoc, ← Real.rpow_add two_pos,
      show (s - t) * (j : ℝ) = s * j + -(t * j) by ring]

/-- **The blocks of another bump function.** If the homogeneous blocks `Pₖ u` built from `φ` are
`Lᵖ` functions `fₖ`, then the homogeneous blocks `P'ⱼ u` built from `φ'` are `Lᵖ` functions `f'ⱼ`,
with `2^{js} ‖f'ⱼ‖_p ≤ K ∑_{-L ≤ i < L} 2^{(j + i)s} ‖f_{j + i}‖_p`. The constants `K` and `L`
depend only on `F`, `φ`, `φ'` and `s`. -/
private theorem exists_homogeneousLittlewoodPaleyBlock_eq_and_le (φ φ' : ContDiffBump (0 : E))
    (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
      (f : ℤ → Lp F p (volume : Measure E)), (∀ k, homogeneousLittlewoodPaleyBlock F φ k u = f k) →
      ∃ f' : ℤ → Lp F p (volume : Measure E),
        (∀ j, homogeneousLittlewoodPaleyBlock F φ' j u = f' j) ∧
        ∀ j : ℤ, 2 ^ (s * j) * ‖f' j‖ ≤
          K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖f (j + i)‖ := by
  obtain ⟨L, hL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ'
  obtain ⟨C, hC⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ'
  refine ⟨max C 0 * 2 ^ (|s| * L), L, by positivity, fun f hf ↦ ?_⟩
  simpa only [sub_zero] using exists_eq_and_two_rpow_mul_norm_le_of_eq_sum_Ico φ s (t := 0) hL
    (fun j f ↦ by simpa only [zero_mul, Real.rpow_zero, mul_one] using hC j f) f hf

/-- **Independence of the bump function.** A tempered distribution in the homogeneous Besov
space `\dot B^s_{p,q}` built from the Littlewood–Paley partition of `φ` lies in the homogeneous
Besov space `\dot B^s_{p,q}` built from any other bump function `φ'`. -/
theorem MemHomogeneousBesov.of_bump {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q)
    (φ' : ContDiffBump (0 : E)) : u.MemHomogeneousBesov φ' s p q := by
  obtain ⟨f, hf, hmem⟩ := memHomogeneousBesov_iff.1 hu
  obtain ⟨K, L, _, hKL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  obtain ⟨f', hf', hle⟩ := hKL f hf
  -- The window sums of an `ℓ^q` sequence over `ℤ` are a finite sum of its shifts.
  have hwin : Memℓp (fun j : ℤ ↦ ∑ i ∈ Finset.Ico (-(L : ℤ)) L,
      (2 : ℝ) ^ (s * (j + i : ℤ)) * ‖f (j + i)‖) q := by
    have h := Memℓp.finsetSum (Finset.Ico (-(L : ℤ)) L) fun i _ ↦
      hmem.comp_injective (add_left_injective i)
    simpa only [Finset.sum_apply, Function.comp_def] using h
  refine memHomogeneousBesov_iff.2 ⟨f', hf', (hwin.const_mul K).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle j

/-- **The blocks of a homogeneous Besov distribution are bounded functions.** By the Bernstein
embedding the homogeneous blocks `Pⱼ u` of `u ∈ \dot B^s_{p,q}` are bounded functions `g j` with
`‖g j‖_∞ = 2^{j (n/p - s)} b j`, where `b ∈ ℓ^q(ℤ)` depends on `u`, `n` is the dimension of `E` and
`1/∞ = 0`. -/
theorem MemHomogeneousBesov.exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_eq {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q) :
    ∃ b : ℤ → ℝ, Memℓp b q ∧ ∃ g : ℤ → Lp F ∞ (volume : Measure E),
      (∀ j, homogeneousLittlewoodPaleyBlock F φ j u = g j) ∧
        ∀ j : ℤ, ‖g j‖ = 2 ^ ((Module.finrank ℝ E * p.toReal⁻¹ - s) * j) * b j := by
  obtain ⟨g, hg, hmem⟩ := memHomogeneousBesov_iff.1 (hu.mono_exponent (le_top : p ≤ ∞))
  refine ⟨_, hmem, g, hg, fun j ↦ ?_⟩
  rw [ENNReal.toReal_top, inv_zero, sub_zero, ← mul_assoc, ← Real.rpow_add two_pos,
    ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, Real.rpow_zero, one_mul]

/-- **Reconstruction modulo spectrum at the origin, below the critical regularity.** Let
`u ∈ \dot B^s_{p,q}` with `s < n / p`, or `s = n / p` and `q ≤ 1`, where `n` is the dimension of `E`
and `1/∞ = 0`. Then the two-sided partial sums `∑_{a < j ≤ b} Pⱼ u` of the homogeneous blocks
converge in the tempered distributions, as `a → -∞` and `b → ∞`, to a distribution `v` such that
the Fourier transform of `u - v` vanishes on `E \ {0}`: `u` is the sum of its blocks modulo a
distribution with spectrum at the origin. -/
theorem MemHomogeneousBesov.exists_tendsto_sum_homogeneousLittlewoodPaleyBlock {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q)
    (hs : s < Module.finrank ℝ E * p.toReal⁻¹ ∨ (s = Module.finrank ℝ E * p.toReal⁻¹ ∧ q ≤ 1)) :
    ∃ v : 𝓢'(E, F), Tendsto (fun ab : ℤ × ℤ ↦
        ∑ j ∈ Finset.Ioc ab.1 ab.2, homogeneousLittlewoodPaleyBlock F φ j u)
          (atBot ×ˢ atTop) (𝓝 v) ∧ IsVanishingOn (𝓕 (u - v) : 𝓢'(E, F)) {0}ᶜ := by
  obtain ⟨b, hb, g, hg, hgb⟩ := hu.exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_eq
  -- The bounded blocks of nonpositive index are summable in `L^∞`.
  exact exists_tendsto_sum_homogeneousLittlewoodPaleyBlock_of_summable φ (fun k ↦ hg (-k))
    ((hb.summable_two_rpow_mul_neg hs).congr fun k ↦ (hgb (-k)).symm)

end MemHomogeneousBesov

end TemperedDistribution

namespace TauCeti

open TemperedDistribution

variable (F) in
/-- The **homogeneous Besov space** `\dot B^s_{p,q}` built from the Littlewood–Paley partition of
the bump function `φ`: the tempered distributions `u` whose weighted homogeneous blocks
`2^{js} Pⱼ u`, `j ∈ ℤ`, are `Lᵖ` functions forming an `ℓ^q` sequence. An element stores both `u`
and this sequence. The distribution `u` determines the sequence, while the sequence determines `u`
only modulo distributions with spectrum at the origin
(`TauCeti.HomogeneousBesovSpace.weightedBlocks_eq_zero_iff`). For `1 ≤ q` it is a seminormed space
with `‖u‖ = ‖(2^{js} ‖Pⱼ u‖_p)ⱼ‖_{ℓ^q}`, whose null space is formed by the distributions with
spectrum at the origin (`TauCeti.HomogeneousBesovSpace.norm_eq_zero_iff`). -/
structure HomogeneousBesovSpace (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The weighted homogeneous Littlewood–Paley blocks `(2^{js} Pⱼ u)_{j ∈ ℤ}`, an `ℓ^q` sequence
  of `Lᵖ` functions. -/
  weightedBlocks : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q
  /-- The `j`-th weighted block is the `j`-th homogeneous block of `toDistr`, multiplied by
  `2^{js}`. -/
  coe_weightedBlocks_apply : ∀ j : ℤ, (weightedBlocks j : 𝓢'(E, F)) =
    (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • homogeneousLittlewoodPaleyBlock F φ j toDistr

namespace HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The tempered distribution of an element of `\dot B^s_{p,q}` lies in `\dot B^s_{p,q}`. -/
theorem memHomogeneousBesov_toDistr (u : HomogeneousBesovSpace F φ s p q) :
    u.toDistr.MemHomogeneousBesov φ s p q :=
  ⟨u.weightedBlocks, u.coe_weightedBlocks_apply⟩

/-- An element of a homogeneous Besov space is determined by its tempered distribution. -/
@[ext]
theorem ext {u v : HomogeneousBesovSpace F φ s p q} (h : u.toDistr = v.toDistr) : u = v := by
  obtain ⟨u, a, ha⟩ := u
  obtain ⟨v, b, hb⟩ := v
  obtain rfl : u = v := h
  obtain rfl : a = b := lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective <| by
    simp only [ha, hb]
  rfl

instance : Zero (HomogeneousBesovSpace F φ s p q) where
  zero := ⟨0, 0, fun j ↦ by simp⟩

instance : Add (HomogeneousBesovSpace F φ s p q) where
  add u v := ⟨u.toDistr + v.toDistr, u.weightedBlocks + v.weightedBlocks, fun j ↦ by
    simp [smul_add, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : Neg (HomogeneousBesovSpace F φ s p q) where
  neg u := ⟨-u.toDistr, -u.weightedBlocks, fun j ↦ by
    simp [← u.coe_weightedBlocks_apply]⟩

instance : Sub (HomogeneousBesovSpace F φ s p q) where
  sub u v := ⟨u.toDistr - v.toDistr, u.weightedBlocks - v.weightedBlocks, fun j ↦ by
    simp [smul_sub, ← u.coe_weightedBlocks_apply, ← v.coe_weightedBlocks_apply]⟩

instance : SMul ℂ (HomogeneousBesovSpace F φ s p q) where
  smul c u := ⟨c • u.toDistr, c • u.weightedBlocks, fun j ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply,
      map_smul, smul_comm]⟩

instance : SMul ℕ (HomogeneousBesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

instance : SMul ℤ (HomogeneousBesovSpace F φ s p q) where
  smul n u := (n : ℂ) • u

@[simp]
theorem toDistr_zero : (0 : HomogeneousBesovSpace F φ s p q).toDistr = 0 := (rfl)

@[simp]
theorem weightedBlocks_zero : (0 : HomogeneousBesovSpace F φ s p q).weightedBlocks = 0 := (rfl)

@[simp]
theorem toDistr_add (u v : HomogeneousBesovSpace F φ s p q) :
    (u + v).toDistr = u.toDistr + v.toDistr := (rfl)

@[simp]
theorem weightedBlocks_add (u v : HomogeneousBesovSpace F φ s p q) :
    (u + v).weightedBlocks = u.weightedBlocks + v.weightedBlocks := (rfl)

@[simp]
theorem toDistr_neg (u : HomogeneousBesovSpace F φ s p q) : (-u).toDistr = -u.toDistr := (rfl)

@[simp]
theorem weightedBlocks_neg (u : HomogeneousBesovSpace F φ s p q) :
    (-u).weightedBlocks = -u.weightedBlocks := (rfl)

@[simp]
theorem toDistr_sub (u v : HomogeneousBesovSpace F φ s p q) :
    (u - v).toDistr = u.toDistr - v.toDistr := (rfl)

@[simp]
theorem weightedBlocks_sub (u v : HomogeneousBesovSpace F φ s p q) :
    (u - v).weightedBlocks = u.weightedBlocks - v.weightedBlocks := (rfl)

@[simp]
theorem toDistr_smul (c : ℂ) (u : HomogeneousBesovSpace F φ s p q) :
    (c • u).toDistr = c • u.toDistr := (rfl)

@[simp]
theorem weightedBlocks_smul (c : ℂ) (u : HomogeneousBesovSpace F φ s p q) :
    (c • u).weightedBlocks = c • u.weightedBlocks := (rfl)

@[simp]
theorem toDistr_nsmul (n : ℕ) (u : HomogeneousBesovSpace F φ s p q) :
    (n • u).toDistr = n • u.toDistr :=
  Nat.cast_smul_eq_nsmul ℂ n u.toDistr

@[simp]
theorem toDistr_zsmul (n : ℤ) (u : HomogeneousBesovSpace F φ s p q) :
    (n • u).toDistr = n • u.toDistr :=
  Int.cast_smul_eq_zsmul ℂ n u.toDistr

instance : AddCommGroup (HomogeneousBesovSpace F φ s p q) :=
  fast_instance% Function.Injective.addCommGroup toDistr (fun _ _ ↦ ext) toDistr_zero
    toDistr_add toDistr_neg toDistr_sub (fun u n ↦ toDistr_nsmul n u) fun u n ↦ toDistr_zsmul n u

instance : Module ℂ (HomogeneousBesovSpace F φ s p q) :=
  fast_instance% Function.Injective.module ℂ
    (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : HomogeneousBesovSpace F φ s p q →+ 𝓢'(E, F))
    (fun _ _ ↦ ext) toDistr_smul

variable (F φ s p q) in
/-- The inclusion `\dot B^s_{p,q} → 𝓢'` of a homogeneous Besov space in the tempered
distributions, as a linear map. -/
def toDistrₗ : HomogeneousBesovSpace F φ s p q →ₗ[ℂ] 𝓢'(E, F) where
  toFun := toDistr
  map_add' := toDistr_add
  map_smul' := toDistr_smul

@[simp]
theorem toDistrₗ_apply (u : HomogeneousBesovSpace F φ s p q) :
    toDistrₗ F φ s p q u = u.toDistr := (rfl)

theorem toDistrₗ_injective : Function.Injective (toDistrₗ F φ s p q) := fun _ _ ↦ ext

variable (F φ s p q) in
/-- The weighted homogeneous blocks `u ↦ (2^{js} Pⱼ u)_{j ∈ ℤ}`, as a linear map into
`ℓ^q(ℤ, Lᵖ)`. -/
def weightedBlocksₗ :
    HomogeneousBesovSpace F φ s p q →ₗ[ℂ] lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q where
  toFun := weightedBlocks
  map_add' := weightedBlocks_add
  map_smul' := weightedBlocks_smul

@[simp]
theorem weightedBlocksₗ_apply (u : HomogeneousBesovSpace F φ s p q) :
    weightedBlocksₗ F φ s p q u = u.weightedBlocks := (rfl)

/-- The homogeneous block `Pⱼ u` of an element of a homogeneous Besov space, as an `Lᵖ`
function. -/
def block (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) : Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)⁻¹ • u.weightedBlocks j

/-- The `Lᵖ` function `u.block j` is the homogeneous block `Pⱼ u`. -/
@[simp]
theorem coe_block (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u.block j : 𝓢'(E, F)) = homogeneousLittlewoodPaleyBlock F φ j u.toDistr := by
  rw [block, Lp.toTemperedDistribution_smul, coe_weightedBlocks_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The spectrum of the block `Pⱼ u` lies in the dyadic annulus
`2^{j-1} φ.rIn ≤ ‖ξ‖ ≤ 2^j φ.rOut`, written as a difference of two balls. -/
theorem isVanishingOn_fourier_block (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    IsVanishingOn (𝓕 (u.block j : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut) \ Metric.ball 0 (2 ^ (j - 1) * φ.rIn))ᶜ := by
  rw [coe_block, Set.compl_sdiff]
  exact isVanishingOn_fourier_homogeneousLittlewoodPaleyBlock φ j _

theorem weightedBlocks_apply (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    u.weightedBlocks j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • u.block j := by
  rw [block, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (by positivity))]

theorem norm_weightedBlocks_apply (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    ‖u.weightedBlocks j‖ = 2 ^ (s * j) * ‖u.block j‖ := by
  rw [weightedBlocks_apply, norm_smul, Complex.norm_of_nonneg (by positivity)]

/-- The weighted block norm `2^{js} ‖Pⱼ u‖_p` is the extended norm of the `j`-th weighted block. -/
theorem ofReal_mul_eNorm_block (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖u.block j‖ₑ = ‖u.weightedBlocks j‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    norm_weightedBlocks_apply, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_two, mul_comm s]

@[simp]
theorem block_zero (j : ℤ) : (0 : HomogeneousBesovSpace F φ s p q).block j = 0 := by
  simp [block]

@[simp]
theorem block_add (u v : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u + v).block j = u.block j + v.block j := by
  simp [block, smul_add]

@[simp]
theorem block_neg (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) : (-u).block j = -u.block j := by
  simp [block]

@[simp]
theorem block_sub (u v : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (u - v).block j = u.block j - v.block j := by
  simp [block, smul_sub]

@[simp]
theorem block_smul (c : ℂ) (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (c • u).block j = c • u.block j := by
  rw [block, block, weightedBlocks_smul, FunLike.coe_smul, Pi.smul_apply, smul_comm]

/-- Elements of two homogeneous Besov spaces with the same tempered distribution and the same
integrability exponent have the same blocks. -/
theorem block_eq_of_toDistr_eq {s' : ℝ} {q' : ℝ≥0∞} {u : HomogeneousBesovSpace F φ s p q}
    {v : HomogeneousBesovSpace F φ s' p q'} (h : u.toDistr = v.toDistr) (j : ℤ) :
    u.block j = v.block j :=
  Lp.toTemperedDistribution_injective <| by simp only [coe_block, h]

/-- A tempered distribution in `\dot B^s_{p,q}`, as an element of the bundled homogeneous Besov
space. -/
def _root_.TemperedDistribution.MemHomogeneousBesov.toHomogeneousBesovSpace {u : 𝓢'(E, F)}
    (hu : u.MemHomogeneousBesov φ s p q) : HomogeneousBesovSpace F φ s p q :=
  ⟨u, hu.choose, hu.choose_spec⟩

@[simp]
theorem _root_.TemperedDistribution.MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace
    {u : 𝓢'(E, F)} (hu : u.MemHomogeneousBesov φ s p q) :
    hu.toHomogeneousBesovSpace.toDistr = u := (rfl)

/-- The weighted blocks vanish exactly when the Fourier transform of the distribution vanishes on
`E \ {0}`. -/
theorem weightedBlocks_eq_zero_iff (u : HomogeneousBesovSpace F φ s p q) :
    u.weightedBlocks = 0 ↔ IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) {0}ᶜ := by
  constructor
  · intro h
    -- Every block of `u` vanishes, so the partial sums `∑_{a < j ≤ b} Pⱼ u` converge to `0`.
    have hblock : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u.toDistr = 0 := fun j ↦ by
      rw [← coe_block, block, h]
      simp
    have hlim := isVanishingOn_fourier_sub_of_tendsto_sum_homogeneousLittlewoodPaleyBlock
      (u := u.toDistr) (v := 0) φ (by simp only [hblock, Finset.sum_const_zero]; exact
        tendsto_const_nhds)
    rwa [sub_zero] at hlim
  · intro h
    refine lp.ext <| funext fun j ↦ Lp.toTemperedDistribution_injective ?_
    simp only [coe_weightedBlocks_apply,
      homogeneousLittlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_zero φ h, smul_zero,
      FunLike.coe_zero, Pi.zero_apply, Lp.toTemperedDistribution_zero]

section Seminormed

variable [Fact (1 ≤ q)]

instance : SeminormedAddCommGroup (HomogeneousBesovSpace F φ s p q) :=
  fast_instance% SeminormedAddCommGroup.induced _ _ (weightedBlocksₗ F φ s p q)

/-- The homogeneous Besov seminorm of `u` is the `ℓ^q(ℤ, Lᵖ)` norm of its weighted blocks. -/
@[simp]
theorem norm_weightedBlocks (u : HomogeneousBesovSpace F φ s p q) :
    ‖u.weightedBlocks‖ = ‖u‖ := by rfl

instance : NormedSpace ℂ (HomogeneousBesovSpace F φ s p q) where
  norm_smul_le c u := by simp [← norm_weightedBlocks, norm_smul]

variable (F φ s p q) in
/-- The weighted homogeneous blocks `u ↦ (2^{js} Pⱼ u)_{j ∈ ℤ}`, as a linear isometry into
`ℓ^q(ℤ, Lᵖ)`: the homogeneous Besov seminorm is the seminorm induced by the weighted blocks. -/
def weightedBlocksₗᵢ :
    HomogeneousBesovSpace F φ s p q →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q where
  toLinearMap := weightedBlocksₗ F φ s p q
  norm_map' := norm_weightedBlocks

@[simp]
theorem weightedBlocksₗᵢ_apply (u : HomogeneousBesovSpace F φ s p q) :
    weightedBlocksₗᵢ F φ s p q u = u.weightedBlocks := (rfl)

/-- **The single-block bound.** Each weighted block `2^{js} ‖Pⱼ u‖_p` is at most `‖u‖`. -/
theorem rpow_mul_norm_block_le (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    2 ^ (s * j) * ‖u.block j‖ ≤ ‖u‖ := by
  rw [← norm_weightedBlocks_apply, ← norm_weightedBlocks]
  exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ j

/-- **The blocks depend continuously on the element:** `‖Pⱼ u‖_p ≤ 2^{-js} ‖u‖`. -/
theorem continuous_block (j : ℤ) :
    Continuous fun u : HomogeneousBesovSpace F φ s p q ↦ u.block j := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (fun u : HomogeneousBesovSpace F φ s p q ↦ u.block j)
      fun u v ↦ block_add u v j) ((2 : ℝ) ^ (s * j))⁻¹ fun u ↦ ?_
  rw [AddMonoidHom.mk'_apply, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  exact rpow_mul_norm_block_le u j

/-- For `q < ∞`, the `q`-th power of the homogeneous Besov seminorm is the sum of the `q`-th powers
of the weighted block norms over `j ∈ ℤ`. -/
theorem norm_eq_tsum_rpow (hq : q ≠ ∞) (u : HomogeneousBesovSpace F φ s p q) :
    ‖u‖ = (∑' j : ℤ, (2 ^ (s * j) * ‖u.block j‖) ^ q.toReal) ^ (1 / q.toReal) := by
  rw [← norm_weightedBlocks, lp.norm_eq_tsum_rpow
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq)]
  simp_rw [norm_weightedBlocks_apply]

/-- For `q < ∞`, the homogeneous Besov seminorm is the `ℓ^q` norm of the weighted block norms, as
an extended real number. -/
theorem eNorm_eq_tsum_rpow (hq : q ≠ ∞) (u : HomogeneousBesovSpace F φ s p q) :
    ‖u‖ₑ = (∑' j, ‖u.weightedBlocks j‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hsum : Summable fun j ↦ ‖u.weightedBlocks j‖ ^ q.toReal :=
    (memℓp_gen_iff hq₀).1 u.weightedBlocks.memℓp
  rw [← ofReal_norm, ← norm_weightedBlocks, lp.norm_eq_tsum_rpow hq₀,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₀.le, ofReal_norm]

/-- For `q = 1`, the homogeneous Besov seminorm is the sum of the weighted block norms, as an
extended real number. -/
theorem tsum_eNorm_weightedBlocks (u : HomogeneousBesovSpace F φ s p 1) :
    ∑' j, ‖u.weightedBlocks j‖ₑ = ‖u‖ₑ := by
  have hsum : Summable fun j ↦ ‖u.weightedBlocks j‖ := by
    simpa using (memℓp_gen_iff (by simp)).1 u.weightedBlocks.memℓp
  rw [← ofReal_norm, ← norm_weightedBlocks, lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  simp_rw [ofReal_norm]

/-- For `q = ∞`, the homogeneous Besov seminorm is the supremum of the weighted block norms. -/
theorem norm_eq_ciSup (u : HomogeneousBesovSpace F φ s p ∞) :
    ‖u‖ = ⨆ j : ℤ, 2 ^ (s * j) * ‖u.block j‖ := by
  rw [← norm_weightedBlocks, lp.norm_eq_ciSup]
  simp_rw [norm_weightedBlocks_apply]

/-- **The seminorm of an element with a single block.** If every homogeneous block of `u` other
than `Pₘ u` vanishes, then `‖u‖ = 2^{ms} ‖Pₘ u‖_p`, for every `q`. -/
theorem norm_eq_of_block_eq_zero {u : HomogeneousBesovSpace F φ s p q} {m : ℤ}
    (hu : ∀ k, k ≠ m → u.block k = 0) : ‖u‖ = 2 ^ (s * m) * ‖u.block m‖ := by
  have h : u.weightedBlocks = lp.single q m (u.weightedBlocks m) := by
    refine lp.ext (funext fun k ↦ ?_)
    rcases eq_or_ne k m with rfl | hk
    · rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hk, weightedBlocks_apply, hu k hk, smul_zero]
  rw [← norm_weightedBlocks, h, lp.norm_single (zero_lt_one.trans_le Fact.out),
    norm_weightedBlocks_apply]

/-- **The null space of the homogeneous Besov seminorm.** `‖u‖ = 0` exactly when the Fourier
transform of `u` vanishes on `E \ {0}`, that is, when `u` has spectrum at the origin, as a
polynomial does. -/
theorem norm_eq_zero_iff (u : HomogeneousBesovSpace F φ s p q) :
    ‖u‖ = 0 ↔ IsVanishingOn (𝓕 u.toDistr : 𝓢'(E, F)) {0}ᶜ := by
  rw [← norm_weightedBlocks, norm_eq_zero, weightedBlocks_eq_zero_iff]

/-- **Inseparability in a homogeneous Besov space.** Two elements are at seminorm distance zero
exactly when their difference has spectrum at the origin. So the separation quotient of
`\dot B^s_{p,q}`, a normed space, is the space of these distributions modulo distributions with
spectrum at the origin. -/
theorem inseparable_iff (u v : HomogeneousBesovSpace F φ s p q) :
    Inseparable u v ↔ IsVanishingOn (𝓕 (u.toDistr - v.toDistr) : 𝓢'(E, F)) {0}ᶜ := by
  rw [Metric.inseparable_iff, dist_eq_norm, norm_eq_zero_iff, toDistr_sub]

/-- Two elements are inseparable exactly when they have the same blocks. -/
theorem inseparable_iff_forall_block_eq (u v : HomogeneousBesovSpace F φ s p q) :
    Inseparable u v ↔ ∀ j, u.block j = v.block j := by
  rw [Metric.inseparable_iff, dist_eq_norm, ← norm_weightedBlocks, norm_eq_zero]
  simp only [lp.ext_iff, funext_iff, weightedBlocks_apply, block_sub, FunLike.coe_zero,
    Pi.zero_apply, smul_eq_zero, sub_eq_zero, Complex.ofReal_eq_zero,
    (Real.rpow_pos_of_pos two_pos _).ne', false_or]

/-- A bound on all blocks bounds the seminorm: if `‖Pⱼ v‖_p ≤ C ‖Pⱼ u‖_p` for every `j`, then
`‖v‖ ≤ C ‖u‖` in `\dot B^s_{p,q}`. -/
theorem norm_le_of_forall_norm_block_le {u v : HomogeneousBesovSpace F φ s p q} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ j, ‖v.block j‖ ≤ C * ‖u.block j‖) : ‖v‖ ≤ C * ‖u‖ := by
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  calc ‖v‖ = ‖v.weightedBlocks‖ := (norm_weightedBlocks v).symm
    _ ≤ ‖(C : ℂ) • u.weightedBlocks‖ := lp.norm_mono hq fun j ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hC,
          norm_weightedBlocks_apply, norm_weightedBlocks_apply, mul_left_comm]
        gcongr
        exact h j
    _ = C * ‖u‖ := by
        rw [norm_smul, Complex.norm_of_nonneg hC, norm_weightedBlocks]

/-- **Membership from a bound on the blocks.** If the homogeneous blocks `Pⱼ u` of a tempered
distribution are `Lᵖ` functions `gⱼ` with `2^{js} ‖gⱼ‖_p ≤ bⱼ` for a sequence `b ∈ ℓ^q(ℤ)`, then
`u` is an element of `\dot B^s_{p,q}` of seminorm at most `‖b‖`. -/
theorem exists_toDistr_eq_and_norm_le_of_homogeneousLittlewoodPaleyBlock_eq {u : 𝓢'(E, F)}
    (g : ℤ → Lp F p (volume : Measure E)) (b : lp (fun _ : ℤ ↦ ℝ) q)
    (hg : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = g j)
    (hb : ∀ j : ℤ, 2 ^ (s * j) * ‖g j‖ ≤ b j) :
    ∃ v : HomogeneousBesovSpace F φ s p q, v.toDistr = u ∧ ‖v‖ ≤ ‖b‖ := by
  have hu : u.MemHomogeneousBesov φ s p q := memHomogeneousBesov_iff.2 ⟨g, hg,
    (lp.memℓp b).mono fun j ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hb j)⟩
  refine ⟨hu.toHomogeneousBesovSpace, hu.toDistr_toHomogeneousBesovSpace, ?_⟩
  rw [← norm_weightedBlocks]
  refine lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ ?_
  have hj : hu.toHomogeneousBesovSpace.block j = g j := Lp.toTemperedDistribution_injective <| by
    simp only [coe_block, MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, hg j]
  rw [norm_weightedBlocks_apply, hj]
  exact (hb j).trans (Real.le_norm_self _)

/-- **Membership in `\dot B^s_{p,1}`.** If the homogeneous blocks `Pⱼ u` of a tempered distribution
are `Lᵖ` functions `gⱼ` with `∑ⱼ 2^{js} ‖gⱼ‖_p < ∞`, then `u` is an element of `\dot B^s_{p,1}`, and
this sum is its seminorm. -/
theorem exists_toDistr_eq_and_norm_eq_tsum_of_homogeneousLittlewoodPaleyBlock_eq {u : 𝓢'(E, F)}
    {g : ℤ → Lp F p (volume : Measure E)}
    (hg : ∀ j, homogeneousLittlewoodPaleyBlock F φ j u = g j)
    (hsum : Summable fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖g j‖) :
    ∃ v : HomogeneousBesovSpace F φ s p 1, v.toDistr = u ∧
      ‖v‖ = ∑' j : ℤ, (2 : ℝ) ^ (s * j) * ‖g j‖ := by
  have hu : u.MemHomogeneousBesov φ s p 1 := (memHomogeneousBesov_iff_memℓp hg).2 <|
    (memℓp_gen_iff (by simp)).2 (by simpa using hsum.norm)
  refine ⟨hu.toHomogeneousBesovSpace, hu.toDistr_toHomogeneousBesovSpace, ?_⟩
  have hb (j : ℤ) : hu.toHomogeneousBesovSpace.block j = g j :=
    Lp.toTemperedDistribution_injective <| by
      simp only [coe_block, MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace, hg j]
  simp [norm_eq_tsum_rpow ENNReal.one_ne_top, hb]

/-- **Window sums of weighted blocks.** Let `u ∈ \dot B^s_{p,q}`. If the weighted norms
`2^{jr} ‖fⱼ‖_p` of a sequence of `Lᵖ` functions are at most `K` times the window sums
`∑_{-L ≤ i < L} 2^{(j + i)s} ‖P_{j + i} u‖_p` of the weighted block norms of `u`, then
`(2^{jr} fⱼ)_{j ∈ ℤ}` is an `ℓ^q` sequence of norm at most `2 K L ‖u‖`. -/
theorem exists_lp_eq_two_rpow_smul_and_norm_le_of_le_sum_Ico (u : HomogeneousBesovSpace F φ s p q)
    {r K : ℝ} (hK : 0 ≤ K) {L : ℕ} {f : ℤ → Lp F p (volume : Measure E)}
    (hf : ∀ j : ℤ, 2 ^ (r * j) * ‖f j‖ ≤
      K * ∑ i ∈ Finset.Ico (-(L : ℤ)) L, 2 ^ (s * (j + i : ℤ)) * ‖u.block (j + i)‖) :
    ∃ g : lp (fun _ : ℤ ↦ Lp F p (volume : Measure E)) q,
      (∀ j : ℤ, g j = (((2 : ℝ) ^ (r * j) : ℝ) : ℂ) • f j) ∧ ‖g‖ ≤ K * (2 * L) * ‖u‖ := by
  -- The weighted block norms of `u`, and their window sums, as elements of `ℓ^q(ℤ)`.
  set b := lp.toNorm u.weightedBlocks
  obtain ⟨w, hw, hwn⟩ := lp.exists_eq_sum_Ico_add_and_norm_le b L
  have hbound (j : ℤ) : ‖(((2 : ℝ) ^ (r * j) : ℝ) : ℂ) • f j‖ ≤ (K • w) j := by
    rw [norm_smul, Complex.norm_of_nonneg (by positivity), FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hw]
    simpa only [b, lp.coe_toNorm, norm_weightedBlocks_apply] using hf j
  refine ⟨⟨_, (lp.memℓp (K • w)).mono hbound⟩, fun _ ↦ rfl, ?_⟩
  -- The terms of the sequence are the weighted functions by definition; it remains to bound it.
  calc _ ≤ ‖K • w‖ := lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦
        (hbound j).trans (Real.le_norm_self _)
    _ = K * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * L * ‖b‖) := by gcongr
    _ = K * (2 * L) * ‖u‖ := by rw [lp.norm_toNorm, norm_weightedBlocks, mul_assoc K]

end Seminormed

section Inclusion

variable {q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]

/-- For `q ≤ q'`, the `\dot B^s_{p,q'}` seminorm of a distribution is at most its
`\dot B^s_{p,q}` seminorm. -/
private theorem norm_le_of_toDistr_eq_of_le (hq : q ≤ q') {u : HomogeneousBesovSpace F φ s p q}
    {v : HomogeneousBesovSpace F φ s p q'} (h : u.toDistr = v.toDistr) : ‖v‖ ≤ ‖u‖ := by
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  refine lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hq fun j ↦ ?_
  rw [norm_weightedBlocks_apply, norm_weightedBlocks_apply, block_eq_of_toDistr_eq h j]

variable (F φ s p) in
/-- **Monotonicity in the fine index.** For `q ≤ q'`, `\dot B^s_{p,q} ⊆ \dot B^s_{p,q'}` with
`‖u‖_{\dot B^s_{p,q'}} ≤ ‖u‖_{\dot B^s_{p,q}}`. At the level of the predicate this is
`TemperedDistribution.MemHomogeneousBesov.mono`. -/
def inclusion (hq : q ≤ q') :
    HomogeneousBesovSpace F φ s p q →L[ℂ] HomogeneousBesovSpace F φ s p q' :=
  LinearMap.mkContinuous
    { toFun u := (u.memHomogeneousBesov_toDistr.mono hq).toHomogeneousBesovSpace
      map_add' _ _ := ext rfl
      map_smul' _ _ := ext rfl }
    1 fun _ ↦ (norm_le_of_toDistr_eq_of_le hq rfl).trans_eq (one_mul _).symm

@[simp]
theorem toDistr_inclusion (hq : q ≤ q') (u : HomogeneousBesovSpace F φ s p q) :
    (inclusion F φ s p hq u).toDistr = u.toDistr := (rfl)

@[simp]
theorem block_inclusion (hq : q ≤ q') (u : HomogeneousBesovSpace F φ s p q) (j : ℤ) :
    (inclusion F φ s p hq u).block j = u.block j :=
  block_eq_of_toDistr_eq (toDistr_inclusion hq u) j

theorem norm_inclusion_le (hq : q ≤ q') (u : HomogeneousBesovSpace F φ s p q) :
    ‖inclusion F φ s p hq u‖ ≤ ‖u‖ :=
  norm_le_of_toDistr_eq_of_le hq (toDistr_inclusion hq u).symm

end Inclusion

section Bernstein

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- For `p ≤ r` there is `C`, independent of `s` and `q`, such that the
`\dot B^{s - n (1/p - 1/r)}_{r,q}` seminorm of a distribution is at most `C` times its
`\dot B^s_{p,q}` seminorm. -/
private theorem exists_norm_le_of_toDistr_eq_of_exponent_le (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : HomogeneousBesovSpace F φ s p q}
      {v : HomogeneousBesovSpace F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q},
      u.toDistr = v.toDistr → ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hB⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le_of_le φ hpr
  refine ⟨C, hC, fun {s q} _ {u v} h ↦ ?_⟩
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  calc ‖v.weightedBlocks‖ ≤ ‖(C : ℂ) • u.weightedBlocks‖ :=
        lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun j ↦ ?_
    _ = C * ‖u.weightedBlocks‖ := by
        rw [lp.norm_const_smul (zero_lt_one.trans_le Fact.out).ne', Complex.norm_of_nonneg hC]
  -- The block `Pⱼ v = Pⱼ u` is the `Lʳ` function given by Bernstein's inequality.
  obtain ⟨g, hg, hgf⟩ := hB j u.toDistr (u.block j) (coe_block u j).symm
  have hvg : v.block j = g := Lp.toTemperedDistribution_injective <| by
    simp only [coe_block, ← h, hg]
  rw [norm_weightedBlocks_apply, hvg, FunLike.coe_smul, Pi.smul_apply, norm_smul,
    Complex.norm_of_nonneg hC, norm_weightedBlocks_apply,
    ← Real.rpow_sub_mul_mul_rpow_mul two_pos s (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) j]
  exact (mul_le_mul_of_nonneg_left hgf (by positivity)).trans_eq (by ring)

variable [Fact (1 ≤ q)]

variable (F φ q) in
/-- **The Bernstein embedding.** For `p ≤ r`, `\dot B^s_{p,q} ⊆ \dot B^{s - n (1/p - 1/r)}_{r,q}`
continuously, where `n` is the dimension of `E` and `1/∞ = 0`. The norm of the inclusion is
bounded independently of `s` and `q`
(`TauCeti.HomogeneousBesovSpace.exists_norm_inclusionOfExponentLE_le`). At the level of the
predicate this is `TemperedDistribution.MemHomogeneousBesov.mono_exponent`. -/
def inclusionOfExponentLE (hpr : p ≤ r) :
    HomogeneousBesovSpace F φ s p q →L[ℂ]
      HomogeneousBesovSpace F φ (s - Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)) r q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memHomogeneousBesov_toDistr.mono_exponent hpr).toHomogeneousBesovSpace
      map_add' _ _ := ext rfl
      map_smul' _ _ := ext rfl } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_le_of_toDistr_eq_of_exponent_le (F := F) (φ := φ) hpr
    exact ⟨C, fun _ ↦ hC rfl⟩

@[simp]
theorem toDistr_inclusionOfExponentLE (hpr : p ≤ r) (u : HomogeneousBesovSpace F φ s p q) :
    (inclusionOfExponentLE F φ q hpr u).toDistr = u.toDistr := (rfl)

variable (F φ) in
/-- **The Bernstein embedding is bounded uniformly in `s` and `q`.** For `p ≤ r` there is `C`,
depending only on `E`, `F`, `p`, `r` and `φ`, with
`‖u‖_{\dot B^{s - n (1/p - 1/r)}_{r,q}} ≤ C ‖u‖_{\dot B^s_{p,q}}` for every `s`, every `q ≥ 1`
and every `u ∈ \dot B^s_{p,q}`. -/
theorem exists_norm_inclusionOfExponentLE_le (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : HomogeneousBesovSpace F φ s p q),
      ‖inclusionOfExponentLE F φ q hpr u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_toDistr_eq_of_exponent_le (F := F) (φ := φ) hpr
  exact ⟨C, hC, fun u ↦ h (toDistr_inclusionOfExponentLE hpr u).symm⟩

end Bernstein

section ChangeOfBump

variable [Fact (1 ≤ q)]

/-- The homogeneous Besov seminorms built from two bump functions are comparable: there is `C`,
depending only on `F`, `φ`, `φ'`, `s`, `p` and `q`, with `‖u‖_{\dot B'} ≤ C ‖u‖_{\dot B}`. -/
private theorem exists_norm_toHomogeneousBesovSpace_of_bump_le (φ' : ContDiffBump (0 : E)) :
    ∃ C : ℝ, ∀ u : HomogeneousBesovSpace F φ s p q,
      ‖(u.memHomogeneousBesov_toDistr.of_bump φ').toHomogeneousBesovSpace‖ ≤ C * ‖u‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_le (F := F) φ φ' s
  refine ⟨K * (2 * L), fun u ↦ ?_⟩
  obtain ⟨f', hf', hle⟩ := hKL u.block fun k ↦ (coe_block u k).symm
  obtain ⟨g, hg, hgn⟩ := u.exists_lp_eq_two_rpow_smul_and_norm_le_of_le_sum_Ico hK hle
  let v : HomogeneousBesovSpace F φ' s p q :=
    ⟨u.toDistr, g, fun j ↦ by rw [hg, Lp.toTemperedDistribution_smul, hf']⟩
  rwa [ext (v := v) (MemHomogeneousBesov.toDistr_toHomogeneousBesovSpace _),
    ← norm_weightedBlocks]

variable (F) in
/-- **Independence of the bump function.** The homogeneous Besov spaces `\dot B^s_{p,q}` built
from the Littlewood–Paley partitions of two bump functions `φ` and `φ'` consist of the same
tempered distributions, with equivalent seminorms: the identity on tempered distributions is an
isomorphism of seminormed spaces between them (Triebel, *Theory of Function Spaces*, Chapter 5).
At the level of the predicate this is `TemperedDistribution.MemHomogeneousBesov.of_bump`. -/
def bumpEquiv (φ φ' : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    HomogeneousBesovSpace F φ s p q ≃L[ℂ] HomogeneousBesovSpace F φ' s p q :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun u := (u.memHomogeneousBesov_toDistr.of_bump φ').toHomogeneousBesovSpace
      invFun v := (v.memHomogeneousBesov_toDistr.of_bump φ).toHomogeneousBesovSpace
      map_add' _ _ := ext rfl
      map_smul' _ _ := ext rfl
      left_inv _ := ext rfl
      right_inv _ := ext rfl }
    _ _ (exists_norm_toHomogeneousBesovSpace_of_bump_le φ').choose_spec
    (exists_norm_toHomogeneousBesovSpace_of_bump_le φ).choose_spec

@[simp]
theorem toDistr_bumpEquiv (φ' : ContDiffBump (0 : E)) (u : HomogeneousBesovSpace F φ s p q) :
    (bumpEquiv F φ φ' s p q u).toDistr = u.toDistr := (rfl)

@[simp]
theorem bumpEquiv_symm (φ' : ContDiffBump (0 : E)) :
    (bumpEquiv F φ φ' s p q).symm = bumpEquiv F φ' φ s p q := by
  ext u
  rfl

end ChangeOfBump

section L2

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- **The blocks of an `L²` function.** If `u ∈ \dot B^s_{2,q}` is an `L²` function `u₀`, its block
`Pⱼ u` is the `L²` Fourier multiplier with any symbol `m` almost everywhere equal to `ψⱼ`, applied
to `u₀`. -/
theorem block_eq_fourierMultiplierCLM {u : HomogeneousBesovSpace G φ s 2 q}
    {u₀ : Lp G 2 (volume : Measure E)} (hu : u.toDistr = u₀) {j : ℤ}
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) :
    u.block j = Lp.fourierMultiplierCLM G m u₀ :=
  Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [coe_block, hu, homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hm]

variable (φ) in
/-- **The blocks are reproduced by their neighbours.** There is `L`, depending only on `G`, `φ`, `s`
and `q`, such that the block `Pⱼ u` of every `u ∈ \dot B^s_{2,q}` satisfies
`∑_{-L ≤ d < L} P_{d + j} Pⱼ u = Pⱼ u`, where `Pₖ` acts on `L²` as the Fourier multiplier with any
symbol almost everywhere equal to `ψₖ`. -/
theorem exists_sum_fourierMultiplierCLM_block_eq :
    ∃ L : ℕ, ∀ {m : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ k, m k =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ)) →
      ∀ (u : HomogeneousBesovSpace G φ s 2 q) (j : ℤ),
        ∑ d ∈ Finset.Ico (-(L : ℤ)) L, Lp.fourierMultiplierCLM G (m (d + j)) (u.block j) =
          u.block j := by
  obtain ⟨L, hL⟩ :=
    exists_eq_sum_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock (G := G) φ
  refine ⟨L, fun {m} hm u j ↦ ?_⟩
  conv_rhs => rw [hL j hm (u.block j) u.toDistr (coe_block u j)]
  rw [show Finset.Ico (j - L) (j + L) = (Finset.Ico (-(L : ℤ)) L).map (addRightEmbedding j) by
    rw [Finset.map_add_right_Ico, neg_add_eq_sub, add_comm (L : ℤ)], Finset.sum_map]
  simp only [addRightEmbedding_apply]

/-- **The blocks commute.** The blocks of `u ∈ \dot B^s_{2,q}` satisfy `Pₖ Pⱼ u = Pⱼ Pₖ u`, where
the outer blocks act on `L²` as the Fourier multipliers with any symbols almost everywhere equal to
`ψₖ` and `ψⱼ`. -/
theorem fourierMultiplierCLM_block_comm {j k : ℤ} {ψj ψk : Lp ℂ ∞ (volume : Measure E)}
    (hk : ψk =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ))
    (hj : ψj =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (u : HomogeneousBesovSpace G φ s 2 q) :
    Lp.fourierMultiplierCLM G ψk (u.block j) = Lp.fourierMultiplierCLM G ψj (u.block k) :=
  Lp.toTemperedDistribution_injective <| by
    dsimp only
    rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hk,
      ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hj, coe_block, coe_block,
      homogeneousLittlewoodPaleyBlock_comm]

/-- **The blocks of a block.** For symbols `ψⱼ ∈ L^∞` almost everywhere equal to the
Littlewood–Paley cutoffs, `∑ⱼ Pⱼ Pₖ u = Pₖ u` in `L²`, a sum with finitely many nonzero terms. -/
theorem hasSum_fourierMultiplierCLM_block {ψ : ℤ → Lp ℂ ∞ (volume : Measure E)}
    (hψ : ∀ j, ψ j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (u : HomogeneousBesovSpace G φ s 2 q) (k : ℤ) :
    HasSum (fun j ↦ Lp.fourierMultiplierCLM G (ψ j) (u.block k)) (u.block k) := by
  obtain ⟨L, hL⟩ := exists_fourierMultiplierCLM_eq_zero_of_eq_homogeneousLittlewoodPaleyBlock
    (G := G) φ
  have hsum := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ)
    (s := Finset.Ioo (k - L) (k + L))
    fun j hj ↦ hL k j hj (hψ j) (u.block k) u.toDistr (coe_block u k)
  convert hsum using 1
  refine Lp.toTemperedDistribution_injective (HasSum.unique ?_
    (hsum.mapL (Lp.toTemperedDistributionCLM G volume 2)))
  have h := hasSum_homogeneousLittlewoodPaleyBlock_of_tendsto φ (l := (pure () : Filter Unit))
    (u := fun _ ↦ u.toDistr) (g := fun j ↦ (u.block j : 𝓢'(E, G)))
    (fun j ↦ by rw [coe_block]; exact tendsto_const_nhds) k
  refine h.congr_fun fun j ↦ ?_
  rw [Lp.toTemperedDistributionCLM_apply,
    ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hψ j), coe_block, coe_block,
    homogeneousLittlewoodPaleyBlock_comm]

end L2

end HomogeneousBesovSpace

end TauCeti
