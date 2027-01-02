/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.DyadicPartition
public import TauCeti.Analysis.Fourier.Torus.Projection
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Partition
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition
import TauCeti.Analysis.Fourier.Torus.Commutator
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Frequency blocks of a smooth dyadic partition on the torus

Let `ψ₀, ψ₁, ψ₂, …` be a smooth inhomogeneous dyadic partition of `ℝᵈ = EuclideanSpace ℝ d`
(`TauCeti.IsDyadicPartition`), or more generally a smooth dyadic family (`TauCeti.IsDyadicFamily`),
whose pieces need not sum to `1`. On the torus `𝕋ᵈ = UnitAddTorus d` a periodic distribution is
determined by its Fourier coefficients `c : ℤᵈ → ℂ`, and the family cuts it into the trigonometric
polynomials

`ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ`

(`TauCeti.UnitAddTorus.dyadicBlockLp`). The sum is finite whatever the growth of `c`, since `ψⱼ` has
compact support. This file proves the facts on which their use in periodic function spaces rests,
for every `1 ≤ p ≤ ∞`.

* The blocks are bounded on `Lᵖ(𝕋ᵈ)`, uniformly in `j` and `p`, because the kernels `𝓕⁻ ψⱼ` on `ℝᵈ`
  have uniformly bounded `L¹` norms and a multiplier with a Schwartz symbol is bounded on `Lᵖ(𝕋ᵈ)`
  by the `L¹(ℝᵈ)` norm of its kernel.
* The blocks of a dyadic partition `ψ` control those of a dyadic family `ψ'`:
  `ψ'ⱼ(D) c = ∑ₖ ψ'ⱼ(D) ψₖ(D) c`, where only the indices `j - L ≤ k < j + L` contribute, so that
  `2^{js} ‖ψ'ⱼ(D) c‖_p` is at most a constant times `∑_{j - L ≤ k < j + L} 2^{ks} ‖ψₖ(D) c‖_p`.
* The commutator of `ψⱼ(D)` with a function `a` on the torus whose lift to `ℝᵈ` is `K`-Lipschitz
  gains one derivative: `‖ψⱼ(D) (a f) - a ψⱼ(D) f‖_p ≤ C 2^{-j} K ‖f‖_p`. More generally, for a
  symbol `g` of order `m` the commutator of `g(D) ψⱼ(D)` with `a` has norm `O(2^{j(m - 1)} K)`. The
  constant comes from the first moment of the kernel `𝓕⁻ (ψⱼ g)` on `ℝᵈ`.

These are the periodic counterparts of the results on tempered distributions in
`TauCeti.Analysis.Distribution.TemperedDistribution.DyadicPartition`. The periodic Littlewood–Paley
blocks of a bump function are the case of
`ContDiffBump.isDyadicPartition_inhomogeneousLittlewoodPaley`.

## Main declarations

* `TauCeti.UnitAddTorus.dyadicBlockLp`: the blocks, as elements of `Lᵖ(𝕋ᵈ)`, with Fourier
  coefficients `ψⱼ(n) c(n)` (`TauCeti.UnitAddTorus.mFourierCoeff_dyadicBlockLp`).
* `TauCeti.UnitAddTorus.mFourierCoeff_dyadicBlockLp_succ_eq_zero`: the blocks for the partition of a
  cutoff function have frequencies in dyadic annuli.
* `TauCeti.UnitAddTorus.norm_dyadicBlockLp_le_of_mul_eq`: a block whose coefficients are those of a
  Schwartz multiplier `σ(D) f` has `Lᵖ` norm at most `‖𝓕⁻ σ‖_{L¹(ℝᵈ)} ‖f‖_p`.
* `TauCeti.UnitAddTorus.exists_norm_dyadicBlockLp_mFourierCoeff_le`: the uniform `Lᵖ` bound.
* `TauCeti.UnitAddTorus.exists_dyadicBlockLp_eq_sum_Ico`: the blocks of a dyadic family as finite
  sums over the blocks of a dyadic partition.
* `TauCeti.UnitAddTorus.exists_two_rpow_mul_norm_dyadicBlockLp_le_sum_Ico`: the weighted comparison
  of the blocks of a dyadic family with those of a dyadic partition.
* `TauCeti.UnitAddTorus.exists_dyadicBlockLp_dyadicBlockLp_eq_zero`: distant blocks of two dyadic
  families annihilate each other.
* `TauCeti.UnitAddTorus.hasSum_mFourierCoeff_dyadicBlockLp`: a formal Fourier series is the sum of
  its blocks for a dyadic partition.
* `TauCeti.UnitAddTorus.exists_eLpNorm_dyadicBlockLp_mul_sub_mul_le` and
  `TauCeti.UnitAddTorus.exists_eLpNorm_dyadicBlockLp_symbol_mul_sub_mul_le`: the commutator
  estimates for a block and for a multiplier of order `m` on a block.

## References

* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3.
* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97 (the
  commutator estimate on `ℝᵈ`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti

variable {d : Type*} [Fintype d] {ψ ψ' : ℕ → EuclideanSpace ℝ d → ℝ}

/-- Each piece of a dyadic family is nonzero at only finitely many lattice points. -/
theorem IsDyadicFamily.finite_setOf_apply_latticePoint_ne_zero (hψ : IsDyadicFamily ψ) (j : ℕ) :
    {n : d → ℤ | ψ j (latticePoint n) ≠ 0}.Finite := by
  obtain ⟨_, b, -, hb⟩ := hψ.exists_norm_le_and_le_one_add_norm
  exact (finite_setOf_norm_latticePoint_le (2 ^ j * b)).subset fun n hn ↦ (hb j _ hn).1

namespace UnitAddTorus

open _root_.UnitAddTorus

-- Mathlib's monomials `mFourierLp` live on `Lᵖ` for the product of the Haar probability measures on
-- the circle factors, the volume this scope gives; use it here so that the blocks do too.
open scoped TauCeti.UnitAddTorus.Haar

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The blocks of a formal Fourier series -/

/-- The `j`-th **block of a dyadic family** `ψ` on a formal Fourier series with coefficients
`c : ℤᵈ → ℂ`: the trigonometric polynomial `ψⱼ(D) c = ∑ₙ ψⱼ(n) c(n) eₙ`, as an element of `Lᵖ(𝕋ᵈ)`.
The sum is finite whatever the growth of `c`, since `ψⱼ` has compact support. -/
def dyadicBlockLp (hψ : IsDyadicFamily ψ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    ((d → ℤ) → ℂ) →ₗ[ℂ] Lp ℂ p (volume : Measure (UnitAddTorus d)) where
  toFun c := ∑ n ∈ (hψ.finite_setOf_apply_latticePoint_ne_zero j).toFinset,
    ((ψ j (latticePoint n) : ℂ) * c n) • mFourierLp p n
  map_add' c c' := by simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul, mul_left_comm]

variable (hψ : IsDyadicFamily ψ) (hψ' : IsDyadicFamily ψ')

/-- The block `ψⱼ(D) c` is the sum of `ψⱼ(n) c(n) eₙ` over any finite set of frequencies outside of
which `ψⱼ` vanishes. -/
theorem dyadicBlockLp_eq_sum {j : ℕ} {s : Finset (d → ℤ)}
    (hs : ∀ n ∉ s, ψ j (latticePoint n) = 0) (c : (d → ℤ) → ℂ) :
    dyadicBlockLp hψ p j c = ∑ n ∈ s, ((ψ j (latticePoint n) : ℂ) * c n) • mFourierLp p n := by
  refine Finset.sum_subset (fun n hn ↦ ?_) fun n _ hn ↦ ?_
  · by_contra h
    exact (Set.Finite.mem_toFinset _).1 hn (hs n h)
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
    rw [hn, Complex.ofReal_zero, zero_mul, zero_smul]

/-- The block `ψⱼ(D) c` agrees almost everywhere with the trigonometric polynomial
`∑ₙ ψⱼ(n) c(n) eₙ`, the sum taken over any finite set of frequencies outside of which `ψⱼ`
vanishes. -/
theorem coeFn_dyadicBlockLp {j : ℕ} {s : Finset (d → ℤ)}
    (hs : ∀ n ∉ s, ψ j (latticePoint n) = 0) (c : (d → ℤ) → ℂ) :
    dyadicBlockLp hψ p j c =ᵐ[volume] fun x ↦
      ∑ n ∈ s, (ψ j (latticePoint n) : ℂ) * c n * mFourier n x := by
  rw [dyadicBlockLp_eq_sum hψ hs]
  exact coeFn_sum_smul_mFourierLp p s _

/-- `ψⱼ` vanishes at the lattice points outside the finite set of those where it does not. -/
private theorem apply_eq_zero_of_notMem (j : ℕ) (n : d → ℤ)
    (hn : n ∉ (hψ.finite_setOf_apply_latticePoint_ne_zero j).toFinset) :
    ψ j (latticePoint n) = 0 := by
  simpa using hn

/-- The Fourier coefficients of the block `ψⱼ(D) c` are `ψⱼ(n) c(n)`. -/
@[simp]
theorem mFourierCoeff_dyadicBlockLp (j : ℕ) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    mFourierCoeff (dyadicBlockLp hψ p j c) n = (ψ j (latticePoint n) : ℂ) * c n := by
  have hs := apply_eq_zero_of_notMem hψ j
  rw [show mFourierCoeff (dyadicBlockLp hψ p j c) n = _ from
    congrFun (mFourierCoeff_congr_ae (coeFn_dyadicBlockLp (p := p) hψ hs c)) n,
    mFourierCoeff_sum_mul_mFourier]
  split_ifs with hn
  · rfl
  · rw [hs n hn, Complex.ofReal_zero, zero_mul]

/-- **The frequencies of the blocks of a cutoff function lie in dyadic annuli.** For the dyadic
partition of a cutoff function with radii `ρ` and `R`, the Fourier coefficients of the block of
index `j + 1` vanish at the frequencies outside the annulus `2^j ρ ≤ ‖n‖ ≤ 2^{j+1} R`. -/
theorem mFourierCoeff_dyadicBlockLp_succ_eq_zero {χ : EuclideanSpace ℝ d → ℝ} {ρ R : ℝ}
    (h : IsDyadicTelescope χ ρ R ψ) {j : ℕ} (c : (d → ℤ) → ℂ) {n : d → ℤ}
    (hn : ‖latticePoint n‖ < 2 ^ j * ρ ∨ 2 ^ (j + 1) * R < ‖latticePoint n‖) :
    mFourierCoeff (dyadicBlockLp h.isDyadicPartition.toIsDyadicFamily p (j + 1) c) n = 0 := by
  have h0 : ψ (j + 1) (latticePoint n) = 0 := by
    by_contra h0
    obtain ⟨h₁, h₂⟩ := h.support_succ_subset j h0
    rw [Metric.mem_closedBall, dist_zero_right] at h₁
    rw [Metric.mem_ball, dist_zero_right, not_lt] at h₂
    exact hn.elim h₂.not_gt h₁.not_gt
  rw [mFourierCoeff_dyadicBlockLp, h0, Complex.ofReal_zero, zero_mul]

/-- The block `ψⱼ(D) c` is the only `Lᵖ` function with the Fourier coefficients `ψⱼ(n) c(n)`. -/
theorem dyadicBlockLp_eq_iff {j : ℕ} {c : (d → ℤ) → ℂ}
    {f : Lp ℂ p (volume : Measure (UnitAddTorus d))} :
    dyadicBlockLp hψ p j c = f ↔ ∀ n, mFourierCoeff f n = (ψ j (latticePoint n) : ℂ) * c n :=
  ⟨fun h n ↦ h ▸ mFourierCoeff_dyadicBlockLp hψ j c n, fun h ↦ eq_of_mFourierCoeff_eq <|
    funext fun n ↦ (mFourierCoeff_dyadicBlockLp hψ j c n).trans (h n).symm⟩

/-- Two blocks, possibly of different dyadic families, are equal if their Fourier coefficients
`ψⱼ(n) c(n)` and `ψ'ₖ(n) c'(n)` are. -/
theorem dyadicBlockLp_congr {j k : ℕ} {c c' : (d → ℤ) → ℂ}
    (h : ∀ n, (ψ j (latticePoint n) : ℂ) * c n = (ψ' k (latticePoint n) : ℂ) * c' n) :
    dyadicBlockLp hψ p j c = dyadicBlockLp hψ' p k c' :=
  (dyadicBlockLp_eq_iff hψ).2 fun n ↦ (mFourierCoeff_dyadicBlockLp hψ' k c' n).trans (h n).symm

/-- The blocks of `c` in `Lᵖ` and in `Lʳ` are the same function: both are the trigonometric
polynomial `∑ₙ ψⱼ(n) c(n) eₙ`. -/
theorem coeFn_dyadicBlockLp_ae_eq (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] (j : ℕ)
    (c : (d → ℤ) → ℂ) : dyadicBlockLp hψ p j c =ᵐ[volume] dyadicBlockLp hψ r j c :=
  have hs := apply_eq_zero_of_notMem hψ j
  (coeFn_dyadicBlockLp hψ hs c).trans (coeFn_dyadicBlockLp hψ hs c).symm

/-- The blocks depend continuously on the coefficients, for the topology of pointwise
convergence: each block only involves finitely many of them. -/
@[fun_prop]
theorem continuous_dyadicBlockLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    Continuous (dyadicBlockLp hψ p j) := by
  simp only [dyadicBlockLp, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

/-- **Reconstruction.** Every formal Fourier series is the sum, coefficient by coefficient, of its
blocks for a dyadic partition. -/
theorem hasSum_mFourierCoeff_dyadicBlockLp (hψ : IsDyadicPartition ψ) (c : (d → ℤ) → ℂ) :
    HasSum (fun j ↦ mFourierCoeff (dyadicBlockLp hψ.toIsDyadicFamily p j c)) c :=
  Pi.hasSum.2 fun n ↦ by
    simpa using (Complex.hasSum_ofReal.2 (hψ.hasSum (latticePoint n))).mul_right (c n)

/-- A formal Fourier series is determined by its blocks in any `Lᵖ` for a dyadic partition. -/
theorem eq_of_forall_dyadicBlockLp_eq (hψ : IsDyadicPartition ψ) {c c' : (d → ℤ) → ℂ}
    (h : ∀ j, dyadicBlockLp hψ.toIsDyadicFamily p j c = dyadicBlockLp hψ.toIsDyadicFamily p j c') :
    c = c' :=
  (hasSum_mFourierCoeff_dyadicBlockLp (p := p) hψ c).unique <| by
    simpa only [h] using hasSum_mFourierCoeff_dyadicBlockLp (p := p) hψ c'

/-! ### Bounds on `Lᵖ` -/

/-- **Schwartz multipliers on the blocks.** If the coefficients `ψⱼ(n) c(n)` of the block `ψⱼ(D) c`
are the multiplied coefficients `σ(n) f̂(n)` of a function `f ∈ Lᵖ(𝕋ᵈ)`, `1 ≤ p ≤ ∞`, for a
Schwartz function `σ` on `ℝᵈ`, then `‖ψⱼ(D) c‖_p ≤ ‖𝓕⁻ σ‖_{L¹(ℝᵈ)} ‖f‖_p`. -/
theorem norm_dyadicBlockLp_le_of_mul_eq {c : (d → ℤ) → ℂ} (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) (j : ℕ)
    (f : Lp ℂ p (volume : Measure (UnitAddTorus d)))
    (h : ∀ n, (ψ j (latticePoint n) : ℂ) * c n = σ (latticePoint n) * mFourierCoeff f n) :
    ‖dyadicBlockLp hψ p j c‖ ≤ (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * ‖f‖ := by
  obtain ⟨g, hg, hgn⟩ := σ.exists_mFourierCoeff_eq_mul_and_norm_le f
  rwa [eq_of_mFourierCoeff_eq (f := dyadicBlockLp hψ p j c) (g := g) <| funext fun n ↦ by
    rw [mFourierCoeff_dyadicBlockLp, h, hg]]

/-- **The blocks of a dyadic family are bounded on `Lᵖ(𝕋ᵈ)`.** There is `C ≥ 0`, depending only on
the family, such that for every `1 ≤ p ≤ ∞`, every `j` and every `f ∈ Lᵖ(𝕋ᵈ)`, the block of the
Fourier coefficients of `f` satisfies `‖ψⱼ(D) f‖_p ≤ C ‖f‖_p`. -/
theorem exists_norm_dyadicBlockLp_mFourierCoeff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus d))),
      ‖dyadicBlockLp hψ p j (mFourierCoeff f)‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_fourierInv_le
  refine ⟨C, (integral_nonneg fun _ ↦ norm_nonneg _).trans (hC 0), fun p _ j f ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq j
  refine (norm_dyadicBlockLp_le_of_mul_eq hψ σ j f fun n ↦ by rw [hσ]).trans ?_
  rw [hσ]
  gcongr
  exact hC j

/-! ### Commutators with Lipschitz functions -/

/-- **The commutator of a multiplier of order `m` on a periodic block with a Lipschitz function is
of order `m - 1`.** For every real `m` there is a constant `C`, depending only on `m` and the
family, with the following property. Let `g` be a smooth function on `ℝᵈ` with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` for `i ≤ d + 2`, let `a : 𝕋ᵈ → ℂ` have a
`K`-Lipschitz lift to `ℝᵈ`, and let `f` be integrable on the torus. Then for `1 ≤ p ≤ ∞`

`‖g(D) ψⱼ(D) (a f) - a g(D) ψⱼ(D) f‖_p ≤ C W 2^{j(m - 1)} K ‖f‖_p`,

where `g(D) ψⱼ(D) f` is the trigonometric polynomial with coefficients `ψⱼ(n) g(n) f̂(n)`. -/
theorem exists_eLpNorm_dyadicBlockLp_symbol_mul_sub_mul_le (m : ℝ) :
    ∃ C : ℝ, ∀ {g : EuclideanSpace ℝ d → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ Fintype.card d + 2, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {a : UnitAddTorus d → ℂ} {K : ℝ≥0},
        LipschitzWith K (fun x ↦ a (proj x)) → ∀ {f : UnitAddTorus d → ℂ}, Integrable f →
          eLpNorm (fun x ↦
              dyadicBlockLp hψ p j
                (fun n ↦ g (latticePoint n) * mFourierCoeff (fun y ↦ a y * f y) n) x -
              a x * dyadicBlockLp hψ p j (fun n ↦ g (latticePoint n) * mFourierCoeff f n) x)
              p volume ≤
            ENNReal.ofReal (C * W * 2 ^ ((m - 1) * j)) * K * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := hψ.exists_integral_norm_mul_norm_fourierInv_smul_le m
  rw [finrank_euclideanSpace] at hC
  refine ⟨C, fun {g W} hg hgW {p} hp j a K ha f hf ↦ ?_⟩
  -- The kernel `κ = 𝓕⁻ (ψⱼ g)` is a Schwartz function on `ℝᵈ` with `𝓕 κ = ψⱼ g`.
  obtain ⟨σ, hσ⟩ := hψ.exists_schwartzMap_coe_eq_smul hg j
  set κ : 𝓢(EuclideanSpace ℝ d, ℂ) := 𝓕⁻ σ
  have hκ (n : d → ℤ) : 𝓕 (κ : EuclideanSpace ℝ d → ℂ) (latticePoint n) =
      (ψ j (latticePoint n) : ℂ) * g (latticePoint n) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq, hσ]
    exact Complex.real_smul
  have hblock (c : (d → ℤ) → ℂ) : Integrable (dyadicBlockLp hψ p j c) :=
    (Lp.memLp _).integrable hp.out
  -- The general estimate is stated for the global volume on the torus, which is this one.
  have h := eLpNorm_sub_smul_le_of_mFourierCoeff_eq (F := ℂ) (p := p) ha κ.integrable
    (g := f) (u := dyadicBlockLp hψ p j fun n ↦ g (latticePoint n) * mFourierCoeff f n)
    (w := dyadicBlockLp hψ p j fun n ↦
      g (latticePoint n) * mFourierCoeff (fun y ↦ a y * f y) n)
    (by rwa [volume_eq_pi_haarAddCircle]) (by rw [volume_eq_pi_haarAddCircle]; exact hblock _)
    (by rw [volume_eq_pi_haarAddCircle]; exact hblock _) (fun n ↦ by simp [hκ, mul_assoc])
    (fun n ↦ by simp [hκ, mul_assoc]) hp.out
  rw [volume_eq_pi_haarAddCircle] at h
  refine h.trans ?_
  -- The first moment of the kernel is at most `C W 2^{j(m - 1)}`.
  rw [← κ.ofReal_integral_norm_mul_norm_eq_lintegral_eNorm_mul_eNorm, SchwartzMap.fourierInv_coe,
    hσ, mul_comm (K : ℝ≥0∞)]
  exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hC hg hgW j)) le_rfl) le_rfl

/-- **The commutator of a periodic block with a Lipschitz function gains one derivative.** There is
`C`, depending only on the dyadic family, with the following property. Let `1 ≤ p ≤ ∞`, let
`a : 𝕋ᵈ → ℂ` have a `K`-Lipschitz lift to `ℝᵈ`, and let `f` be integrable on the torus. Then

`‖ψⱼ(D) (a f) - a ψⱼ(D) f‖_p ≤ C 2^{-j} K ‖f‖_p`.

Compared with the uniform bound `‖ψⱼ(D) f‖_p ≤ C ‖f‖_p`, the commutator gains the factor `2^{-j}`,
one derivative at the frequency scale `2^j` of the block. The bound involves only the Lipschitz
constant of `a`, not its size. -/
theorem exists_eLpNorm_dyadicBlockLp_mul_sub_mul_le :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {a : UnitAddTorus d → ℂ} {K : ℝ≥0},
      LipschitzWith K (fun x ↦ a (proj x)) → ∀ {f : UnitAddTorus d → ℂ}, Integrable f →
        eLpNorm (fun x ↦ dyadicBlockLp hψ p j (mFourierCoeff fun y ↦ a y * f y) x -
            a x * dyadicBlockLp hψ p j (mFourierCoeff f) x) p volume ≤
          C * (2 ^ j)⁻¹ * K * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_dyadicBlockLp_symbol_mul_sub_mul_le hψ 0
  refine ⟨C.toNNReal, fun {p} _ j a K ha f hf ↦ ?_⟩
  -- The constant function `1` is a symbol of order `0`.
  have h := hC (g := fun _ ↦ 1) contDiff_const
    (fun i _ ↦ norm_iteratedFDeriv_const_le_mul_one_add_norm_sq_rpow (1 : ℂ) i) (p := p) j ha hf
  simp only [one_mul] at h
  refine h.trans_eq ?_
  simp [ENNReal.ofReal_mul', Real.rpow_neg, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow,
    ENNReal.ofNNReal_toNNReal]

/-! ### Two dyadic families -/

/-- **Distant blocks of two dyadic families annihilate each other:** there is `L` with
`ψ'ₖ(D) ψⱼ(D) c = 0` for every formal Fourier series `c` when `|j - k| ≥ L`. -/
theorem exists_dyadicBlockLp_dyadicBlockLp_eq_zero :
    ∃ L : ℕ, ∀ (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] (j k : ℕ), k + L ≤ j ∨ j + L ≤ k →
      ∀ c : (d → ℤ) → ℂ, dyadicBlockLp hψ' p k (mFourierCoeff (dyadicBlockLp hψ r j c)) = 0 := by
  obtain ⟨L, hL⟩ := hψ.exists_mul_eq_zero hψ'
  refine ⟨L, fun p r _ _ j k hjk c ↦ ?_⟩
  rw [← map_zero (dyadicBlockLp hψ' p k)]
  refine dyadicBlockLp_congr hψ' hψ' fun n ↦ ?_
  rw [mFourierCoeff_dyadicBlockLp, Pi.zero_apply, mul_zero, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (ψ' k _), hL j k hjk.symm, Complex.ofReal_zero, zero_mul]

/-- **The blocks of a dyadic partition and of a dyadic family interact only at nearby indices:**
there is `L`, depending only on `ψ` and `ψ'`, with
`ψ'ⱼ(D) c = ∑_{j - L ≤ k < j + L} ψ'ⱼ(D) ψₖ(D) c` for every `j` and every formal Fourier
series `c`. The inner block may be taken in any `Lʳ`. -/
theorem exists_dyadicBlockLp_eq_sum_Ico (hψ : IsDyadicPartition ψ) :
    ∃ L : ℕ, ∀ (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] (j : ℕ) (c : (d → ℤ) → ℂ),
      dyadicBlockLp hψ' p j c = ∑ k ∈ Finset.Ico (j - L) (j + L),
        dyadicBlockLp hψ' p j (mFourierCoeff (dyadicBlockLp hψ.toIsDyadicFamily r k c)) := by
  obtain ⟨L, hL⟩ := hψ'.exists_eq_sum_Ico_mul hψ
  refine ⟨L, fun p r _ _ j c ↦ ?_⟩
  rw [← map_sum]
  refine dyadicBlockLp_congr hψ' hψ' fun n ↦ ?_
  conv_lhs => rw [hL j (latticePoint n)]
  simp only [Finset.sum_apply, mFourierCoeff_dyadicBlockLp, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- **The blocks of a dyadic partition control those of a dyadic family.** There are `K ≥ 0` and
`L`, depending only on `ψ`, `ψ'` and `s`, with
`2^{js} ‖ψ'ⱼ(D) c‖_p ≤ K ∑_{j - L ≤ k < j + L} 2^{ks} ‖ψₖ(D) c‖_p` for every `1 ≤ p ≤ ∞`, every `j`
and every formal Fourier series `c`. -/
theorem exists_two_rpow_mul_norm_dyadicBlockLp_le_sum_Ico (hψ : IsDyadicPartition ψ) (s : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (c : (d → ℤ) → ℂ),
      2 ^ (s * j) * ‖dyadicBlockLp hψ' p j c‖ ≤ K * ∑ k ∈ Finset.Ico (j - L) (j + L),
        2 ^ (s * k) * ‖dyadicBlockLp hψ.toIsDyadicFamily p k c‖ := by
  obtain ⟨L, hL⟩ := exists_dyadicBlockLp_eq_sum_Ico hψ' hψ
  obtain ⟨C, hC0, hC⟩ := exists_norm_dyadicBlockLp_mFourierCoeff_le hψ'
  refine ⟨C * 2 ^ (|s| * L), L, by positivity, fun p _ j c ↦ ?_⟩
  rw [hL p p j c]
  simpa only [max_eq_left hC0] using two_rpow_mul_norm_sum_Ico_le s
    (fun k ↦ hC p j (dyadicBlockLp hψ.toIsDyadicFamily p k c)) j L

end UnitAddTorus

end TauCeti
