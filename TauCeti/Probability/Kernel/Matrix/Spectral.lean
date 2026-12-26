/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenbasis
import TauCeti.Analysis.Matrix.Charpoly.Roots
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Stochastic
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.DetailedBalance
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive
import TauCeti.LinearAlgebra.Matrix.Stochastic

/-!
# The spectral decomposition of a reversible transition matrix

Let `κ` be a Markov kernel on a finite state space, reversible with respect to a probability
measure `π`, with real transition matrix `P x y = κ x {y}`. Detailed balance
`π {x} · P x y = π {y} · P y x` makes `P` self-adjoint for the weighted inner product
`⟨f, g⟩_π = Σ_x f x · g x · π {x}` (`Kernel.IsReversible.sum_transitionMatrix_mulVec_mul`).
Reversibility also makes the symmetrized matrix `A x y = √(π {x}) · P x y / √(π {y})`
(`Kernel.symmetrizedTransitionMatrix`) symmetric
(`Kernel.IsReversible.isSymm_symmetrizedTransitionMatrix`); this holds also where `π` has zeros,
since then both entries are `0`. It is the product `D P D'` of the diagonal matrices `D` of the
square roots of the masses and `D'` of their inverses
(`Kernel.symmetrizedTransitionMatrix_eq_diagonal_mul_mul_diagonal`); when every state has positive
mass, `D' = D⁻¹`, so `A` and `P` have the same characteristic polynomial
(`Kernel.charpoly_symmetrizedTransitionMatrix`). The matrix `A` intertwines the powers of `P` with
multiplication by `√π`, `A ^ k (√π · v) = √π · (P ^ k v)`
(`Kernel.IsReversible.symmetrizedTransitionMatrix_pow_mulVec_sqrt_mul`), so `⟨v, P ^ k v⟩_π` is
the quadratic form of `A ^ k` at `√π · v`. The spectral theorem for `A` gives an orthonormal basis
of eigenvectors that contains `√π`, with eigenvalue `1`, for every reversing probability measure
(`Kernel.IsReversible.exists_eigenvectors_symmetrizedTransitionMatrix`).

When every state has positive mass, the spectral theorem for `A` gives the spectral decomposition
of the chain (`Kernel.exists_orthonormal_eigenbasis`): real eigenfunctions `f j` of `P`, indexed
by the states, orthonormal for `⟨·, ·⟩_π`, with eigenvalues `l j ∈ [-1, 1]`, such that

  `κ^t(x, {y}) = π {y} · Σ_j (l j)^t · f j x · f j y`

for all times `t`. One of the eigenfunctions is the constant function `1`, with eigenvalue `1`.
This expansion is the source of the spectral bounds on the distance to stationarity and the
mixing time of reversible chains: the term of index `j` is governed by `(l j)^t`, so it decays
when `|l j| < 1`.

A chain is lazy when it stays at every state with probability at least `1 / 2`. By Gershgorin's
circle theorem the real eigenvalues of its transition matrix are nonnegative
(`Kernel.nonneg_of_mem_spectrum_transitionMatrix`), so for a lazy reversible chain every term
`(l j)^t · (f j x)²` of the expansion of `κ^t(x, {x})`, and with it the return probability, is
nonincreasing in `t` (`Kernel.IsReversible.antitone_measureReal_pow_apply_singleton_self`).

Without reversibility, every complex eigenvalue of the transition matrix of a Markov kernel has
modulus at most `1` (`Kernel.norm_le_one_of_mem_spectrum`,
`Kernel.norm_le_one_of_mem_aroots_charpoly_transitionMatrix`), by the Perron–Frobenius comparison
with the positive eigenvector `1`. All of them lie on the unit circle exactly when the chain moves
deterministically along a permutation of the states
(`Kernel.forall_mem_aroots_charpoly_transitionMatrix_norm_eq_one_iff`): the product of their
moduli is `|det P|`, and a row-stochastic matrix has a determinant of absolute value `1` exactly
when it is a permutation matrix (`Matrix.abs_det_eq_one_iff_of_mem_rowStochastic`).

Also without reversibility, for a Markov kernel and any probability measure `π`, invariant or
not, the characteristic polynomials of `P` and of `P - Π`, where `Π` is the stationary matrix of
`π`, satisfy Brauer's identity `(X - 1) χ_{P - Π} = X χ_P`
(`Kernel.charpoly_transitionMatrix_sub_stationaryMatrix`): since `P` fixes the constant function
`1` and `Π` is the rank-one matrix `1 mᵀ`, where `m` is the mass vector of `π`, this is a case of
the rank-one identity `Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul`. So the characteristic
roots of `P - Π` are `0` and those of `P` with one copy of `1` removed
(`Kernel.aroots_charpoly_transitionMatrix_sub_stationaryMatrix`), and `1 - P + Π = 1 - (P - Π)`
is invertible exactly when `1` is a simple root of `χ_P`
(`Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff`).

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Lemma 12.2 and its proof, and Proposition 10.25 (ii) for the return
  probabilities of a lazy reversible chain, proved there by enlarging the state space.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- The symmetrized transition matrix `A x y = √(π {x}) · P x y / √(π {y})` of a kernel `κ` and a
measure `π`, defined entrywise. It is symmetric when `κ` is reversible for `π`
(`Kernel.IsReversible.isSymm_symmetrizedTransitionMatrix`). When every state has positive finite
mass, `A = D P D⁻¹` is the transition matrix conjugated by the invertible diagonal matrix `D` of
the square roots of the masses. Otherwise `D` is singular, and the entries of `A` in the rows and
columns of the states with real mass `0` are `0`, by division by zero. -/
def symmetrizedTransitionMatrix (κ : Kernel S S) (π : Measure S) : Matrix S S ℝ :=
  Matrix.of fun x y => √(π.real {x}) * κ.transitionMatrix x y / √(π.real {y})

/-- The entries of the symmetrized transition matrix. -/
@[simp]
theorem symmetrizedTransitionMatrix_apply (κ : Kernel S S) (π : Measure S) (x y : S) :
    κ.symmetrizedTransitionMatrix π x y =
      √(π.real {x}) * κ.transitionMatrix x y / √(π.real {y}) := (rfl)

/-- The symmetrized transition matrix acts on `g` as the transition matrix acts on `g / √π`,
multiplied by `√π`: `(A g) x = √(π {x}) · (P (g / √π)) x`. -/
theorem symmetrizedTransitionMatrix_mulVec_apply [Fintype S] (κ : Kernel S S) (π : Measure S)
    (g : S → ℝ) (x : S) :
    (κ.symmetrizedTransitionMatrix π *ᵥ g) x =
      √(π.real {x}) * (κ.transitionMatrix *ᵥ fun y => g y / √(π.real {y})) x := by
  simp only [Matrix.mulVec, dotProduct, symmetrizedTransitionMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The symmetrized transition matrix of a kernel reversible for `π` is symmetric, also at the
states where `π` vanishes. -/
theorem IsReversible.isSymm_symmetrizedTransitionMatrix [MeasurableSingletonClass S]
    {κ : Kernel S S} {π : Measure S} (h : κ.IsReversible π) :
    (κ.symmetrizedTransitionMatrix π).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  simp only [symmetrizedTransitionMatrix_apply]
  rcases eq_or_ne √(π.real {x}) 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne √(π.real {y}) 0 with hy | hy
  · simp [hy]
  rw [div_eq_div_iff hx hy]
  linear_combination κ.transitionMatrix y x * Real.mul_self_sqrt (measureReal_nonneg (s := {y}))
    - κ.transitionMatrix x y * Real.mul_self_sqrt (measureReal_nonneg (s := {x}))
    - h.measureReal_mul_transitionMatrix x y

/-- The symmetrized transition matrix of a kernel reversible for `π` is Hermitian, also at the
states where `π` vanishes. -/
theorem IsReversible.isHermitian_symmetrizedTransitionMatrix [MeasurableSingletonClass S]
    {κ : Kernel S S} {π : Measure S} (h : κ.IsReversible π) :
    (κ.symmetrizedTransitionMatrix π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 h.isSymm_symmetrizedTransitionMatrix

variable [Fintype S]

/-- The symmetrized transition matrix is `D P D⁻¹`, where `D` is the diagonal matrix of the
square roots `√(π {x})` of the masses and `D⁻¹` the diagonal matrix of their inverses. When some
state has real mass `0`, the second factor is not the inverse of the first. -/
theorem symmetrizedTransitionMatrix_eq_diagonal_mul_mul_diagonal [DecidableEq S] (κ : Kernel S S)
    (π : Measure S) :
    κ.symmetrizedTransitionMatrix π =
      Matrix.diagonal (fun x => √(π.real {x})) * κ.transitionMatrix *
        Matrix.diagonal (fun x => (√(π.real {x}))⁻¹) := by
  ext x y
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv]

/-- When every state has positive real mass, the symmetrized transition matrix, a conjugate of
the transition matrix, has the same characteristic polynomial. -/
theorem charpoly_symmetrizedTransitionMatrix [DecidableEq S] (κ : Kernel S S) {π : Measure S}
    (hpos : ∀ x, 0 < π.real {x}) :
    (κ.symmetrizedTransitionMatrix π).charpoly = κ.transitionMatrix.charpoly := by
  have hD : Matrix.diagonal (fun x => (√(π.real {x}))⁻¹) * Matrix.diagonal (fun x => √(π.real {x}))
      = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun x => inv_mul_cancel₀ (Real.sqrt_pos.2 (hpos x)).ne')
  rw [symmetrizedTransitionMatrix_eq_diagonal_mul_mul_diagonal, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hD, Matrix.one_mul]

variable [MeasurableSingletonClass S]

/-- The transition matrix of a kernel reversible for `π` is self-adjoint for the weighted inner
product `⟨f, g⟩_π = Σ_x f x · g x · π {x}`: `⟨P f, g⟩_π = ⟨f, P g⟩_π`. -/
theorem IsReversible.sum_transitionMatrix_mulVec_mul {κ : Kernel S S} {π : Measure S}
    (h : κ.IsReversible π) (f g : S → ℝ) :
    ∑ x, (κ.transitionMatrix *ᵥ f) x * g x * π.real {x} =
      ∑ x, f x * (κ.transitionMatrix *ᵥ g) x * π.real {x} :=
  (Matrix.hasDetailedBalance_iff.mpr h.measureReal_mul_transitionMatrix).sum_mulVec_mul_mul f g

/-- The symmetrized transition matrix of a kernel reversible for `π` intertwines the
transition matrix with multiplication by `√π`: `A (√π · v) = √π · (P v)`. Where `π {y} = 0`,
detailed balance forces `P x y = 0` for the states `x` charged by `π`, so the division by
`√(π {y})` in `A` loses nothing. -/
theorem IsReversible.symmetrizedTransitionMatrix_mulVec_sqrt_mul {κ : Kernel S S} {π : Measure S}
    (h : κ.IsReversible π) (v : S → ℝ) :
    κ.symmetrizedTransitionMatrix π *ᵥ (fun x => √(π.real {x}) * v x) =
      fun x => √(π.real {x}) * (κ.transitionMatrix *ᵥ v) x := by
  funext x
  rw [symmetrizedTransitionMatrix_mulVec_apply]
  rcases eq_or_ne √(π.real {x}) 0 with hx | hx
  · simp [hx]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne √(π.real {y}) 0 with hy | hy
  · -- Detailed balance `π {x} P x y = π {y} P y x = 0` with `π {x} > 0` gives `P x y = 0`.
    have hP : κ.transitionMatrix x y = 0 := by
      have hπy : π.real {y} = 0 := le_antisymm (Real.sqrt_eq_zero'.1 hy) measureReal_nonneg
      refine (mul_eq_zero.1 ?_).resolve_left (Real.sqrt_ne_zero'.1 hx).ne'
      rw [h.measureReal_mul_transitionMatrix x y, hπy, zero_mul]
    rw [hP, zero_mul, zero_mul]
  · rw [mul_div_cancel_left₀ _ hy]

/-- The powers of the symmetrized transition matrix of a kernel reversible for `π` intertwine the
powers of the transition matrix with multiplication by `√π`: `A ^ k (√π · v) = √π · (P ^ k v)`. -/
theorem IsReversible.symmetrizedTransitionMatrix_pow_mulVec_sqrt_mul [DecidableEq S]
    {κ : Kernel S S} {π : Measure S} (h : κ.IsReversible π) (k : ℕ) (v : S → ℝ) :
    (κ.symmetrizedTransitionMatrix π ^ k) *ᵥ (fun x => √(π.real {x}) * v x) =
      fun x => √(π.real {x}) * ((κ.transitionMatrix ^ k) *ᵥ v) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h.symmetrizedTransitionMatrix_mulVec_sqrt_mul,
      pow_succ', Matrix.mulVec_mulVec]

/-- The spectral theorem for the symmetrized transition matrix `A` of a Markov kernel reversible
for a probability measure `π`, in coordinates: an orthonormal basis `φ` of eigenvectors of `A`,
which is complete (`Σ_j φ j z · φ j y = [z = y]`) and contains the unit eigenvector `√π` with
eigenvalue `1`. The measure `π` may vanish at some states. -/
theorem IsReversible.exists_eigenvectors_symmetrizedTransitionMatrix [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) :
    ∃ (l : S → ℝ) (φ : S → S → ℝ) (j₀ : S),
      (∀ j, κ.symmetrizedTransitionMatrix π *ᵥ φ j = l j • φ j) ∧
      (∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0) ∧
      (∀ z y, ∑ j, φ j z * φ j y = if z = y then 1 else 0) ∧
      l j₀ = 1 ∧ φ j₀ = fun x => √(π.real {x}) := by
  set A := κ.symmetrizedTransitionMatrix π
  have hA : A.IsHermitian := hrev.isHermitian_symmetrizedTransitionMatrix
  have hb (i : S) : Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      hA.eigenvalues i • hA.eigenvectorBasis i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.toEuclideanLin_eigenvectorBasis i
  -- The unit vector `√π` is an eigenvector of `A` for `1`, since the rows of `P` sum to `1`.
  have hu : ‖WithLp.toLp 2 fun x => √(π.real {x})‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Real.sq_sqrt measureReal_nonneg]
  have hTu : Matrix.toEuclideanLin A (WithLp.toLp 2 fun x => √(π.real {x})) =
      (1 : ℝ) • WithLp.toLp 2 fun x => √(π.real {x}) := by
    rw [Matrix.toLpLin_apply, one_smul, WithLp.ofLp_toLp]
    congr 1
    simpa using hrev.symmetrizedTransitionMatrix_mulVec_sqrt_mul fun _ => 1
  obtain ⟨b, j₀, hbj₀, hμj₀, hb'⟩ :=
    hA.eigenvectorBasis.exists_apply_eq_of_apply_eq_smul hb hu hTu
  refine ⟨hA.eigenvalues, fun j => b j, j₀, fun j => ?_, fun i j => ?_, fun z y => ?_, hμj₀,
    by simp [hbj₀]⟩
  · simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp (hb' j)
  · rw [← orthonormal_iff_ite.1 b.orthonormal i j, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  · have h := b.sum_inner_mul_inner (EuclideanSpace.single z 1) (EuclideanSpace.single y 1)
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
      one_mul] at h
    simpa [PiLp.single_apply, eq_comm, mul_comm] using h

/-- **Spectral decomposition of a reversible chain.** Let `κ` be a Markov kernel on a finite state
space, reversible with respect to a probability measure `π` that charges every state. Then there
are real eigenfunctions `f j` of the transition matrix `P`, indexed by the states and orthonormal
for `⟨f, g⟩_π = Σ_x f x · g x · π {x}`, whose eigenvalues `l j` lie in `[-1, 1]`, such that
`κ^t(x, {y}) = π {y} · Σ_j (l j)^t · f j x · f j y` for every time `t`. One of them, `f j₀`, is
the constant function `1`, with `l j₀ = 1`. -/
theorem exists_orthonormal_eigenbasis [DecidableEq S] (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) :
    ∃ (l : S → ℝ) (f : S → S → ℝ),
      (∀ j, l j ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i j, ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0) ∧
      (∀ j, κ.transitionMatrix *ᵥ f j = l j • f j) ∧
      (∀ (t : ℕ) (x y : S),
        ((κ ^ t) x).real {y} = π.real {y} * ∑ j, l j ^ t * f j x * f j y) ∧
      ∃ j₀, l j₀ = 1 ∧ f j₀ = 1 := by
  have hp (x : S) : 0 < π.real {x} := ENNReal.toReal_pos (hpos x).ne' (measure_ne_top _ _)
  have ha (x : S) : √(π.real {x}) ≠ 0 := (Real.sqrt_pos.2 (hp x)).ne'
  have haa (x : S) : √(π.real {x}) * √(π.real {x}) = π.real {x} := Real.mul_self_sqrt (hp x).le
  obtain ⟨l, φ, j₀, hφ, horth, hcompl, hlj₀, hφj₀⟩ :=
    hrev.exists_eigenvectors_symmetrizedTransitionMatrix
  -- The eigenfunctions of `P` are the eigenvectors of `A` divided by `√π`.
  set f : S → S → ℝ := fun j x => φ j x / √(π.real {x}) with hf
  have heig (j : S) : κ.transitionMatrix *ᵥ f j = l j • f j := by
    funext x
    have h := congrFun (hφ j) x
    rw [symmetrizedTransitionMatrix_mulVec_apply] at h
    simp only [hf, Pi.smul_apply, smul_eq_mul] at h ⊢
    field_simp [ha x] at h ⊢
    linarith
  have hnorm (i j : S) : ∑ x, f i x * f j x * π.real {x} = if i = j then 1 else 0 := by
    rw [← horth i j]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← haa x]
    simp only [hf]
    field_simp [ha x]
  refine ⟨l, f, fun j => ?_, hnorm, heig, fun t x y => ?_, j₀, hlj₀, ?_⟩
  · have hfj : f j ≠ 0 := fun h0 => by simpa [h0] using hnorm j j
    exact abs_le.1 (Matrix.abs_le_one_of_mulVec_eq_smul_of_mem_rowStochastic
      κ.transitionMatrix_mem_rowStochastic hfj (heig j))
  · -- Expand the indicator of `y` in the eigenbasis: `Σ_j f j z f j y = [z = y] / π {y}`.
    have hfcompl (z : S) : ∑ j, f j z * f j y = if z = y then (π.real {y})⁻¹ else 0 := by
      simp only [hf, div_mul_div_comm, ← Finset.sum_div, hcompl]
      split_ifs with h
      · rw [h, haa, one_div]
      · exact zero_div _
    have hpow (j : S) := Matrix.pow_mulVec_eq_pow_smul (heig j) t
    calc ((κ ^ t) x).real {y} = (κ.transitionMatrix ^ t) x y := by
          rw [← transitionMatrix_pow, transitionMatrix_apply]
      _ = π.real {y} * ∑ z, (κ.transitionMatrix ^ t) x z * ∑ j, f j z * f j y := by
          simp only [hfcompl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          field_simp [(hp y).ne']
      _ = π.real {y} * ∑ j, ((κ.transitionMatrix ^ t) *ᵥ f j) x * f j y := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = π.real {y} * ∑ j, l j ^ t * f j x * f j y := by
          simp only [hpow, Pi.smul_apply, smul_eq_mul]
  · funext x
    simp [hf, hφj₀, ha x]

/-- Every complex eigenvalue of the transition matrix of a Markov kernel has modulus at most
`1`. -/
theorem norm_le_one_of_mem_spectrum [DecidableEq S] {κ : Kernel S S} [IsMarkovKernel κ] {z : ℂ}
    (hz : z ∈ spectrum ℂ (κ.transitionMatrix.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ 1 := by
  obtain ⟨v, hv, hzv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hz
  rw [Complex.coe_algebraMap] at hzv
  exact Matrix.norm_le_of_mulVec_le_smul (transitionMatrix_nonneg κ) (v := fun _ ↦ 1)
    (fun _ ↦ one_pos) (by simp) hv hzv

/-- The real eigenvalues of the transition matrix of a lazy Markov kernel, one that stays at every
state with probability at least `1 / 2`, are nonnegative. -/
theorem nonneg_of_mem_spectrum_transitionMatrix [DecidableEq S] {κ : Kernel S S}
    [IsMarkovKernel κ] (hlazy : ∀ x, 2⁻¹ ≤ κ x {x}) {r : ℝ}
    (hr : r ∈ spectrum ℝ κ.transitionMatrix) : 0 ≤ r := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hr
  have hsum : ∑ j ∈ Finset.univ.erase k, ‖κ.transitionMatrix k j‖ =
      1 - κ.transitionMatrix k k := by
    simp_rw [Real.norm_of_nonneg (transitionMatrix_nonneg κ k _)]
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ k),
      sum_transitionMatrix_apply]
  have hkk : 2⁻¹ ≤ κ.transitionMatrix k k := by
    simpa [transitionMatrix_apply, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top _ _) (hlazy k)
  rw [hsum, Metric.mem_closedBall, Real.dist_eq] at hk
  linarith [(abs_le.1 hk).1]

omit [Fintype S] in
/-- **Return probabilities of a lazy reversible chain are nonincreasing.** If a Markov kernel on a
finite state space is reversible with respect to a probability measure that charges every state,
and stays at every state with probability at least `1 / 2`, then `t ↦ κ^t(x, {x})` is antitone. For
the exchange chain on two states, which is not lazy, it alternates between `1` and `0`. -/
theorem IsReversible.antitone_measureReal_pow_apply_singleton_self [Finite S] {κ : Kernel S S}
    [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) (hlazy : ∀ x, 2⁻¹ ≤ κ x {x}) (x : S) :
    Antitone fun t : ℕ => ((κ ^ t) x).real {x} := by
  classical
  have := Fintype.ofFinite S
  obtain ⟨l, f, hl, horth, heig, hdec, -⟩ := exists_orthonormal_eigenbasis κ π hrev hpos
  have hl0 (j : S) : 0 ≤ l j :=
    nonneg_of_mem_spectrum_transitionMatrix hlazy
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2
        ⟨f j, fun h => by simpa [h] using horth j j, heig j⟩)
  intro s t hst
  simp only [hdec, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (hl0 j) (hl j).2 hst) (mul_self_nonneg _)) measureReal_nonneg

/-- Every complex characteristic root of the transition matrix of a Markov kernel has modulus at
most `1`. -/
theorem norm_le_one_of_mem_aroots_charpoly_transitionMatrix [DecidableEq S] {κ : Kernel S S}
    [IsMarkovKernel κ] {z : ℂ} (hz : z ∈ κ.transitionMatrix.charpoly.aroots ℂ) : ‖z‖ ≤ 1 := by
  refine norm_le_one_of_mem_spectrum
    ((Matrix.mem_spectrum_iff_isRoot_charpoly (A := κ.transitionMatrix.map (algebraMap ℝ ℂ))).2 ?_)
  rw [Matrix.charpoly_map]
  exact Polynomial.isRoot_of_mem_roots hz

/-- **Markov kernels with all eigenvalues on the unit circle.** Every complex characteristic root
of the transition matrix of a Markov kernel has modulus `1` exactly when the chain moves
deterministically along a permutation `σ` of the states. -/
theorem forall_mem_aroots_charpoly_transitionMatrix_norm_eq_one_iff [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] :
    (∀ z ∈ κ.transitionMatrix.charpoly.aroots ℂ, ‖z‖ = 1) ↔
      ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  -- By the equality case of Hadamard's bound, `|det P| = 1` exactly when `P` is a permutation
  -- matrix.
  have hperm : (∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1) ↔ |κ.transitionMatrix.det| = 1 := by
    rw [Matrix.abs_det_eq_one_iff_of_mem_rowStochastic κ.transitionMatrix_mem_rowStochastic]
    simp_rw [eq_comm (a := Equiv.Perm.permMatrix ℝ _), transitionMatrix_eq_permMatrix_iff]
  rw [hperm, ← Real.norm_eq_abs, Matrix.norm_det_eq_prod_map_norm_aroots_charpoly (Ω := ℂ)]
  refine ⟨fun h ↦ Multiset.prod_eq_one (by simpa using h), fun h ↦ ?_⟩
  simpa using Multiset.forall_mem_eq_one_of_prod_map_eq_one (fun _ _ ↦ norm_nonneg _)
    (fun _ ↦ norm_le_one_of_mem_aroots_charpoly_transitionMatrix) h

/-! ### Brauer's identity -/

section Brauer

variable [DecidableEq S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  [IsProbabilityMeasure π]

open Polynomial

/-- **Brauer's identity** `(X - 1) χ_{P - Π} = X χ_P` for a Markov kernel and a probability
measure `π`, invariant or not. The stationary matrix `Π` is the rank-one matrix `1 mᵀ` built on
the eigenvector `1` of `P`, where `m` is the mass vector of `π`, so subtracting it moves the
eigenvalue `1` of that eigenvector to `1 - π(S) = 0` and leaves the other characteristic roots of
`P` in place. -/
theorem charpoly_transitionMatrix_sub_stationaryMatrix :
    (X - 1) * (κ.transitionMatrix - π.stationaryMatrix).charpoly =
      X * κ.transitionMatrix.charpoly := by
  have hu : κ.transitionMatrix *ᵥ (fun _ ↦ 1) = (1 : ℝ) • fun _ ↦ 1 := by
    rw [transitionMatrix_mulVec_const, one_smul]
  have hrank : κ.transitionMatrix - π.stationaryMatrix =
      κ.transitionMatrix + Matrix.vecMulVec (fun _ ↦ 1) fun y ↦ -π.real {y} := by
    ext x y
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
  have hdot : ((fun y ↦ -π.real {y}) ⬝ᵥ fun _ ↦ (1 : ℝ)) = -1 := by
    simp [dotProduct]
  have h := Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul hu fun y ↦ -π.real {y}
  rwa [hdot, add_neg_cancel, C_0, sub_zero, C_1, ← hrank] at h

/-- The characteristic roots of `P - Π` in a domain `K` over `ℝ`, counted with multiplicity, are
`0` together with the characteristic roots of `P` with one copy of `1` removed. The probability
measure `π` need not be invariant. -/
theorem aroots_charpoly_transitionMatrix_sub_stationaryMatrix (K : Type*) [CommRing K]
    [IsDomain K] [DecidableEq K] [Algebra ℝ K] :
    (κ.transitionMatrix - π.stationaryMatrix).charpoly.aroots K =
      0 ::ₘ (κ.transitionMatrix.charpoly.aroots K).erase 1 := by
  have h := congrArg (aroots · K) (charpoly_transitionMatrix_sub_stationaryMatrix (κ := κ) (π := π))
  have h1 : (X - 1 : ℝ[X]) = X - C 1 := by rw [C_1]
  simp only [h1] at h
  rw [aroots_mul ((monic_X_sub_C 1).mul (Matrix.charpoly_monic _)).ne_zero,
    aroots_mul (monic_X.mul (Matrix.charpoly_monic _)).ne_zero, aroots_X_sub_C, aroots_X, map_one,
    Multiset.singleton_add, Multiset.singleton_add] at h
  rw [← Multiset.erase_cons_head 1 ((κ.transitionMatrix - π.stationaryMatrix).charpoly.aroots K),
    h, Multiset.erase_cons_tail _ zero_ne_one]

/-- The matrix `1 - P + Π` is invertible if and only if `1` is a simple root of the characteristic
polynomial of `P`. In particular its invertibility does not depend on the probability measure
`π`. -/
theorem isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff :
    IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix) ↔
      rootMultiplicity 1 κ.transitionMatrix.charpoly = 1 := by
  set B := κ.transitionMatrix - π.stationaryMatrix
  -- Compare the multiplicities of the root `1` on both sides of Brauer's identity.
  have h := congrArg (rootMultiplicity 1)
    (charpoly_transitionMatrix_sub_stationaryMatrix (κ := κ) (π := π))
  have h1 : (X - 1 : ℝ[X]) = X - C 1 := by rw [C_1]
  rw [h1, rootMultiplicity_mul ((monic_X_sub_C 1).mul (Matrix.charpoly_monic _)).ne_zero,
    rootMultiplicity_mul (monic_X.mul (Matrix.charpoly_monic _)).ne_zero,
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero (p := X) (by simp)] at h
  -- `det (1 - P + Π)` is the value of `χ_{P - Π}` at `1`.
  have hdet : (1 - κ.transitionMatrix + π.stationaryMatrix).det = B.charpoly.eval 1 := by
    rw [Matrix.eval_charpoly, map_one, sub_add]
  have hB : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  rw [zero_add] at h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet, ← h, add_eq_left,
    rootMultiplicity_eq_zero_iff, IsRoot.def]
  exact ⟨fun hne hroot ↦ absurd hroot hne, fun himp hroot ↦ hB (himp hroot)⟩

end Brauer

end ProbabilityTheory.Kernel
