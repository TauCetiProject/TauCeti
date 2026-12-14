/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.Spectral.Eigenbasis
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Stochastic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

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

When every state has positive mass, multiplication by `√π` is a linear equivalence
`MeasureTheory.Measure.sqrtWeight` from the functions on the states to the Euclidean space on them,
which carries the weighted squared norm `Σ_x f(x)² π {x}` to the Euclidean one
(`MeasureTheory.Measure.norm_sqrtWeight_sq`).

In that case the spectral theorem for `A` also gives the spectral decomposition
of the chain (`Kernel.exists_orthonormal_eigenbasis`): real eigenfunctions `f j` of `P`, indexed
by the states, orthonormal for `⟨·, ·⟩_π`, with eigenvalues `l j ∈ [-1, 1]`, such that

  `κ^t(x, {y}) = π {y} · Σ_j (l j)^t · f j x · f j y`

for all times `t`. One of the eigenfunctions is the constant function `1`, with eigenvalue `1`.
This expansion is the source of the spectral bounds on the distance to stationarity and the
mixing time of reversible chains: the term of index `j` is governed by `(l j)^t`, so it decays
when `|l j| < 1`.

Without reversibility, every complex eigenvalue of the transition matrix of a Markov kernel has
modulus at most `1` (`Kernel.norm_le_one_of_mem_spectrum`), by the Perron–Frobenius comparison
with the positive eigenvector `1`.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Lemma 12.2 and its proof.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S]

/-- Multiplication by `√π`, from the real functions on the states to the Euclidean space on them,
for a measure `π` that gives every state positive real mass. It carries the weighted squared norm
`Σ_x f(x)² π {x}` to the squared Euclidean norm (`MeasureTheory.Measure.norm_sqrtWeight_sq`). -/
def sqrtWeight (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun f := WithLp.toLp 2 fun x => √(π.real {x}) * f x
  invFun g := fun x => g x / √(π.real {x})
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]
  left_inv f := by funext x; simp [(Real.sqrt_pos.2 (hpos x)).ne']
  right_inv g := by
    ext x
    have := (Real.sqrt_pos.2 (hpos x)).ne'
    field_simp

/-- Multiplication by `√π` multiplies each value `f x` by `√(π {x})`. -/
@[simp]
theorem sqrtWeight_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x}) (f : S → ℝ) :
    π.sqrtWeight hpos f = WithLp.toLp 2 fun x => √(π.real {x}) * f x := (rfl)

/-- The inverse of multiplication by `√π` divides each value `g x` by `√(π {x})`. -/
@[simp]
theorem sqrtWeight_symm_apply (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (g : EuclideanSpace ℝ S) : (π.sqrtWeight hpos).symm g = fun x => g x / √(π.real {x}) := (rfl)

/-- Multiplication by `√π` carries the weighted squared norm `Σ_x f(x)² π {x}` to the squared
Euclidean norm. -/
theorem norm_sqrtWeight_sq [Fintype S] (π : Measure S) (hpos : ∀ x, 0 < π.real {x})
    (f : S → ℝ) : ‖π.sqrtWeight hpos f‖ ^ 2 = ∑ x, f x ^ 2 * π.real {x} := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_pow, Real.sq_sqrt (hpos x).le, mul_comm]

end MeasureTheory.Measure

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
      ∑ x, f x * (κ.transitionMatrix *ᵥ g) x * π.real {x} := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  linear_combination (f y * g x) * h.measureReal_mul_transitionMatrix x y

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

end ProbabilityTheory.Kernel
