/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Accretive
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Positive stability and Hurwitz stability of real matrices

A real square matrix `A` is *positively stable* when every complex eigenvalue of `A`, that is
every element of the spectrum of `A` viewed as a complex matrix, has strictly positive real part.
Equivalently `-A` is Hurwitz in the sense of control theory; some texts on stochastic
approximation call positively stable matrices Hurwitz. Positive stability is the standing
hypothesis on the Jacobian `A` of the mean field in stochastic approximation: it makes the
linearised recursion `x (t + 1) = x t - γ t • A x t` contract for small steps.

The eigenvalues are taken in `ℂ` on purpose: the rotation generator `!![0, 1; -1, 0]` has no real
eigenvalues at all, but its complex eigenvalues `± i` lie on the imaginary axis, and it is not
positively stable.

A positively stable matrix is invertible (`Matrix.IsPositivelyStable.isUnit`), since `0` is not
one of its eigenvalues. A matrix whose symmetric part `A + Aᵀ` is positive definite is
positively stable (`Matrix.isPositivelyStable_of_posDef_add_transpose`); for instance
`!![1, 4; -4, 1]`, whose symmetric part `A + Aᵀ` is `2`, is positively stable, with eigenvalues
`1 ± 4 i`.

For a step `η > 0` and a complex number `μ`, `‖1 - η μ‖ < 1` exactly when
`η ‖μ‖ ^ 2 < 2 Re μ` (`Complex.norm_one_sub_ofReal_mul_lt_one_iff`). Hence `A` is positively
stable if and only if some step `η > 0` makes every `‖1 - η μ‖ < 1`, and then all small enough
steps do (`Matrix.isPositivelyStable_iff_exists_norm_one_sub_mul_lt_one`,
`Matrix.IsPositivelyStable.eventually_norm_one_sub_mul_lt_one`). The numbers `1 - η μ` are the
eigenvalues of the step matrix `1 - η A`, so this is the constant-step regime of stochastic
approximation.

## Main definitions

* `Matrix.IsPositivelyStable`: every complex eigenvalue has positive real part.
* `Matrix.IsHurwitz`: every complex eigenvalue has negative real part.

## Main results

* `Matrix.isPositivelyStable_diagonal_iff`, `Matrix.isHurwitz_diagonal_iff`: a real diagonal
  matrix is positively stable exactly when its diagonal entries are positive, and Hurwitz exactly
  when they are negative. `Matrix.isPositivelyStable_fin_one_iff` and
  `Matrix.isHurwitz_fin_one_iff` are the `1 × 1` cases: `[a]` is positively stable exactly when
  `a > 0`, and Hurwitz exactly when `a < 0`.
* `Matrix.isHurwitz_sub_smul_one_iff`: `A - s • 1` is Hurwitz exactly when every eigenvalue of `A`
  has real part less than `s`.
* `Matrix.isHurwitz_iff_of_charpoly_eq`: Hurwitz stability depends only on the characteristic
  polynomial.
* `Matrix.isHurwitz_iff_isPositivelyStable_neg`, `Matrix.isHurwitz_neg_iff`: `A` is Hurwitz iff
  `-A` is positively stable, and `-A` is Hurwitz iff `A` is positively stable.
* `Matrix.IsPositivelyStable.det_ne_zero`, `Matrix.IsPositivelyStable.isUnit`: invertibility.
* `Matrix.isPositivelyStable_of_posDef_add_transpose`, `Matrix.PosDef.isPositivelyStable`:
  positive definite symmetric part, or positive definiteness, implies positive stability.
* `Matrix.IsPositivelyStable.eventually_norm_one_sub_mul_lt_one`,
  `Matrix.isPositivelyStable_iff_exists_norm_one_sub_mul_lt_one`: the admissible constant steps.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B.
-/

public section

open Filter Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real square matrix is *positively stable* when every complex eigenvalue, that is every
element of the spectrum of `A` viewed as a complex matrix, has strictly positive real part. -/
def IsPositivelyStable (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re

/-- Unfolds `Matrix.IsPositivelyStable`. -/
theorem isPositivelyStable_iff :
    A.IsPositivelyStable ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re :=
  Iff.rfl

/-- A real square matrix is *Hurwitz* if every complex eigenvalue has negative real part. -/
def IsHurwitz (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0

/-- The spectral condition for a real matrix to be Hurwitz. -/
theorem isHurwitz_iff :
    A.IsHurwitz ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0 :=
  Iff.rfl

/-- A real diagonal matrix is positively stable exactly when its diagonal entries are positive. -/
@[simp]
theorem isPositivelyStable_diagonal_iff {d : n → ℝ} :
    (diagonal d).IsPositivelyStable ↔ ∀ i, 0 < d i := by
  rw [isPositivelyStable_iff, spectrum_map_algebraMap_diagonal, Set.forall_mem_range]
  simp only [Complex.ofReal_re]

/-- A real diagonal matrix is Hurwitz exactly when its diagonal entries are negative. -/
@[simp]
theorem isHurwitz_diagonal_iff {d : n → ℝ} : (diagonal d).IsHurwitz ↔ ∀ i, d i < 0 := by
  rw [isHurwitz_iff, spectrum_map_algebraMap_diagonal, Set.forall_mem_range]
  simp only [Complex.ofReal_re]

/-- The `1 × 1` matrix `[a]` is positively stable exactly when `a > 0`. -/
@[simp]
theorem isPositivelyStable_fin_one_iff {a : ℝ} :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsPositivelyStable ↔ 0 < a := by
  rw [← diagonal_vec1, isPositivelyStable_diagonal_iff, Fin.forall_fin_one]
  simp

/-- The `1 × 1` matrix `[a]` is Hurwitz exactly when `a < 0`. -/
@[simp]
theorem isHurwitz_fin_one_iff {a : ℝ} :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitz ↔ a < 0 := by
  rw [← diagonal_vec1, isHurwitz_diagonal_iff, Fin.forall_fin_one]
  simp

/-- The shifted matrix `A - s • 1` is Hurwitz exactly when every complex eigenvalue of `A` has real
part less than `s`. -/
theorem isHurwitz_sub_smul_one_iff {s : ℝ} :
    (A - s • 1).IsHurwitz ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < s := by
  rw [isHurwitz_iff, map_sub_smul_one, ← Algebra.algebraMap_eq_smul_one,
    ← spectrum.sub_singleton_eq, Set.sub_singleton, Set.forall_mem_image]
  simp [sub_neg]

/-- Hurwitz stability depends only on the characteristic polynomial; in particular it is
invariant under similarity and reindexing. -/
theorem isHurwitz_iff_of_charpoly_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A' : Matrix m m ℝ} (h : A.charpoly = A'.charpoly) : A.IsHurwitz ↔ A'.IsHurwitz := by
  have hs : spectrum ℂ (A.map (algebraMap ℝ ℂ)) = spectrum ℂ (A'.map (algebraMap ℝ ℂ)) := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, charpoly_map,
      charpoly_map, h]
  rw [isHurwitz_iff, isHurwitz_iff, hs]

/-- A real matrix is Hurwitz if and only if its transpose is Hurwitz. -/
@[simp]
theorem isHurwitz_transpose (A : Matrix n n ℝ) : Aᵀ.IsHurwitz ↔ A.IsHurwitz := by
  rw [isHurwitz_iff, isHurwitz_iff, transpose_map, spectrum_transpose]

/-- Every complex eigenvalue of a Hurwitz matrix has negative real part. -/
theorem IsHurwitz.re_neg (hA : A.IsHurwitz) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : μ.re < 0 :=
  hA μ hμ

/-- Every eigenvalue of the complexified transpose of a real Hurwitz matrix
has negative real part. -/
theorem IsHurwitz.re_neg_transpose_map_ofReal (hA : A.IsHurwitz) :
    ∀ μ ∈ spectrum ℂ (Aᵀ.map ((↑) : ℝ → ℂ)), μ.re < 0 := by
  simpa only [Complex.coe_algebraMap] using isHurwitz_iff.mp ((isHurwitz_transpose A).mpr hA)

/-- A real matrix is Hurwitz precisely when its negative is positively stable. -/
theorem isHurwitz_iff_isPositivelyStable_neg :
    A.IsHurwitz ↔ (-A).IsPositivelyStable := by
  rw [isHurwitz_iff, isPositivelyStable_iff, Matrix.map_neg _ (map_neg _), ← spectrum.neg_eq]
  simp [Set.mem_neg]

/-- `-A` is Hurwitz exactly when `A` is positively stable. -/
theorem isHurwitz_neg_iff : (-A).IsHurwitz ↔ A.IsPositivelyStable := by
  rw [isHurwitz_iff_isPositivelyStable_neg, neg_neg]

/-- With no states every matrix is Hurwitz: its complex spectrum is empty. -/
theorem IsHurwitz.of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) : A.IsHurwitz := by
  simp [isHurwitz_iff, spectrum.of_subsingleton]

/-- Every complex eigenvalue of a positively stable matrix has positive real part. -/
theorem IsPositivelyStable.re_pos (hA : A.IsPositivelyStable) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : 0 < μ.re :=
  hA μ hμ

/-- A positively stable matrix has nonzero determinant: `0` is not one of its eigenvalues. -/
theorem IsPositivelyStable.det_ne_zero (hA : A.IsPositivelyStable) : A.det ≠ 0 := by
  intro hdet
  have h0 : (0 : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.zero_mem_iff, Complex.coe_algebraMap, isUnit_map_ofReal_iff,
      isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  simpa using hA.re_pos h0

/-- A positively stable matrix is invertible. -/
theorem IsPositivelyStable.isUnit (hA : A.IsPositivelyStable) : IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA.det_ne_zero)

/-- A real matrix whose symmetric part `A + Aᵀ` is positive definite is positively stable: an
eigenvector `v` with eigenvalue `μ` gives `v* (A + Aᵀ) v = 2 Re μ ‖v‖ ^ 2`. -/
theorem isPositivelyStable_of_posDef_add_transpose (hA : (A + Aᵀ).PosDef) :
    A.IsPositivelyStable := by
  have hacc : (A.map (algebraMap ℝ ℂ)).IsStrictlyAccretive := by
    have hsum : A.map Complex.ofReal + (A.map Complex.ofReal)ᵀ = (A + Aᵀ).map Complex.ofReal := by
      ext; simp
    rw [isStrictlyAccretive_iff_posDef, Complex.coe_algebraMap, conjTranspose_map_ofReal, hsum]
    exact hA.map_ofReal
  exact fun _ hμ ↦ hacc.re_pos_of_mem_spectrum hμ

/-- A positive definite real matrix is positively stable. -/
theorem PosDef.isPositivelyStable (hA : A.PosDef) : A.IsPositivelyStable :=
  isPositivelyStable_of_posDef_add_transpose (hA.add hA.transpose)

/-- If some positive step `η` puts every `1 - η μ`, for `μ` a complex eigenvalue of `A`, in the
open unit disc, then `A` is positively stable. -/
theorem isPositivelyStable_of_norm_one_sub_mul_lt_one {η : ℝ} (hη : 0 < η)
    (h : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1) :
    A.IsPositivelyStable := fun μ hμ ↦ by
  have := (Complex.norm_one_sub_ofReal_mul_lt_one_iff hη).mp (h μ hμ)
  nlinarith [sq_nonneg ‖μ‖]

/-- For a positively stable matrix `A`, every small enough positive step `η` puts each
`1 - η μ`, for `μ` a complex eigenvalue of `A`, in the open unit disc. -/
theorem IsPositivelyStable.eventually_norm_one_sub_mul_lt_one (hA : A.IsPositivelyStable) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)),
      ‖1 - (η : ℂ) * μ‖ < 1 := by
  rw [(finite_spectrum _).eventually_all]
  intro μ hμ
  have hlim : Tendsto (fun η : ℝ ↦ η * ‖μ‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖μ‖ ^ 2)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith [hA.re_pos hμ] : 0 < 2 * μ.re)),
    self_mem_nhdsWithin] with η hlt hη
  exact (Complex.norm_one_sub_ofReal_mul_lt_one_iff hη).mpr hlt

/-- A real matrix is positively stable exactly when some positive step `η` puts every `1 - η μ`,
for `μ` a complex eigenvalue, in the open unit disc. -/
theorem isPositivelyStable_iff_exists_norm_one_sub_mul_lt_one :
    A.IsPositivelyStable ↔
      ∃ η : ℝ, 0 < η ∧ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖1 - (η : ℂ) * μ‖ < 1 := by
  refine ⟨fun hA ↦ ?_, fun ⟨η, hη, h⟩ ↦ isPositivelyStable_of_norm_one_sub_mul_lt_one hη h⟩
  obtain ⟨η, h, hη⟩ := (hA.eventually_norm_one_sub_mul_lt_one.and self_mem_nhdsWithin).exists
  exact ⟨η, hη, h⟩

end Matrix
