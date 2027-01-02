/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# The overlap of two spin configurations

The overlap `R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` of two configurations `x, y : ι → Bool` of `N`
sites is the normalized dot product of their spin vectors `spin x` and `spin y`. It measures the
similarity of two configurations in mean-field spin models: in the Sherrington–Kirkpatrick model
the energies of `x` and `y` have covariance `N ξ(R(x, y))`, and in the Hopfield model the overlaps
of a configuration with the patterns determine its weight.

## Main declarations

* `TauCeti.spinOverlap`: the overlap; it is `0` when there are no sites.
* `TauCeti.abs_spinOverlap_le_one`: the overlap lies in `[-1, 1]`, and `TauCeti.spinOverlap_self`:
  it is `1` on the diagonal when there is at least one site.
* `TauCeti.posSemidef_spinOverlap`: the overlap matrix is positive semidefinite, being `1/N` times
  the Gram matrix of the spin vectors.
* `TauCeti.spinOverlap_comp_equiv`, `TauCeti.spinOverlap_xor`: relabelling the sites, and flipping
  the spins on a fixed set of sites, do not change the overlap.
* `TauCeti.spin_dotProduct_spin`: the unnormalized overlap `Σ_i σ_i(x) σ_i(y)` is
  `N - 2 d(x, y)`, with `d` the Hamming distance, and
  `TauCeti.abs_spin_dotProduct_sub_spin_dotProduct_le`: the unnormalized overlap with a fixed
  configuration changes by at most `2 d(x, y)` between `x` and `y`.
-/

noncomputable section

public section

open Matrix
open scoped InnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The overlap `R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` of two configurations of the `N` sites `ι`, the
normalized dot product of their spin vectors; it is `0` when there are no sites. -/
def spinOverlap (x y : ι → Bool) : ℝ := spin x ⬝ᵥ spin y / Fintype.card ι

theorem spinOverlap_def (x y : ι → Bool) :
    spinOverlap x y = spin x ⬝ᵥ spin y / Fintype.card ι :=
  (rfl)

theorem spinOverlap_comm (x y : ι → Bool) : spinOverlap x y = spinOverlap y x := by
  rw [spinOverlap_def, spinOverlap_def, dotProduct_comm]

@[simp]
theorem spinOverlap_self [Nonempty ι] (x : ι → Bool) : spinOverlap x x = 1 := by
  simp [spinOverlap_def, dotProduct, Fintype.card_ne_zero]

theorem abs_spinOverlap_le_one (x y : ι → Bool) : |spinOverlap x y| ≤ 1 := by
  rw [spinOverlap_def, abs_div, Nat.abs_cast, dotProduct]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simp [abs_mul, abs_spin]

/-- The spin vector of a configuration divided by `√N`, as a point of Euclidean space. Its inner
products are the overlaps, and it is a unit vector when there is at least one site. -/
def normalizedSpin (x : ι → Bool) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ spin x i / √(Fintype.card ι)

@[simp]
theorem normalizedSpin_apply (x : ι → Bool) (i : ι) :
    normalizedSpin x i = spin x i / √(Fintype.card ι) :=
  (rfl)

/-- The overlap is the inner product of the normalized spin vectors. -/
@[simp]
theorem inner_normalizedSpin (x y : ι → Bool) :
    ⟪normalizedSpin x, normalizedSpin y⟫_ℝ = spinOverlap x y := by
  simp only [PiLp.inner_apply, normalizedSpin_apply, RCLike.inner_apply, conj_trivial,
    spinOverlap_def, dotProduct, Finset.sum_div, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]

@[simp]
theorem norm_normalizedSpin [Nonempty ι] (x : ι → Bool) : ‖normalizedSpin x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_normalizedSpin, spinOverlap_self, Real.sqrt_one]

/-- The overlap matrix `(R(x, y))_{x, y}` is positive semidefinite: it is `1/N` times the Gram
matrix of the spin vectors. -/
theorem posSemidef_spinOverlap :
    (Matrix.of fun x y : ι → Bool ↦ spinOverlap x y).PosSemidef := by
  let A : Matrix ι (ι → Bool) ℝ := Matrix.of fun i x ↦ spin x i
  have h : (Matrix.of fun x y : ι → Bool ↦ spinOverlap x y) =
      ((Fintype.card ι : ℝ)⁻¹) • (Aᴴ * A) := by
    ext x y
    simp [A, spinOverlap_def, dotProduct, Matrix.mul_apply, div_eq_inv_mul]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (by positivity)

/-- Relabelling the sites along a bijection does not change the overlap. -/
@[simp]
theorem spinOverlap_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι') (x y : ι' → Bool) :
    spinOverlap (x ∘ e) (y ∘ e) = spinOverlap x y := by
  have h (z : ι' → Bool) : spin (z ∘ e) = spin z ∘ e := funext (spin_comp z e)
  simp only [spinOverlap_def, h, comp_equiv_dotProduct_comp_equiv, Fintype.card_congr e]

/-- Flipping the spins at the sites where `ε` is `true` does not change the overlap. -/
@[simp]
theorem spinOverlap_xor (ε x y : ι → Bool) :
    spinOverlap (fun i ↦ xor (ε i) (x i)) (fun i ↦ xor (ε i) (y i)) = spinOverlap x y := by
  simp only [spinOverlap_def, dotProduct, spin_xor]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_mul_mul_comm, spin_mul_spin, one_mul]

/-- The dot product of two spin vectors is the number of sites minus twice the Hamming distance
of the configurations: agreeing sites contribute `1` and disagreeing sites `-1`. -/
theorem spin_dotProduct_spin (x y : ι → Bool) :
    spin x ⬝ᵥ spin y = Fintype.card ι - 2 * hammingDist x y := by
  have h : spin x ⬝ᵥ spin y = ∑ i, spin (fun j ↦ xor (x j) (y j)) i := by
    simp [dotProduct]
  rw [h, sum_spin_eq_card_sub_two_mul_card, hammingDist]
  simp

/-- The dot product of the spins of `z` with those of `x` and with those of `y` differ by at
most twice the Hamming distance of `x` and `y`: by `TauCeti.spin_dotProduct_spin` this is the
reverse triangle inequality for the Hamming distance. -/
theorem abs_spin_dotProduct_sub_spin_dotProduct_le (z x y : ι → Bool) :
    |spin z ⬝ᵥ spin x - spin z ⬝ᵥ spin y| ≤ 2 * hammingDist x y := by
  have h := abs_dist_sub_le (Hamming.toHamming x) (Hamming.toHamming y)
    (Hamming.toHamming z)
  simp only [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming] at h
  rw [spin_dotProduct_spin, spin_dotProduct_spin, hammingDist_comm z x, hammingDist_comm z y,
    sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_two, abs_sub_comm]
  gcongr

end TauCeti
