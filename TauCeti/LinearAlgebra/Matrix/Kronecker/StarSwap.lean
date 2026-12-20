/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Star
import Mathlib.Tactic.LinearCombination

/-!
# Weighted conjugate transposes of vectorised matrices

An `m × n` matrix `x` over a commutative star ring, written as a vector `x : m × n → R`, has the
conjugate transpose `p ↦ star (x p.swap)` on `n × m`. In these coordinates the action
`x ↦ g x h'` of a pair of matrices is the Kronecker product `g ⊗ₖ h'ᵀ` acting by `mulVec`, and a
weighted conjugate transpose `x ↦ ε xᴴ δ` (for diagonal weights `ε`, `δ`) carries this action to
the action `y ↦ h y g'` whenever `δ g' = gᴴ δ` and `ε h'ᴴ = h ε` entrywise. For an invertible
`g` with `δ g⁻¹ = gᴴ δ` and an invertible `h` with `ε (h⁻¹)ᴴ = h ε`, this says that the weighted
conjugate transpose intertwines `x ↦ g x h⁻¹` with `y ↦ h y g⁻¹`.

For a scalar `c` with `star c * c = -1`, the scaled conjugate transpose `z ↦ c zᴴ` is invertible,
with inverse `z ↦ -c zᴴ`, and it negates and conjugates the hermitian pairing:
`(c yᴴ)* (c xᴴ) = -conj (y* x)`.

## Main definitions

* `TauCeti.mulStarSwapEquiv`: the continuous additive equivalence
  `(m × n → R) ≃ₜ+ (n × m → R)`, `z ↦ ((i, j) ↦ c * star (z (j, i)))`, for `star c * c = -1`.

## Main results

* `Matrix.mul_star_kronecker_mulVec_swap`: the weighted conjugate transpose intertwines
  `x ↦ g x h'` with `y ↦ h y g'`.
* `TauCeti.star_mulStarSwapEquiv_dotProduct`: the scaled conjugate transpose negates and
  conjugates the hermitian pairing.
-/

public section

open Matrix
open scoped Kronecker

namespace Matrix

/-- **The weighted conjugate transpose intertwines the actions on maps.** Over a commutative star
semiring, let `δ : m → R`, `δ' : m' → R`, `ε : n → R` and `ε' : n' → R` be weights and
`g : Matrix m m' R`, `g' : Matrix m' m R`, `h : Matrix n n' R`, `h' : Matrix n' n R` matrices with
`δ' g' = gᴴ δ` and `ε h'ᴴ = h ε'` entrywise. Then the weighted conjugate transposes
`F x = ε xᴴ δ` and `F' x = ε' xᴴ δ'` satisfy `F (g x h') = h F'(x) g'`, in the coordinates of
pairs of indices. For square matrices with `g' = g⁻¹` and `h' = h⁻¹`, the weighted conjugate
transpose carries `x ↦ g x h⁻¹` to `y ↦ h y g⁻¹`. -/
theorem mul_star_kronecker_mulVec_swap {R m m' n n' : Type*} [CommSemiring R] [StarRing R]
    [Fintype m'] [Fintype n'] {δ : m → R} {δ' : m' → R} {ε : n → R} {ε' : n' → R}
    {g : Matrix m m' R} {g' : Matrix m' m R} {h : Matrix n n' R} {h' : Matrix n' n R}
    (hg : ∀ k b, g' k b * δ' k = star (g b k) * δ b)
    (hh : ∀ a l, ε a * star (h' l a) = h a l * ε' l) (x : m' × n' → R) :
    (fun p : n × m ↦ ε p.1 * δ p.2 * star (((g ⊗ₖ h'ᵀ) *ᵥ x) p.swap)) =
      (h ⊗ₖ g'ᵀ) *ᵥ fun p : n' × m' ↦ ε' p.1 * δ' p.2 * star (x p.swap) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
    Prod.swap_prod_mk, star_sum, star_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  calc _ = (ε a * star (h' l a)) * (star (g b k) * δ b) * star (x (k, l)) := by ring
    _ = (h a l * ε' l) * (g' k b * δ' k) * star (x (k, l)) := by rw [hh, hg]
    _ = h a l * g' k b * (ε' l * δ' k * star (x (k, l))) := by ring

end Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [ContinuousStar R] {m n : Type*} {c : R} (hc : star c * c = -1)

/-- The **scaled conjugate transpose** `z ↦ ((i, j) ↦ c * star (z (j, i)))` of vectorised
matrices, for a scalar `c` with `star c * c = -1`, as a continuous additive equivalence; its
inverse is `z ↦ ((i, j) ↦ -(c * star (z (j, i))))`. -/
def mulStarSwapEquiv : (m × n → R) ≃ₜ+ (n × m → R) :=
  ContinuousAddEquiv.mk'
    { toFun := fun z p ↦ c * star (z p.swap)
      invFun := fun z p ↦ -(c * star (z p.swap))
      left_inv := fun z ↦ funext fun p ↦ by
        simp only [Prod.swap_swap, star_mul, star_star]
        linear_combination (-z p) * hc
      right_inv := fun z ↦ funext fun p ↦ by
        simp only [Prod.swap_swap, star_neg, star_mul, star_star]
        linear_combination (-z p) * hc
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    fun x y ↦ funext fun p ↦ by simp [mul_add]

@[simp]
theorem mulStarSwapEquiv_apply (z : m × n → R) (p : n × m) :
    mulStarSwapEquiv hc z p = c * star (z p.swap) :=
  (rfl)

@[simp]
theorem mulStarSwapEquiv_symm_apply (z : n × m → R) (p : m × n) :
    (mulStarSwapEquiv hc).symm z p = -(c * star (z p.swap)) :=
  (rfl)

/-- The scaled conjugate transpose negates and conjugates the hermitian pairing:
`(c yᴴ)* (c xᴴ) = -conj (y* x)`. -/
theorem star_mulStarSwapEquiv_dotProduct [Fintype m] [Fintype n] (x y : m × n → R) :
    star (mulStarSwapEquiv hc y) ⬝ᵥ mulStarSwapEquiv hc x = -star (star y ⬝ᵥ x) := by
  have h (z : m × n → R) : mulStarSwapEquiv hc z = c • (star z ∘ Equiv.prodComm n m) := by
    ext p
    simp [mulStarSwapEquiv_apply]
  have hs (z : m × n → R) : star (star z ∘ Equiv.prodComm n m) = z ∘ Equiv.prodComm n m := by
    ext p
    simp
  calc star (mulStarSwapEquiv hc y) ⬝ᵥ mulStarSwapEquiv hc x
      = (star c * c) • (y ∘ Equiv.prodComm n m ⬝ᵥ star x ∘ Equiv.prodComm n m) := by
        simp only [h, star_smul, hs, smul_dotProduct, dotProduct_smul, smul_smul,
          mul_comm c (star c)]
    _ = -star (star y ⬝ᵥ x) := by
        rw [hc, neg_one_smul, comp_equiv_dotProduct_comp_equiv, dotProduct_comm, star_dotProduct]

end TauCeti
