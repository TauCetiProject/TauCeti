/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Pi.Interval

/-!
# Incidence algebras of finite products

For a finite family of locally finite partial orders `α i`, the incidence algebra of the product
`∀ i, α i` (with the componentwise order) receives the product of incidence algebras: a family
`f i` of elements of the incidence algebras of the factors gives the element
`(x, y) ↦ ∏ i, f i (x i) (y i)` (`IncidenceAlgebra.pi`). This is multiplicative, because an
interval `[x, y]` of the product is the product of the intervals `[x i, y i]`, and it sends the
families of deltas and of zeta functions to the delta and the zeta function of the product.
Hence the Möbius function of a finite product is the product of the Möbius functions of the
factors (`IncidenceAlgebra.pi_mu`), the finite form of Mathlib's `IncidenceAlgebra.mu_prod_mu`
for two factors.

## Main definitions

* `IncidenceAlgebra.pi`: the element `(x, y) ↦ ∏ i, f i (x i) (y i)` of the incidence algebra
  of `∀ i, α i` built from a family `f i` of elements of the incidence algebras of the `α i`.

## Main results

* `IncidenceAlgebra.pi_mul_pi`: `pi f * pi g = pi (f * g)`.
* `IncidenceAlgebra.pi_mu`: the Möbius function of `∀ i, α i` is `pi` of the Möbius functions,
  and pointwise `IncidenceAlgebra.mu_pi_apply`: `μ(x, y) = ∏ i, μ(x i, y i)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 3.8.2.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 ι : Type*} {α : ι → Type*} [Fintype ι]

section Preorder

variable [∀ i, Preorder (α i)]

/-- The product of a finite family of incidence algebras: the element of the incidence algebra of
`∀ i, α i` whose value on `[x, y]` is `∏ i, f i (x i) (y i)`. -/
protected def pi [CommMonoidWithZero 𝕜] (f : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    IncidenceAlgebra 𝕜 (∀ i, α i) where
  toFun x y := ∏ i, f i (x i) (y i)
  eq_zero_of_not_le' x y hxy := by
    obtain ⟨i, hi⟩ := not_forall.1 fun h => hxy (Pi.le_def.2 h)
    exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)

@[simp]
lemma pi_apply [CommMonoidWithZero 𝕜] (f : ∀ i, IncidenceAlgebra 𝕜 (α i)) (x y : ∀ i, α i) :
    IncidenceAlgebra.pi f x y = ∏ i, f i (x i) (y i) := (rfl)

/-- The product of the deltas of the factors is the delta of the product. -/
@[simp]
lemma pi_one [CommMonoidWithZero 𝕜] [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] :
    IncidenceAlgebra.pi (fun i => (1 : IncidenceAlgebra 𝕜 (α i))) = 1 := by
  ext x y
  simp [Fintype.prod_boole, funext_iff]

/-- The product of the zeta functions of the factors is the zeta function of the product. -/
@[simp]
lemma pi_zeta [CommMonoidWithZero 𝕜] [∀ i, DecidableLE (α i)] [DecidableLE (∀ i, α i)] :
    IncidenceAlgebra.pi (fun i => zeta 𝕜 : ∀ i, IncidenceAlgebra 𝕜 (α i)) = zeta 𝕜 := by
  ext x y hxy
  simp [zeta_of_le hxy, fun i => zeta_of_le (𝕜 := 𝕜) (hxy i)]

end Preorder

section PartialOrder

variable [DecidableEq ι] [∀ i, PartialOrder (α i)] [∀ i, LocallyFiniteOrder (α i)]
  [∀ i, DecidableEq (α i)]

/-- `IncidenceAlgebra.pi` is multiplicative: `pi f * pi g = pi (f * g)`. -/
@[simp]
lemma pi_mul_pi [CommSemiring 𝕜] (f g : ∀ i, IncidenceAlgebra 𝕜 (α i)) :
    IncidenceAlgebra.pi f * IncidenceAlgebra.pi g = IncidenceAlgebra.pi (f * g) := by
  ext x y
  -- `[x, y]` is the product of the intervals `[x i, y i]`, so the sum over it factors.
  simp only [mul_apply, pi_apply, Pi.mul_apply, Pi.Icc_eq, prod_univ_sum, prod_mul_distrib]

/-- The Möbius function of a finite product of locally finite partial orders is the product of the
Möbius functions of the factors. -/
@[simp]
lemma pi_mu [CommRing 𝕜] :
    IncidenceAlgebra.pi (fun i => mu 𝕜 : ∀ i, IncidenceAlgebra 𝕜 (α i)) = mu 𝕜 := by
  classical
  refine left_inv_eq_right_inv ?_ zeta_mul_mu
  rw [← pi_zeta, pi_mul_pi]
  simp_rw [Pi.mul_def, mu_mul_zeta, pi_one]

/-- The Möbius function of a finite product of locally finite partial orders:
`μ(x, y) = ∏ i, μ(x i, y i)`. -/
lemma mu_pi_apply [CommRing 𝕜] (x y : ∀ i, α i) : mu 𝕜 x y = ∏ i, mu 𝕜 (x i) (y i) := by
  rw [← pi_mu, pi_apply]

end PartialOrder

end IncidenceAlgebra
