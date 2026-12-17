/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding

/-!
# The braided coproducts for inverse braidings

For a symmetric braiding `χ` with pointwise inverse `χ'`, the half algebras for `χ` and `χ'` are
the same quotient of the free algebra (`TauCeti.halfEquivInv`). Each carries its own braided
coproduct: `r` into the tensor square braided by a bicharacter `ψ` with values `χ`, and `r'` into
the square braided by a bicharacter `ψ'` with values `χ'`. They are related by the braiding: the
map `a ⊗ b ↦ ψ(|a|, |b|)⁻¹ b ⊗ a` is an algebra map `τ` between the two braided squares, and
`r' = τ ∘ r`. This is how the positive and negative halves of the quantized enveloping algebra,
braided by `χ` and its inverse, are compared in Lusztig's pairing.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), §2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ χ' : I → I → R}
variable (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i)
variable (hinv : ∀ i j, χ' i j * χ i j = 1)

local notation "ℋ" => halfGradedPiece χ hχ
local notation "ℋ'" => halfGradedPiece χ' hχ'
local notation "e" => halfEquivInv hχ hχ' hinv

variable (ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j)

include hχ' hinv hψ hψ' in
private theorem flip_commute ⦃m n : I →₀ ℕ⦄ {a : Half χ hχ} (ha : a ∈ ℋ m)
    {b : Half χ hχ} (hb : b ∈ ℋ n) :
    tmul ℋ' ℋ' ψ' (e b) 1 * tmul ℋ' ℋ' ψ' 1 (e a) =
      ψ n m • (tmul ℋ' ℋ' ψ' 1 (e a) * tmul ℋ' ℋ' ψ' (e b) 1) := by
  rw [tmul_one_mul_one_tmul, one_tmul_mul_tmul_one_of_mem _ _ _
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hb)
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv ha),
    smul_smul, mul_comm, AddChar.apply_swap_mul_apply_eq_one_of_single
      (fun i j => by rw [hψ, hψ', hχ' j i, hinv]) n m, one_smul]

/-- **The braiding between the inverse braided squares.** The algebra map
`a ⊗ b ↦ ψ(|a|, |b|)⁻¹ b ⊗ a` from the square braided by `ψ` to the square braided by `ψ'`,
followed by the comparison of the halves in each factor. -/
def halfBraidedFlip :
    BraidedTensorProduct R ℋ ℋ ψ →ₐ[R] BraidedTensorProduct R ℋ' ℋ' ψ' :=
  lift ℋ ℋ ψ ((includeRight ℋ' ℋ' ψ').comp (e).toAlgHom)
    ((includeLeft ℋ' ℋ' ψ').comp (e).toAlgHom) fun _ _ _ ha _ hb => by
      simpa using flip_commute hχ hχ' hinv ψ ψ' hψ hψ' ha hb

/-- The braiding sends a pure tensor `a ⊗ b` to `(1 ⊗ a)(b ⊗ 1)` in the other square. -/
@[simp]
theorem halfBraidedFlip_tmul (a b : Half χ hχ) :
    halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (tmul ℋ ℋ ψ a b) =
      tmul ℋ' ℋ' ψ' 1 (e a) * tmul ℋ' ℋ' ψ' (e b) 1 := by
  simp [halfBraidedFlip]

/-- On homogeneous pure tensors, the braiding is `a ⊗ b ↦ ψ(|a|, |b|)⁻¹ b ⊗ a`, written with the
inverse bicharacter `ψ'`. -/
theorem halfBraidedFlip_tmul_of_mem {m n : I →₀ ℕ} {a : Half χ hχ} (ha : a ∈ ℋ m)
    {b : Half χ hχ} (hb : b ∈ ℋ n) :
    halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (tmul ℋ ℋ ψ a b) =
      ψ' m n • tmul ℋ' ℋ' ψ' (e b) (e a) := by
  rw [halfBraidedFlip_tmul, one_tmul_mul_tmul_one_of_mem _ _ _
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hb)
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv ha)]

variable [Module.Projective R (Half χ hχ)] [Module.Projective R (Half χ' hχ')]

/-- **The coproduct for the inverse braiding is the braided flip of the coproduct.** Under the
comparison of the halves, `r'(x) = τ(r(x))`. -/
theorem halfComul_halfEquivInv (x : Half χ hχ) :
    halfComul χ' hχ' ψ' hψ' (e x) =
      halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (halfComul χ hχ ψ hψ x) := by
  have h : (GradedAlgHom.toAlgHom (halfComul χ' hχ' ψ' hψ')).comp (e).toAlgHom =
      (halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ').comp
        (GradedAlgHom.toAlgHom (halfComul χ hχ ψ hψ)) := by
    ext i
    simp [halfComul_generator, add_comm]
  exact DFunLike.congr_fun h x

end TauCeti
