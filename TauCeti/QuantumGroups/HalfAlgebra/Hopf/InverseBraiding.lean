/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Nat
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.HalfAlgebra.InverseBraiding

/-!
# The braided coproducts for inverse braidings

For a symmetric braiding `χ` with pointwise inverse `χ'`, the half algebras for `χ` and `χ'` are
the same quotient of the free algebra (`TauCeti.halfEquivInv`). The map
`a ⊗ b ↦ ψ(|a|, |b|)⁻¹ b ⊗ a` is an algebra map `τ` from the tensor square braided by a
bicharacter `ψ` with values `χ` to the square braided by a bicharacter `ψ'` with values `χ'`.
When both halves are projective over the coefficient ring, as over a field, each carries its own
braided coproduct, `r` into the first square and `r'` into the second, and `r' = τ ∘ r`. This is
how the positive and negative halves of the quantized enveloping algebra, braided by `χ` and its
inverse, are compared in Lusztig's pairing.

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

omit [DecidableEq I] in
include hχ hinv hψ hψ' in
/-- Bicharacters `ψ` and `ψ'` with values `χ` and its pointwise inverse `χ'` on simple degrees are
mutually inverse after transposition. -/
theorem bicharacter_swap_mul_eq_one (m n : I →₀ ℕ) : ψ n m * ψ' m n = 1 :=
  AddChar.apply_swap_mul_apply_eq_one_of_single
    (fun i j => by rw [hψ, hψ', hχ j i, mul_comm, hinv]) m n

/-- **The braiding between the inverse braided squares.** The algebra map
`a ⊗ b ↦ ψ(|a|, |b|)⁻¹ e(b) ⊗ e(a)` from the square braided by `ψ` to the square braided by `ψ'`,
where `e` is the comparison of the halves. It is the comparison of the halves in each factor
(`BraidedTensorProduct.map`) followed by the braided swap (`BraidedTensorProduct.comm`). -/
def halfBraidedFlip :
    BraidedTensorProduct R ℋ ℋ ψ →ₐ[R] BraidedTensorProduct R ℋ' ℋ' ψ' :=
  (comm ℋ' ℋ' fun i j => bicharacter_swap_mul_eq_one hχ hinv ψ ψ' hψ hψ' i j).comp
    (map ψ (halfEquivInvGraded hχ hχ' hinv) (halfEquivInvGraded hχ hχ' hinv))

/-- The braiding sends a pure tensor `a ⊗ b` to `(1 ⊗ e a)(e b ⊗ 1)` in the other square. -/
@[simp]
theorem halfBraidedFlip_tmul (a b : Half χ hχ) :
    halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (tmul ℋ ℋ ψ a b) =
      tmul ℋ' ℋ' ψ' 1 (e a) * tmul ℋ' ℋ' ψ' (e b) 1 := by
  rw [← tmul_one_mul_one_tmul, map_mul]
  simp [halfBraidedFlip]

/-- On homogeneous pure tensors, the braiding is `a ⊗ b ↦ ψ(|a|, |b|)⁻¹ b ⊗ a`, written with the
inverse bicharacter `ψ'`. -/
theorem halfBraidedFlip_tmul_of_mem {m n : I →₀ ℕ} {a : Half χ hχ} (ha : a ∈ ℋ m)
    {b : Half χ hχ} (hb : b ∈ ℋ n) :
    halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (tmul ℋ ℋ ψ a b) =
      ψ' m n • tmul ℋ' ℋ' ψ' (e b) (e a) := by
  rw [halfBraidedFlip, AlgHom.comp_apply, map_tmul, halfEquivInvGraded_apply,
    halfEquivInvGraded_apply]
  exact comm_tmul_of_mem _ _ _ (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv ha)
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hb)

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
