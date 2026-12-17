/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

section Bicharacter

variable {I R : Type*} [CommMonoid R]

/-- Two bicharacters on multidegrees whose values on simple degrees are mutually inverse, after
transposition, are mutually inverse on all multidegrees. -/
theorem AddChar.mul_flip_eq_one_of_single {ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R)}
    (h : ∀ i j, ψ' (Finsupp.single j 1) (Finsupp.single i 1) *
      ψ (Finsupp.single i 1) (Finsupp.single j 1) = 1) (m n : I →₀ ℕ) :
    ψ' n m * ψ m n = 1 := by
  have hs (i : I) (k : ℕ) : Finsupp.single i k = k • Finsupp.single i 1 := by simp
  induction m using Finsupp.induction_linear with
  | zero => simp [AddChar.map_zero_eq_one]
  | add m m' hm hm' =>
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_apply,
      mul_mul_mul_comm, hm, hm', one_mul]
  | single i k =>
    induction n using Finsupp.induction_linear with
    | zero => simp [AddChar.map_zero_eq_one]
    | add n n' hn hn' =>
      rw [AddChar.map_add_eq_mul, mul_apply, AddChar.map_add_eq_mul,
        mul_mul_mul_comm, hn, hn', one_mul]
    | single j l =>
      rw [hs i k, hs j l]
      simp only [AddChar.map_nsmul_eq_pow, pow_apply, ← pow_mul, mul_comm l k,
        ← mul_pow, h i j, one_pow]

end Bicharacter

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ χ' : I → I → R}
variable (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i)
variable (hinv : ∀ i j, χ' i j * χ i j = 1)

local notation "ℋ" => halfGradedPiece χ hχ
local notation "ℋ'" => halfGradedPiece χ' hχ'
local notation "e" => halfEquivInv hχ hχ' hinv

/-- The comparison of the halves for `χ` and its inverse preserves the multidegree. -/
theorem halfEquivInv_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ} (hx : x ∈ ℋ ν) :
    e x ∈ ℋ' ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff _ _).mp hx
  exact (mem_halfGradedPiece_iff _ _).mpr ⟨a, ha, (halfEquivInv_halfMk hχ hχ' hinv a).symm⟩

variable (ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j)

omit [DecidableEq I] in
include hχ' hinv hψ hψ' in
/-- The bicharacters for `χ` and its inverse are mutually inverse after transposition. -/
theorem flip_mul_eq_one_of_mul_eq_one (m n : I →₀ ℕ) : ψ' n m * ψ m n = 1 :=
  AddChar.mul_flip_eq_one_of_single (fun i j => by rw [hψ, hψ', hχ' j i, hinv]) m n

include hψ hψ' in
private theorem flip_commute ⦃m n : I →₀ ℕ⦄ {a : Half χ hχ} (ha : a ∈ ℋ m)
    {b : Half χ hχ} (hb : b ∈ ℋ n) :
    tmul ℋ' ℋ' ψ' (e b) 1 * tmul ℋ' ℋ' ψ' 1 (e a) =
      ψ n m • (tmul ℋ' ℋ' ψ' 1 (e a) * tmul ℋ' ℋ' ψ' (e b) 1) := by
  rw [tmul_one_mul_one_tmul, one_tmul_mul_tmul_one_of_mem _ _ _
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hb)
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv ha),
    smul_smul, mul_comm, flip_mul_eq_one_of_mul_eq_one hχ' hinv ψ ψ' hψ hψ' n m, one_smul]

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
