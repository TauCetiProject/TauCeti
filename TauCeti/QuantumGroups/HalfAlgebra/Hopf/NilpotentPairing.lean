/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.InverseBraiding
public import TauCeti.QuantumGroups.HalfAlgebra.Hopf.Pairing

/-!
# The pairing of the positive and negative halves

Let `χ` be a symmetric braiding with pointwise inverse `χ'`. The positive half of a quantized
enveloping algebra is Lusztig's half `f` for `χ`, with braided coproduct `r₊`; the negative half
is the half for `χ'`, with braided coproduct `r₋` (both coproducts need the halves to be
projective). The two are the same quotient of the free
algebra (`TauCeti.halfEquivInv`), and the form of the negative half with norms `cᵢ` gives a pairing

`p : f_χ × f_χ' → R`,  `p(x, y) = B'(x, y)`,

with `p(θᵢ, θⱼ) = δᵢⱼ cᵢ`. Over any commutative ring it pairs distinct multidegrees to zero and
it is nondegenerate when the norms are units. When both halves are projective over the
coefficient ring, as over a field, the coproducts `r₊` and `r₋` are defined and `p` satisfies the
two Hopf-pairing identities

* `p(x x′, y) = Σ p(x, y₁) p(x′, y₂)`, where `r₋(y) = Σ y₁ ⊗ y₂`;
* `χ(|y|, |y′|) p(x, y y′) = Σ p(x₁, y′) p(x₂, y)`, where `r₊(x) = Σ x₁ ⊗ x₂`.

The first is the adjunction of the form of the negative half with its coproduct. The second
follows from the first by symmetry of the form, since `r₋` is the braided flip of `r₊`
(`TauCeti.halfComul_halfEquivInv`).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), §2.
* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), Proposition 4.3 and Remark 4.4.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

open BraidedTensorProduct

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ χ' : I → I → R}
variable (hχ : ∀ i j, χ i j = χ j i) (hχ' : ∀ i j, χ' i j = χ' j i)
variable (hinv : ∀ i j, χ' i j * χ i j = 1) (c : I → R)

local notation "e" => halfEquivInv hχ hχ' hinv
local notation "B'" => halfPairingWithNorms χ' hχ' c
local notation "ℋ" => halfGradedPiece χ hχ
local notation "ℋ'" => halfGradedPiece χ' hχ'

/-- **The pairing of the positive and negative halves.** For a symmetric braiding `χ` with
pointwise inverse `χ'` and simple-generator norms `c`, the pairing of the half for `χ` with the
half for `χ'` given by the form of the latter, `p(θᵢ, θⱼ) = δᵢⱼ cᵢ`. -/
def halfNilpotentPairing : Half χ hχ →ₗ[R] Half χ' hχ' →ₗ[R] R :=
  LinearMap.comp (halfPairingWithNorms χ' hχ' c) (halfEquivInv hχ hχ' hinv).toLinearMap

local notation "p" => halfNilpotentPairing hχ hχ' hinv c

/-- The pairing is the form of the negative half after the comparison of the two halves. -/
theorem halfNilpotentPairing_apply (x : Half χ hχ) (y : Half χ' hχ') : p x y = B' (e x) y :=
  (rfl)

/-- On free-algebra representatives, the pairing is the form for the inverse braiding. -/
@[simp]
theorem halfNilpotentPairing_halfMk (x y : FreeAlgebra R I) :
    p (halfMk χ hχ x) (halfMk χ' hχ' y) = freePairingWithNorms χ' c x y := by
  rw [halfNilpotentPairing_apply, halfEquivInv_halfMk, halfPairingWithNorms_halfMk]

/-- The simple generators pair to `δᵢⱼ cᵢ`. -/
@[simp]
theorem halfNilpotentPairing_generator_generator (i j : I) :
    p (halfGenerator χ hχ i) (halfGenerator χ' hχ' j) = if i = j then c i else 0 := by
  rw [halfNilpotentPairing_apply, halfEquivInv_generator,
    halfPairingWithNorms_generator_generator]

/-- Pairing with the unit on the left computes the augmentation. -/
@[simp]
theorem halfNilpotentPairing_one_left (y : Half χ' hχ') :
    p 1 y = halfAugmentation χ' hχ' y := by
  rw [halfNilpotentPairing_apply, map_one, halfPairingWithNorms_one_left]

/-- Pairing with the unit on the right computes the augmentation. -/
@[simp]
theorem halfNilpotentPairing_one_right (x : Half χ hχ) :
    p x 1 = halfAugmentation χ hχ x := by
  rw [halfNilpotentPairing_apply, halfPairingWithNorms_one_right, halfAugmentation_halfEquivInv]

/-- The rank-one value `p(θᵢ², θᵢ²) = (1 + χ'(i, i)) cᵢ²`. -/
theorem halfNilpotentPairing_generator_sq (i : I) :
    p (halfGenerator χ hχ i ^ 2) (halfGenerator χ' hχ' i ^ 2) = (1 + χ' i i) * c i ^ 2 := by
  rw [halfNilpotentPairing_apply, map_pow (halfEquivInv hχ hχ' hinv), halfEquivInv_generator, sq,
    halfPairingWithNorms_mul_generator_left, halfRemoveRight_mul, halfRemoveRight_generator]
  simp [halfScale_generator]
  ring

/-- The pairing vanishes on distinct multidegrees. -/
theorem halfNilpotentPairing_eq_zero_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν) {x : Half χ hχ}
    (hx : x ∈ ℋ μ) {y : Half χ' hχ'} (hy : y ∈ ℋ' ν) : p x y = 0 :=
  halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ' hχ' c h
    (halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hx) hy

/-- The pairing is nondegenerate when every simple-generator norm is a unit. -/
theorem halfNilpotentPairing_nondegenerate (hc : ∀ i, IsUnit (c i)) :
    (halfNilpotentPairing hχ hχ' hinv c).Nondegenerate := by
  have hp : p = (e).symm.toLinearEquiv.arrowCongr
      ((LinearEquiv.refl R _).arrowCongr (LinearEquiv.refl R R)) B' :=
    LinearMap.ext fun x => LinearMap.ext fun y => by simp [halfNilpotentPairing_apply]
  rw [hp]
  exact LinearMap.Nondegenerate.congr _ _ (halfPairingWithNorms_nondegenerate χ' hχ' c hc)

/-- **Degreewise nondegeneracy, left.** When the norms are units, an element of degree `ν` that
pairs to zero with the negative half in degree `ν` is zero. -/
theorem eq_zero_of_halfNilpotentPairing_eq_zero_of_mem_left (hc : ∀ i, IsUnit (c i)) {ν : I →₀ ℕ}
    {x : Half χ hχ} (hx : x ∈ ℋ ν) (h : ∀ y ∈ ℋ' ν, p x y = 0) : x = 0 := by
  have hex := (halfPairingWithNorms_restrict_nondegenerate χ' hχ' c hc ν).1
    ⟨e x, halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hx⟩
    fun y => by simpa [halfNilpotentPairing_apply] using h y y.property
  simpa using congrArg Subtype.val hex

/-- **Degreewise nondegeneracy, right.** When the norms are units, an element of the negative
half of degree `ν` that pairs to zero with the positive half in degree `ν` is zero. -/
theorem eq_zero_of_halfNilpotentPairing_eq_zero_of_mem_right (hc : ∀ i, IsUnit (c i))
    {ν : I →₀ ℕ} {y : Half χ' hχ'} (hy : y ∈ ℋ' ν) (h : ∀ x ∈ ℋ ν, p x y = 0) : y = 0 := by
  have hey := (halfPairingWithNorms_restrict_nondegenerate χ' hχ' c hc ν).2 ⟨y, hy⟩
    fun x => by
      simpa [halfNilpotentPairing_apply] using
        h _ (halfEquivInv_symm_mem_halfGradedPiece hχ hχ' hinv x.property)
  simpa using congrArg Subtype.val hey

variable (ψ ψ' : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = χ i j)
variable (hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j)
variable [Module.Projective R (Half χ hχ)] [Module.Projective R (Half χ' hχ')]

omit [Module.Projective R (Half χ hχ)] in
/-- **The pairing is adjoint to the coproduct of the negative half.**
`p(x x′, y) = Σ p(x, y₁) p(x′, y₂)`, where `r₋(y) = Σ y₁ ⊗ y₂`. -/
theorem halfNilpotentPairing_mul_left (x x' : Half χ hχ) (y : Half χ' hχ') :
    p (x * x') y = LinearMap.mul' R R
      (TensorProduct.map (p x) (p x') (halfComul χ' hχ' ψ' hψ' y).toTensorProduct) := by
  rw [halfNilpotentPairing_apply, map_mul, halfPairingWithNorms_mul_left χ' hχ' c ψ' hψ']
  induction (halfComul χ' hχ' ψ' hψ' y).toTensorProduct using TensorProduct.inductionOn with
  | tmul a b => simp [halfNilpotentPairing_apply, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Module.Projective R (Half χ hχ)] [Module.Projective R (Half χ' hχ')] in
include hψ' in
/-- The homogeneous case of `halfNilpotentPairing_mul_right`: on `a ⊗ b` with `a, b` of degrees
`μ, ν`, both sides vanish unless `(μ, ν) = (n, m)`, where the braiding scalars cancel. -/
private theorem mul_right_tmul_of_mem {m n μ ν : I →₀ ℕ} {y y' : Half χ' hχ'}
    (hy : y ∈ ℋ' m) (hy' : y' ∈ ℋ' n) {a b : Half χ hχ} (ha : a ∈ ℋ μ) (hb : b ∈ ℋ ν) :
    ψ m n * LinearMap.BilinForm.tmul B' B' (y ⊗ₜ[R] y')
        (halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ' (tmul ℋ ℋ ψ a b)).toTensorProduct =
      LinearMap.mul' R R (TensorProduct.map ((halfNilpotentPairing hχ hχ' hinv c).flip y')
        ((halfNilpotentPairing hχ hχ' hinv c).flip y) (tmul ℋ ℋ ψ a b).toTensorProduct) := by
  have hsymm := (isSymm_halfPairingWithNorms χ' hχ' c).eq
  simp only [halfBraidedFlip_tmul_of_mem hχ hχ' hinv ψ ψ' hψ hψ' ha hb, toTensorProduct_smul,
    toTensorProduct_tmul, map_smul, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
    halfNilpotentPairing_apply, hsymm y, hsymm y']
  by_cases h : μ = n ∧ ν = m
  · obtain ⟨rfl, rfl⟩ := h
    rw [← mul_assoc, AddChar.apply_swap_mul_apply_eq_one_of_mul_eq_one hχ hinv hψ hψ' μ ν, one_mul,
      mul_comm]
  · have ha' := halfEquivInv_mem_halfGradedPiece hχ hχ' hinv ha
    have hb' := halfEquivInv_mem_halfGradedPiece hχ hχ' hinv hb
    rcases not_and_or.mp h with h | h
    · simp [halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ' hχ' c h ha' hy']
    · simp [halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ' hχ' c h hb' hy]

omit [Module.Projective R (Half χ' hχ')] in
/-- **The pairing is adjoint to the coproduct of the positive half.** For homogeneous `y, y′` of
degrees `m, n`, `χ(m, n) p(x, y y′) = Σ p(x₁, y′) p(x₂, y)`, where `r₊(x) = Σ x₁ ⊗ x₂`. -/
theorem halfNilpotentPairing_mul_right (x : Half χ hχ) {m n : I →₀ ℕ} {y y' : Half χ' hχ'}
    (hy : y ∈ ℋ' m) (hy' : y' ∈ ℋ' n) :
    ψ m n * p x (y * y') = LinearMap.mul' R R
      (TensorProduct.map ((halfNilpotentPairing hχ hχ' hinv c).flip y')
        ((halfNilpotentPairing hχ hχ' hinv c).flip y)
        (halfComul χ hχ ψ hψ x).toTensorProduct) := by
  have : Module.Projective R (Half χ' hχ') :=
    .of_equiv' (halfEquivInv hχ hχ' hinv).toLinearEquiv
  let ψ' := AddChar.finsuppBichar χ'
  have hψ' : ∀ i j, ψ' (Finsupp.single i 1) (Finsupp.single j 1) = χ' i j :=
    AddChar.finsuppBichar_single_single χ'
  rw [halfNilpotentPairing_apply, (isSymm_halfPairingWithNorms χ' hχ' c).eq,
    halfPairingWithNorms_mul_left χ' hχ' c ψ' hψ', halfComul_halfEquivInv hχ hχ' hinv ψ ψ' hψ hψ']
  have h := LinearMap.congr_fun (linearMap_ext_of_mem ℋ ℋ ψ
    (f := LinearMap.mulLeft R (ψ m n) ∘ₗ LinearMap.BilinForm.tmul B' B' (y ⊗ₜ[R] y') ∘ₗ
      (ofLinearEquiv ℋ' ℋ' ψ').symm.toLinearMap ∘ₗ
      (halfBraidedFlip hχ hχ' hinv ψ ψ' hψ hψ').toLinearMap)
    (g := LinearMap.mul' R R ∘ₗ TensorProduct.map ((halfNilpotentPairing hχ hχ' hinv c).flip y')
      ((halfNilpotentPairing hχ hχ' hinv c).flip y) ∘ₗ (ofLinearEquiv ℋ ℋ ψ).symm.toLinearMap)
    fun _ _ a ha b hb => by
      simpa using mul_right_tmul_of_mem hχ hχ' hinv c ψ ψ' hψ hψ' hy hy' ha hb)
    (halfComul χ hχ ψ hψ x)
  simpa using h

end TauCeti
