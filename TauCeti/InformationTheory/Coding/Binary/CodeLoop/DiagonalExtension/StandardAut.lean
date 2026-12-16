/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Representation

/-!
# The standard automorphisms of a code loop on the monomial module of its diagonal extension

Let `θ` be a factor set of a binary linear code `C`, with code loop `P = CodeLoop θ`, and let `Q`
be the diagonal extension of `P`, with its monomial representation on the functions on `C`
(`TauCeti.BinaryCode.CodeLoop.DiagonalExtension.representation`). In that representation the
basis function `e_c` at the codeword `c` stands for the loop element `(+, c)` above `c`, and
`-e_c` for the loop element `(-, c)`, so that the module is spanned by the loop, with the sign of
the loop identified with the scalar `-1`. An automorphism of the loop that fixes the signs
therefore acts on the module. This file constructs that action for the standard automorphisms of
the loop (`TauCeti.BinaryCode.CodeLoop.standardAut`), the automorphisms `f` above a coordinate
permutation `e` preserving the code: the operator of `f` sends

`e_c ↦ (-1) ^ s • e_{e • c}`, where `f (+, c) = (s, e • c)`.

The operators form a representation of the group of standard automorphisms by signed
permutations of the basis functions (the signed coordinate changes `TauCeti.signedEquiv` of the
functions on the code), and they intertwine the monomial representation of `Q` with
its twist by the action of the standard automorphisms on `Q`: writing `T_p` for the operator of a
standard automorphism `p` and `ρ` for the monomial representation,

`T_p * ρ g = ρ (p • g) * T_p` for every `g` in `Q`.

When `2` is not a zero divisor this property determines `T_p` up to a scalar. The diagonal
automorphism of a linear form `δ`, which acts on `Q` as conjugation by `x_δ`, has the operator of
`x_δ`. Suppose that the coordinate permutations preserving the code act faithfully on the
codewords. Then the representation is faithful when `2 ≠ 0` in the coefficient ring, and when the
coefficient ring is nontrivial the diagonal automorphisms are the only standard automorphisms
whose operator is an operator of `Q`.

For the Parker loop, the code loop of the extended binary Golay code, the monomial module is the
module `4096_x` of Conway's group `Q_x`, and the operators of this file are the action on it of
the group `2 ^ 12 . M₂₄` of standard automorphisms: the action of Conway's elements `x_π` on
that module.

## Main definitions

* `TauCeti.BinaryCode.CodeLoop.standardAutRepresentation`: the representation of the standard
  automorphisms of a code loop on the functions on the code.

## Main results

The following are in the namespace `TauCeti.BinaryCode.CodeLoop`.

* `standardAutRepresentation_eq_signedEquiv`: the operator of a standard automorphism is a signed
  coordinate change of the functions on the code.
* `standardAutRepresentation_single`: the action on the basis functions.
* `standardAutRepresentation_mul_representation`, `DiagonalExtension.representation_smul`: the
  operator of a standard automorphism `p` intertwines the monomial representation of the diagonal
  extension with its twist by `p`.
* `exists_smul_standardAutRepresentation_eq_of_forall_mul_representation_eq`: an operator with
  that intertwining property is a scalar multiple of the operator of `p`, when `2` is not a zero
  divisor.
* `standardAutRepresentation_diagonalStandardAut`: the diagonal automorphism of a linear form `δ`
  has the operator of the element `x_δ`.
* `standardAutRepresentation_dotProduct_standardAutRepresentation`: the standard bilinear form is
  invariant.
* `standardAutRepresentation_injective`: the representation is faithful when `2 ≠ 0` and the
  coordinate permutations preserving the code act faithfully on the codewords.
* `standardAutRepresentation_mem_range_representation_iff`: over a nontrivial ring and when the
  coordinate permutations preserving the code act faithfully on the codewords, the operator of a
  standard automorphism is an operator of the diagonal extension exactly for the diagonal
  automorphisms.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540, for the elements `x_π` of the standard automorphisms `π` of the Parker loop and
  their action on the module spanned by the loop.
* M. Seysen, *A computer-friendly construction of the monster*, arXiv:2002.10921, for the action
  of the generators `x_π` on the module `4096_x`.
-/

public section

namespace TauCeti.BinaryCode.CodeLoop

open Matrix Module DiagonalExtension

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

section CommRing

variable (R : Type*) [CommRing R] (θ : LoopFactorSet C)

/-- The **representation of the standard automorphisms** of a code loop on the functions on the
code. The basis function `e_c` at the codeword `c` stands for the loop element `(+, c)`, and a
standard automorphism `f` above the coordinate permutation `e` sends it to the basis function at
`e • c` with the sign of `f (+, c)`: a function `φ` on the code goes to the function
`c ↦ (-1) ^ s • φ (e⁻¹ • c)`, for `s` the sign of `f (+, e⁻¹ • c)`. The operator is the signed
coordinate change `TauCeti.signedEquiv` along `e` with these signs. For the Parker loop this is
the action of Conway's elements `x_π` on the module `4096_x`. -/
def standardAutRepresentation : Representation R (standardAut θ) (C → R) where
  toFun p := (signedEquiv (R := R) (fun c ↦ (-1 : ℤˣ) ^ (p.val.1 ⟨0, c⟩).sign)
    (MulAction.toPerm p.val.2)).toLinearMap
  map_one' := LinearMap.ext fun φ ↦ funext fun c ↦ by simp
  map_mul' p q := LinearMap.ext fun φ ↦ funext fun c ↦ by
    -- The sign of the composite at a codeword is the sum of the signs of the two factors, the
    -- second taken at the image of the codeword under the first.
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, MulAut.mul_apply, _root_.mul_inv_rev,
      mul_smul, mul_apply_eq_comp, LinearEquiv.coe_toLinearMap, signedEquiv_apply,
      MulAction.toPerm_symm_apply,
      sign_apply_of_apply_ofSign _ (standardAut_apply_ofSign p) (q.val.1 _),
      word_standardAut_apply, smul_inv_smul, uzpow_add, Units.val_mul, Int.cast_mul, mul_assoc]
    exact mul_left_comm _ _ _

variable {θ} in
/-- The operator of a standard automorphism `f` above the coordinate permutation `e` is the
signed coordinate change of the functions on the code that relabels the codewords along `e`, with
the sign of the image under `f` of the element of sign zero above each codeword. -/
theorem standardAutRepresentation_eq_signedEquiv (p : standardAut θ) :
    standardAutRepresentation R θ p =
      (signedEquiv (R := R) (fun c ↦ (-1 : ℤˣ) ^ (p.val.1 ⟨0, c⟩).sign)
        (MulAction.toPerm p.val.2)).toLinearMap :=
  (rfl)

variable {θ} in
/-- The operator of a standard automorphism `f` above the coordinate permutation `e` sends a
function `φ` on the code to the function `c ↦ (-1) ^ s • φ (e⁻¹ • c)`, where `s` is the sign of
the image under `f` of the element of sign zero above `e⁻¹ • c`. -/
theorem standardAutRepresentation_apply (p : standardAut θ) (φ : C → R) (c : C) :
    standardAutRepresentation R θ p φ c =
      (-1 : ℤˣ) ^ (p.val.1 ⟨0, p.val.2⁻¹ • c⟩).sign • φ (p.val.2⁻¹ • c) := by
  rw [standardAutRepresentation_eq_signedEquiv, LinearEquiv.coe_toLinearMap, signedEquiv_apply,
    MulAction.toPerm_symm_apply, Units.smul_def, zsmul_eq_mul]

variable {θ} in
/-- **The standard automorphisms on the basis functions**: the operator of a standard
automorphism `f` above the coordinate permutation `e` sends the basis function at the codeword
`c` to the basis function at `e • c`, with the sign of the image under `f` of the element of sign
zero above `c`. -/
theorem standardAutRepresentation_single [DecidableEq C] (p : standardAut θ) (c : C) (r : R) :
    standardAutRepresentation R θ p (Pi.single c r) =
      Pi.single (p.val.2 • c) ((-1 : ℤˣ) ^ (p.val.1 ⟨0, c⟩).sign • r) := by
  calc standardAutRepresentation R θ p (Pi.single c r)
    _ = (fun d ↦ (-1 : ℤˣ) ^ (p.val.1 ⟨0, d⟩).sign • (Pi.single c r : C → R) d) ∘
          (MulAction.toPerm p.val.2).symm :=
      funext fun u ↦ standardAutRepresentation_apply R p _ u
    _ = Pi.single (p.val.2 • c) ((-1 : ℤˣ) ^ (p.val.1 ⟨0, c⟩).sign • r) := by
      rw [← Pi.single_op (fun d (x : R) ↦ (-1 : ℤˣ) ^ (p.val.1 ⟨0, d⟩).sign • x)
        (fun _ ↦ smul_zero _), Pi.single_comp_equiv, Equiv.symm_symm, MulAction.toPerm_apply]

variable {θ} in
/-- **The operator of a standard automorphism intertwines the monomial representation of the
diagonal extension with its twist by the automorphism**: for a standard automorphism `p` with
operator `T_p` and an element `g` of the diagonal extension, `T_p * ρ g = ρ (p • g) * T_p`. -/
theorem standardAutRepresentation_mul_representation (p : standardAut θ)
    (g : DiagonalExtension θ) :
    standardAutRepresentation R θ p * representation R θ g =
      representation R θ (p • g) * standardAutRepresentation R θ p := by
  refine LinearMap.ext fun φ ↦ funext fun c ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, c = p.val.2 • u := ⟨p.val.2⁻¹ • c, (smul_inv_smul _ _).symm⟩
  -- The two signs agree because the automorphism of the loop preserves the product of the
  -- elements of sign zero above the codeword below `g` and above the codeword that is moved.
  have h := sign_standardAut_apply_add p g.loop.word (u + g.loop.word)
  have hu : g.loop.word + (u + g.loop.word) = u := by
    rw [add_left_comm, ZModModule.add_self, add_zero]
  rw [hu] at h
  simp only [mul_apply_eq_comp, standardAutRepresentation_apply, representation_apply,
    smul_loop, smul_form, word_standardAut_apply,
    sign_apply_of_apply_ofSign _ (standardAut_apply_ofSign p) g.loop, ← smul_add, inv_smul_smul,
    LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
  rw [smul_smul, smul_smul, ← uzpow_add, ← uzpow_add, h]
  congr 2
  grind

variable {θ} in
/-- **The twist of the monomial representation by a standard automorphism**: the operator of the
image `p • g` of an element `g` of the diagonal extension under a standard automorphism `p` is
the conjugate of the operator of `g` by the operator of `p`. -/
theorem DiagonalExtension.representation_smul (p : standardAut θ) (g : DiagonalExtension θ) :
    representation R θ (p • g) = standardAutRepresentation R θ p * representation R θ g *
      standardAutRepresentation R θ p⁻¹ := by
  rw [standardAutRepresentation_mul_representation, mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    mul_one]

variable {θ} in
/-- **The operator of a standard automorphism is determined up to a scalar by its intertwining
property**, over a commutative ring in which `2` is not a zero divisor: an endomorphism `T` of
the functions on the code with `T * ρ g = ρ (p • g) * T` for every element `g` of the diagonal
extension is a scalar multiple of the operator of the standard automorphism `p`. -/
theorem exists_smul_standardAutRepresentation_eq_of_forall_mul_representation_eq
    (h2 : IsLeftRegular (2 : R)) (p : standardAut θ) {T : Module.End R (C → R)}
    (hT : ∀ g, T * representation R θ g = representation R θ (p • g) * T) :
    ∃ a : R, a • standardAutRepresentation R θ p = T := by
  -- The composite of `T` with the operator of the inverse of `p` commutes with the monomial
  -- representation, so it is a scalar.
  obtain ⟨a, ha⟩ := exists_smul_one_eq_of_forall_commute_representation R θ h2
    (T := standardAutRepresentation R θ p⁻¹ * T) fun g ↦ by
      rw [commute_iff_eq, mul_assoc, hT, ← mul_assoc, standardAutRepresentation_mul_representation,
        inv_smul_smul, mul_assoc]
  have hp : standardAutRepresentation R θ p * standardAutRepresentation R θ p⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨a, ?_⟩
  rw [← one_mul T, ← hp, mul_assoc, ← ha, mul_smul_comm, mul_one]

/-- **The diagonal automorphism of a linear form `δ` has the operator of the element `x_δ`** of
the diagonal extension: both multiply a function on the code by the sign `(-1) ^ δ(c)` at the
codeword `c`. -/
@[simp]
theorem standardAutRepresentation_diagonalStandardAut
    (χ : Multiplicative (Module.Dual (ZMod 2) C)) :
    standardAutRepresentation R θ (diagonalStandardAut θ χ) = representation R θ (ofForm θ χ) :=
  LinearMap.ext fun φ ↦ funext fun c ↦ by simp [standardAutRepresentation_apply]

variable {θ} in
/-- The representation of the standard automorphisms of a code loop preserves the standard
bilinear form on the functions on the code: its operators are signed permutations of the basis
functions. -/
theorem standardAutRepresentation_dotProduct_standardAutRepresentation [Fintype C]
    (p : standardAut θ) (φ₁ φ₂ : C → R) :
    standardAutRepresentation R θ p φ₁ ⬝ᵥ standardAutRepresentation R θ p φ₂ = φ₁ ⬝ᵥ φ₂ := by
  rw [standardAutRepresentation_eq_signedEquiv, LinearEquiv.coe_toLinearMap, dotProduct_signedEquiv]

/-- **The representation of the standard automorphisms of a code loop is faithful** over a
commutative ring in which `2 ≠ 0`, when the coordinate permutations preserving the code act
faithfully on the codewords. -/
theorem standardAutRepresentation_injective [NeZero (2 : R)]
    [FaithfulSMul (permutationAut C) C] :
    Function.Injective (standardAutRepresentation R θ) := by
  refine (injective_iff_map_eq_one _).mpr fun p hp ↦ ?_
  -- A standard automorphism with trivial operator fixes the operators of the diagonal extension,
  -- which is represented faithfully, so it acts trivially on the diagonal extension.
  refine FaithfulSMul.eq_of_smul_eq_smul fun g : DiagonalExtension θ ↦ ?_
  have h := standardAutRepresentation_mul_representation R p g
  rw [hp, one_mul, mul_one] at h
  rw [one_smul]
  exact (representation_injective R θ h).symm

variable {θ} in
/-- **The standard automorphisms whose operator is an operator of the diagonal extension are the
diagonal automorphisms**, over a nontrivial commutative ring and when the coordinate permutations
preserving the code act faithfully on the codewords: an operator of the diagonal extension
translates the basis functions by a codeword, and a coordinate permutation that translates the
codewords is the identity. -/
theorem standardAutRepresentation_mem_range_representation_iff [Nontrivial R]
    [FaithfulSMul (permutationAut C) C] {p : standardAut θ} :
    standardAutRepresentation R θ p ∈ Set.range (representation R θ) ↔
      p ∈ (diagonalStandardAut θ).range := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · -- Both operators move the basis function at `c` to a basis function up to sign, so the
    -- coordinate permutation below `p` translates the codewords by the codeword below `g`,
    have h (c : C) : p.val.2 • c = c + g.loop.word := by
      have h1 := LinearMap.congr_fun hg (Pi.single c 1)
      rw [representation_single, standardAutRepresentation_single, Pi.single_eq_single_iff] at h1
      exact (h1.resolve_right fun h0 ↦ (smul_ne_zero_iff_ne _).mpr one_ne_zero h0.1).1.symm
    -- which vanishes because the permutation fixes the zero codeword.
    have hw : g.loop.word = 0 := by simpa using (h 0).symm
    rw [range_diagonalStandardAut, MonoidHom.mem_ker, standardAutToPermutationAut_apply]
    refine FaithfulSMul.eq_of_smul_eq_smul fun c : C ↦ ?_
    rw [h c, hw, add_zero, one_smul]
  · rintro ⟨χ, rfl⟩
    exact ⟨ofForm θ χ, (standardAutRepresentation_diagonalStandardAut R θ χ).symm⟩

end CommRing

end TauCeti.BinaryCode.CodeLoop
