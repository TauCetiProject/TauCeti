/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Whittaker functions and block matrices for the local Rankin–Selberg integrals

Let `F` be a local field with a nontrivial additive character `ψ`, and `N_n ⊆ GLₙ(F)` the
upper-unitriangular matrices. The local Rankin–Selberg integral of `GLₙ × GLₘ` pairs a function `W`
on `GLₙ(F)` with a function `W'` on `GLₘ(F)`, where `W(u g) = ψ_n(u) W(g)` and
`W'(u g) = ψ_m⁻¹(u) W'(g)` for the character `ψ_n(u) = ψ(u₁₂ + ⋯ + u_{n-1,n})`, over the matrices
`[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` with `g ∈ N_m \ GLₘ(F)` and `x` a `j × m` matrix. This file
collects these ingredients. The integrals are in
`TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank` and
`TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank`.

## Main definitions

* `TauCeti.RankinSelberg.blockEmbedding`: the matrix `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]`.
* `TauCeti.RankinSelberg.IsWhittakerFunction ψ W`: the equivariance `W(u g) = ψ_n(u) W(g)`.
* `TauCeti.RankinSelberg.absDet`: the homomorphism `g ↦ |det g|`.
* `TauCeti.RankinSelberg.UnipotentQuotient`: the space `N_n \ GLₙ(F)`.

## Main results

* `TauCeti.RankinSelberg.stabilizeGL_mul_blockEmbedding`,
  `TauCeti.RankinSelberg.blockEmbedding_mul_stabilizeGL`: multiplying the block matrix by
  `diag(k, I)` on the left and on the right.
* `TauCeti.RankinSelberg.IsWhittakerFunction.mul_apply_mul`: since the characters of `W` and `W'`
  are opposite, `W(diag(g', I) g) W'(g')` depends only on `N_m g'`.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 6 and 8.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464.
-/

public section
noncomputable section

open Matrix MeasureTheory Measure

open scoped NNReal

namespace TauCeti.RankinSelberg

/-! ### The block embedding -/

section BlockEmbedding

variable {R : Type*} [Ring R] {m j n : ℕ}

/-- The block embedding of the Rankin–Selberg integrals: for `m + j ≤ n`, the invertible `n × n`
matrix `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` of `g ∈ GLₘ(R)` and a `j × m` matrix `x`
(`coe_blockEmbedding_apply` gives the entries). -/
def blockEmbedding (h : m + j ≤ n) (g : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) :
    GL (Fin n) R :=
  stabilizeGL R h (finSumFinEquiv.reindexGL R (fromBlocksGL (g, 1) * lowerBlockGL x))

theorem blockEmbedding_def (h : m + j ≤ n) (g : GL (Fin m) R) (x : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x =
      stabilizeGL R h (finSumFinEquiv.reindexGL R (fromBlocksGL (g, 1) * lowerBlockGL x)) :=
  (rfl)

/-- The entries of `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]`. -/
theorem coe_blockEmbedding_apply (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) (a b : Fin n) :
    (blockEmbedding h g x : Matrix (Fin n) (Fin n) R) a b =
      if hb : (b : ℕ) < m then
        if ha : (a : ℕ) < m then g ⟨a, ha⟩ ⟨b, hb⟩
        else if ha' : (a : ℕ) < m + j then x ⟨a - m, by omega⟩ ⟨b, hb⟩ else 0
      else (1 : Matrix (Fin n) (Fin n) R) a b := by
  rw [blockEmbedding_def, coe_stabilizeGL_apply]
  by_cases hab : (a : ℕ) < m + j ∧ (b : ℕ) < m + j
  · rw [dite_eq_left hab]
    obtain ⟨i, hi⟩ := finSumFinEquiv.surjective ⟨a, hab.1⟩
    obtain ⟨l, hl⟩ := finSumFinEquiv.surjective ⟨b, hab.2⟩
    have hi' := congrArg Fin.val hi
    have hl' := congrArg Fin.val hl
    rw [← hi, ← hl, Equiv.coe_reindexGL]
    rcases i with i | i <;> rcases l with l | l <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd] at hi' hl'
    · simp [← hi', ← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · rw [one_apply_ne (Fin.ne_of_val_ne (by omega) : a ≠ b)]
      simp [← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · simp [← hi', ← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
    · have hil : (1 : Matrix (Fin n) (Fin n) R) a b = (1 : Matrix (Fin j) (Fin j) R) i l := by
        rw [Matrix.one_apply, Matrix.one_apply]
        exact if_congr (by rw [Fin.ext_iff, Fin.ext_iff]; omega) rfl rfl
      rw [hil]
      simp [← hl', coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply]
  · rw [dite_eq_right hab]
    by_cases hb : (b : ℕ) < m
    · have ha : ¬ (a : ℕ) < m + j := fun ha ↦ hab ⟨ha, by omega⟩
      rw [dite_eq_left hb, dite_eq_right (by omega), dite_eq_right ha, one_apply_ne (by omega)]
    · rw [dite_eq_right hb]

/-- For `x = 0`, and in particular for `j = 0`, the block embedding is `g ↦ diag(g, I)`. -/
@[simp]
theorem blockEmbedding_zero (h : m + j ≤ n) (g : GL (Fin m) R) :
    blockEmbedding h g 0 = stabilizeGL R ((Nat.le_add_right m j).trans h) g := by
  rw [blockEmbedding_def, lowerBlockGL_zero, mul_one, ← stabilizeGL_eq_reindexGL_fromBlocksGL,
    stabilizeGL_stabilizeGL]

/-- Left multiplication by `diag(u, I)` multiplies `g` by `u` and leaves `x` unchanged. -/
theorem stabilizeGL_mul_blockEmbedding (h : m + j ≤ n) (u g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    stabilizeGL R ((Nat.le_add_right m j).trans h) u * blockEmbedding h g x =
      blockEmbedding h (u * g) x := by
  rw [← blockEmbedding_zero h u, blockEmbedding_def, blockEmbedding_def, blockEmbedding_def,
    lowerBlockGL_zero, mul_one, ← map_mul, ← map_mul, ← mul_assoc, ← map_mul, Prod.mk_mul_mk,
    one_mul]

/-- Right multiplication by `diag(k, I)` multiplies both `g` and `x` by `k`. -/
theorem blockEmbedding_mul_stabilizeGL (h : m + j ≤ n) (g k : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x * stabilizeGL R ((Nat.le_add_right m j).trans h) k =
      blockEmbedding h (g * k) (x * (k : Matrix (Fin m) (Fin m) R)) := by
  have key : (lowerBlockGL x : GL (Fin m ⊕ Fin j) R) * fromBlocksGL (k, 1) =
      fromBlocksGL (k, 1) * lowerBlockGL (x * (k : Matrix (Fin m) (Fin m) R)) := by
    ext1
    simp [coe_lowerBlockGL, coe_fromBlocksGL, fromBlocks_multiply]
  rw [← blockEmbedding_zero h k, blockEmbedding_def, blockEmbedding_def, blockEmbedding_def,
    lowerBlockGL_zero, mul_one, ← map_mul, ← map_mul, mul_assoc, key, ← mul_assoc, ← map_mul,
    Prod.mk_mul_mk, one_mul]

/-- Right multiplication by the lower unipotent matrix of `y` translates `x` by `y`. -/
theorem blockEmbedding_mul_blockEmbedding_one (h : m + j ≤ n) (g : GL (Fin m) R)
    (x y : Matrix (Fin j) (Fin m) R) :
    blockEmbedding h g x * blockEmbedding h 1 y = blockEmbedding h g (x + y) := by
  rw [blockEmbedding_def, blockEmbedding_def, blockEmbedding_def, ← Prod.one_eq_mk, map_one,
    one_mul, ← map_mul, ← map_mul, mul_assoc, lowerBlockGL_add]

@[simp]
theorem det_blockEmbedding {R : Type*} [CommRing R] (h : m + j ≤ n) (g : GL (Fin m) R)
    (x : Matrix (Fin j) (Fin m) R) :
    GeneralLinearGroup.det (blockEmbedding h g x) = GeneralLinearGroup.det g := by
  rw [blockEmbedding_def, det_stabilizeGL, Equiv.det_reindexGL, map_mul,
    GeneralLinearGroup.det_fromBlocksGL]
  ext
  simp [coe_lowerBlockGL]

end BlockEmbedding

/-! ### Whittaker functions -/

section Whittaker

variable {R : Type*} [Ring R] {n : ℕ}

/-- A function `W` on `GLₙ₊₁(R)` is a *Whittaker function* for the additive character `ψ` if
`W(u g) = ψ(u₀₁ + u₁₂ + ⋯) W(g)` for upper-unitriangular `u`. No smoothness, growth condition or
representation is involved. -/
def IsWhittakerFunction (ψ : AddChar R ℂ) (W : GL (Fin (n + 1)) R → ℂ) : Prop :=
  ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R),
    W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g

variable {ψ : AddChar R ℂ} {W : GL (Fin (n + 1)) R → ℂ}

theorem isWhittakerFunction_iff : IsWhittakerFunction ψ W ↔
    ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R),
      W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g :=
  Iff.rfl

/-- For a character `ψ` with values in `ℂˣ`, the Whittaker functions are the elements of the
representation of `GLₙ₊₁(R)` coinduced from the character of the upper-unitriangular subgroup. In
particular the functions in a Whittaker model of a representation are Whittaker functions. -/
theorem isWhittakerFunction_iff_mem_coindV {ψ : AddChar R ℂˣ} :
    IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ) W ↔
      W ∈ Representation.coindV (upperUnitriangularGroup (Fin (n + 1)) R).subtype
        (Representation.ofLinearCharacter (UpperUnitriangularGroup.adjacentChar ψ 1)) := by
  simp [isWhittakerFunction_iff, Representation.mem_coindV]

/-- Right translates of a Whittaker function are Whittaker functions for the same character. -/
theorem IsWhittakerFunction.comp_mul_right (hW : IsWhittakerFunction ψ W)
    (k : GL (Fin (n + 1)) R) : IsWhittakerFunction ψ fun g ↦ W (g * k) := fun u g ↦ by
  dsimp only
  rw [mul_assoc, hW]

theorem IsWhittakerFunction.add {W' : GL (Fin (n + 1)) R → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ W') : IsWhittakerFunction ψ (W + W') := fun u g ↦ by
  rw [Pi.add_apply, Pi.add_apply, hW, hW', mul_add]

theorem IsWhittakerFunction.const_smul (hW : IsWhittakerFunction ψ W) (c : ℂ) :
    IsWhittakerFunction ψ (c • W) := fun u g ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, hW, mul_smul_comm]

/-- **Opposite characters cancel**: for `W` on `GLₙ₊₁` with character `ψ` and `W'` on `GLₘ₊₁` with
character `ψ⁻¹`, the product `W(diag(g', I) g) W'(g')` depends only on the coset `N g'`. -/
theorem IsWhittakerFunction.mul_apply_mul {m : ℕ} {W' : GL (Fin (m + 1)) R → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W')
    (h : m + 1 ≤ n + 1) (u : upperUnitriangularGroup (Fin (m + 1)) R)
    (g : GL (Fin (n + 1)) R) (g' : GL (Fin (m + 1)) R) :
    W (stabilizeGL R h u * g) * W' (u * g') = W g * W' g' := by
  have hu := hW ⟨_, stabilizeGL_mem_upperUnitriangularGroup h u.property⟩ g
  rw [UpperUnitriangularGroup.adjacentChar_stabilizeGL] at hu
  rw [hu, hW', mul_mul_mul_comm, UpperUnitriangularGroup.adjacentChar_mul_adjacentChar_inv,
    one_mul]

/-- Left multiplication by an upper-unitriangular matrix does not change the last row. -/
theorem row_last_coe_mul (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R) :
    ((u * g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).row (Fin.last n) =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R).row (Fin.last n) := by
  have hu : ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R).row (Fin.last n) =
      Pi.single (Fin.last n) 1 := by
    funext i
    rcases (Fin.le_last i).lt_or_eq with hi | rfl
    · rw [Pi.single_eq_of_ne hi.ne]
      exact UpperUnitriangularGroup.isUpperTriangular u hi
    · rw [Pi.single_eq_same]
      exact UpperUnitriangularGroup.apply_diag u _
  rw [Units.val_mul, Matrix.row_mul_eq_vecMul_row, hu, Matrix.single_one_vecMul]

end Whittaker

/-! ### The modulus of the determinant and the quotient by the unipotent matrices -/

section Modulus

variable (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  (n : ℕ)

/-- The modulus of the determinant, `g ↦ |det g|`, where `|·|` is the module of `F`: the factor by
which multiplication scales additive Haar measure. This is the normalized absolute value of a
nonarchimedean local field, the usual one of `ℝ`, and `z ↦ ‖z‖ ^ 2` on `ℂ`. -/
def absDet : GL (Fin n) F →* ℝ≥0 := (distribHaarChar F).comp GeneralLinearGroup.det

variable {F n}

theorem absDet_apply (g : GL (Fin n) F) :
    absDet F n g = distribHaarChar F (GeneralLinearGroup.det g) :=
  (rfl)

theorem absDet_pos (g : GL (Fin n) F) : 0 < absDet F n g := distribHaarChar_pos

theorem coe_absDet_ne_zero (g : GL (Fin n) F) : ((absDet F n g : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 (absDet_pos g).ne')

@[simp]
theorem absDet_blockEmbedding {m j : ℕ} (h : m + j ≤ n) (g : GL (Fin m) F)
    (x : Matrix (Fin j) (Fin m) F) : absDet F n (blockEmbedding h g x) = absDet F m g := by
  rw [absDet_apply, absDet_apply, det_blockEmbedding]

@[simp]
theorem absDet_coe_upperUnitriangularGroup (u : upperUnitriangularGroup (Fin n) F) :
    absDet F n u = 1 := by
  rw [absDet_apply, show GeneralLinearGroup.det (u : GL (Fin n) F) = 1 from
    Units.ext (UpperUnitriangularGroup.isUpperUnitriangular u).det_eq_one, map_one]

theorem absDet_mul_cpow (g k : GL (Fin n) F) (s : ℂ) :
    ((absDet F n (g * k) : ℝ) : ℂ) ^ s =
      ((absDet F n g : ℝ) : ℂ) ^ s * ((absDet F n k : ℝ) : ℂ) ^ s := by
  rw [map_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (NNReal.coe_nonneg _)]

end Modulus

/-- The quotient `N \ GLₙ(F)` by the upper-unitriangular matrices, acting by left multiplication.
`GLₙ(F)` acts on it by right translation, `N x ↦ N (x g)`, written `MulOpposite.op g • q`. -/
abbrev UnipotentQuotient (F : Type*) [Field F] (n : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (upperUnitriangularGroup (Fin n) F) (GL (Fin n) F)

end TauCeti.RankinSelberg
