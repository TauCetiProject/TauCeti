/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
import TauCeti.Data.Fin.Basic
import TauCeti.LowDimTopology.Bordered.TypeA.Homology
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Filling knot complements with solid tori

By the pairing theorem of bordered Floer homology, gluing a solid torus to the complement of a knot
`K` in `S³` gives a closed three-manifold `Y` with `HF̂(Y)` the homology of the box tensor product
of the type `A` module of the solid torus with the type `D` structure of the complement. This file
pairs the type `D` structures `TauCeti.SimplifiedKnotComplex.typeD` of
`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic`, built from simplified arrow data with
framing `n`, with the two solid-torus modules of `TauCeti.LowDimTopology.Bordered.Torus.TypeA`:

* `M_∞ = TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA`, with `m_{k+3}(x, ρ₃, ρ₂₃, …, ρ₂₃, ρ₂) = x`,
  whose pairing with the solid-torus chains gives `HF̂(S³)` in every framing; filling the knot
  complement with it gives back `S³`;
* `M₀ = TauCeti.StrandsAlgebra.torusRho₂Rho₁TypeA`, with `m_{k+3}(x, ρ₂, ρ₁₂, …, ρ₁₂, ρ₁) = x`,
  whose pairing with the solid-torus chain of framing `-(p + 1)` gives `HF̂(L(p + 1, 1))`; filling
  the knot complement with it gives the surgery `S³_n(K)`.

Both computations rest on `TauCeti.StrandsAlgebra.typeABoxDifferential_threePointTypeA_apply`: the
box tensor differential with such a module is the right action of `∑ₖ p * q ^ k * r` on row
vectors, for the matrices `p`, `q`, `r` of coordinates of the coefficients along the three chords
the module reads, and it squares to zero once `p * q ^ K = 0`, without any boundedness hypothesis
(`TauCeti.StrandsAlgebra.typeABoxDifferential_threePointTypeA_comp_self_eq_zero`).

**The filling with `M_∞`.** The generators of `M_∞ ⊠ N` are the basis `ξ` of the knot complex
(`TauCeti.SimplifiedKnotComplex.mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff`). The only
contributing paths enter a horizontal chain `λ₀, …, λ_{ℓ-1}` along `ρ₃` and leave it along `ρ₂`, so
in the horizontally simplified basis `η` the differential is `∂ η s = η t` for every horizontal
arrow `η s → η t` of positive length
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`): the box
tensor product is the horizontal complex. When the horizontal arrows have injective sources and
targets, its homology has dimension `|G| - 2 |H|`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card`), and
it is `1`, the rank of `HF̂(S³)`, when the arrows pair off every basis element other than `η₀`,
whatever the framing
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`).

**The filling with `M₀`.** Away from the framing `2τ`, the knot complex carries no `ρ₁₂`
coefficient, so the only contributing paths are `ρ₂` followed by `ρ₁`: from the end of a horizontal
chain, or of the unstable chain when `2τ < n`, through the knot complex to the start of a vertical
chain, or of the unstable chain when `n < 2τ`
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply`), and the
differential squares to zero
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero`).
For the unknot with positive framing `m + 1`, whose type `D` structure is not bounded
(`TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`), the differential vanishes and the
homology has rank `m + 1`, the rank of `HF̂` of the lens space `L(m + 1, 1)`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`); the negative
framings are the solid-torus chains of `TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

**The homology of the filling with `M₀`.** The box tensor product `M₀ ⊠ N` is free on the generators
of the chains, `∑ ℓ(v) + ∑ ℓ(h) + |n - 2τ|` of them, and its differential is the matrix
`TauCeti.SimplifiedKnotComplex.surgeryMatrix` read from the ends of the horizontal chains and of
the unstable chain to the starts of the vertical chains and of the unstable chain: the entry from a
horizontal arrow `η s → η t` to a vertical arrow `ξ s' → ξ t'` is the coefficient of `ξ s'` in
`η t`, and the unstable chain contributes the coefficients of `ξ₀` in the `η t` when `n < 2τ`, and
those of the `ξ s'` in `η₀` when `2τ < n`. So, away from the framing `2τ` and when all arrows have
positive lengths, the homology of `M₀ ⊠ N` has dimension
`∑ ℓ(v) + ∑ ℓ(h) + |n - 2τ| - 2 rank (surgeryMatrix)`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`), over
a field of characteristic two. For the unknot this is `|n|` in every framing `n ≠ 0`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot_of_ne_zero`). For
the data of the right-handed trefoil (`TauCeti.SimplifiedKnotComplex.rightHandedTrefoil`), the
matrix vanishes when `2 < n`, giving rank `n`, and has rank one when `n < 2`, giving rank `2 - n`:
these are the ranks of `HF̂` of the surgeries `S³_n(T_{2,3})`.

These are computations with the algebraic modules and structures. The data of a
`TauCeti.SimplifiedKnotComplex` are abstract, and identifying the pairings with `HF̂` of the filled
manifolds needs the pairing theorem and the holomorphic type `D` structures of knot complements,
which are not part of this file. At the framing `2τ` with `ξ₀ = η₀` neither factor is bounded, and
the naive pairing need not be invariant (compare `TauCeti.StrandsAlgebra.torusRho₁₂TypeD`).

## Main definitions

* `TauCeti.SimplifiedKnotComplex.surgeryMatrix`: the matrix of the differential of `M₀ ⊠ N`, from
  the chain ends to the chain starts.

## Main results

* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`: the
  differential of `M_∞ ⊠ N` is the horizontal differential.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card`,
  `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`: the homology of
  `M_∞ ⊠ N` has dimension `|G| - 2 |H|`, and `1` when the horizontal arrows pair off the basis.
* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply`: away from
  the framing `2τ`, the differential of `M₀ ⊠ N` counts the paths `ρ₂ ρ₁`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`: the positive
  surgeries on the unknot give rank `m + 1`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`: the
  homology of `M₀ ⊠ N` has dimension `∑ ℓ(v) + ∑ ℓ(h) + |n - 2τ| - 2 rank (surgeryMatrix)`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot_of_ne_zero`: the
  surgeries on the unknot give rank `|n|`.
* In the namespace `TauCeti.SimplifiedKnotComplex`,
  `finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt` and
  `finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two`: the surgeries on the
  right-handed trefoil give rank `n` for `n > 2` and `2 - n` for `n < 2`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Theorem 1.3 (the pairing theorem), Chapter 11 and Appendix A, Theorem A.11 (the type `D`
  structures of knot complements).
* J. Hom, *Bordered Heegaard Floer homology and the tau-invariant of cable knots*, J. Topol. **7**
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4.
* P. S. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol.
  **8** (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (`HF̂` of the surgeries on
  the trefoil).
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-! ### Coordinates of the coefficients -/

/-- The coefficients of the knot complement have no idempotent component. -/
@[simp]
theorem oneStrandIdemCoord_typeD_coeff (p : Set.range genusOne.pair) (x y : C.Gen n) :
    oneStrandIdemCoord R genusOne.pair p ((C.typeD n).coeff x y) = 0 := by
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [apply_ite (oneStrandIdemCoord _ _ _)]

/-- A height on the generators which the `ρ₂₃` coefficients increase: they run down the vertical
chains, up the horizontal chains, and along the unstable chain. -/
private def chainHeight : C.Gen n → ℤ
  | .inl _ => 0
  | .inr (.inl ⟨_, k⟩) => -k
  | .inr (.inr (.inl ⟨_, k⟩)) => k
  | .inr (.inr (.inr j)) => if n < 2 * C.tau then -j else j

/-- The matrix of `ρ₂₃` coordinates of the coefficients is nilpotent. -/
theorem typeD_coeff_map_rho23_pow_card_eq_zero :
    (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) ^
      Fintype.card (C.Gen n) = 0 :=
  Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (b := chainHeight C n) fun x y hxy ↦ by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord] <;>
      simp [chainHeight] at hxy <;> grind

/-- Away from the framing `2τ`, no coefficient lies along `ρ₁₂`. -/
theorem typeD_coeff_map_rho12_eq_zero_of_ne (hn : n ≠ 2 * C.tau) :
    (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 2)) =
      0 := by
  ext x y
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, hn]

/-! ### Paths through the horizontal chains -/

/-- The row vector reached from the knot complex after `ρ₃` and `m` copies of `ρ₂₃`, when the row
vector `c` on the basis `η` is entered: `c (η s)` at the `m`-th generator `λ_m` of the chain of each
horizontal arrow `η s → η t`, and `c η₀` at `μ_{|n - 2τ| - 1 - m}` when `n < 2τ`. -/
private def horizRow (c : G → R) (m : ℕ) : C.Gen n → R
  | .inr (.inr (.inl ⟨h, k⟩)) => if (k : ℕ) = m then c (C.horizSource h) else 0
  | .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ (j : ℕ) + 1 + m = (n - 2 * C.tau).natAbs then c C.horizUnpaired else 0
  | _ => 0

/-- The coefficients along `ρ₃` lead from the knot complex, written in the basis `η`, to the
starts of the horizontal chains and, when `n < 2τ`, to the end of the unstable chain. -/
private theorem vecMul_coeff_map_rho3 (φ : C.Gen n → R) :
    φ ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (2 : Fin 4) < 3)) =
      horizRow C n ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) 0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]

/-- The coefficients along `ρ₂₃` move one step up the horizontal chains and down the unstable
chain. -/
private theorem horizRow_vecMul_coeff_map_rho23 (c : G → R) (m : ℕ) :
    horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) =
      horizRow C n c (m + 1) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
  · simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_horizChain,
      Matrix.coe_units_inv, apply_ite (oneStrandChordCoord _ _ _), map_smul,
      oneStrandChordCoord_oneStrandChord, Fin.reduceEq, and_true, ↓reduceIte, smul_eq_mul, mul_zero,
      map_zero, ite_self, Finset.sum_const_zero, Fintype.sum_sum_type, zero_mul, ite_mul,
      Fintype.sum_sigma, typeD_coeff_horizChain_horizChain, and_self, mul_ite, mul_one,
      typeD_coeff_unstableChain_horizChain, add_zero, zero_add]
    simp only [sum_ite_val_eq, ite_and]
    rw [Fintype.sum_eq_single h' fun h hh ↦ by simp [hh]]
    have := k'.isLt
    simp only [ite_true]
    split_ifs <;> first | rfl | omega
  · simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_unstableChain,
      Matrix.coe_units_inv, map_add, apply_ite (oneStrandChordCoord _ _ _),
      oneStrandChordCoord_oneStrandChord, zero_ne_one, Fin.reduceEq, and_self, ↓reduceIte, map_zero,
      ite_self, map_smul, and_true, smul_eq_mul, mul_zero, add_zero, Finset.sum_const_zero,
      Fintype.sum_sum_type, zero_mul, ite_mul, Fintype.sum_sigma,
      typeD_coeff_horizChain_unstableChain, typeD_coeff_unstableChain_unstableChain, mul_ite,
      mul_one, zero_add]
    by_cases hn : n < 2 * C.tau
    · -- The `ρ₂₃` coefficient into `μ_{j'}` comes from `μ_{j' + 1}`, whose condition
      -- `(j' + 1) + 1 + m = |n - 2τ|` is the condition on the right; when `j' + 1` is out of range
      -- the right condition fails as well.
      simp only [hn, true_and, not_lt_of_gt hn, false_and, or_false, sum_ite_val_eq]
      split_ifs <;> first | rfl | omega
    · simp [hn]

private theorem horizRow_vecMul_pow (c : G → R) (m : ℕ) :
    horizRow C n c 0 ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) ^
          m =
      horizRow C n c m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, horizRow_vecMul_coeff_map_rho23]

/-- The coefficients along `ρ₂` lead from the ends of the horizontal chains `η s → η t` back to
`η t`; the end of the unstable chain is not reached when `2τ < n`. -/
private theorem horizRow_vecMul_coeff_map_rho2_inl (c : G → R) (m : ℕ) (b : G) :
    (horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)))
      (.inl b) = ∑ h, if C.horizLength h = m + 1 then
        c (C.horizSource h) * (C.basisChange : Matrix G G R) (C.horizTarget h) b else 0 := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_inl,
    apply_ite (oneStrandChordCoord _ _ _), map_smul, oneStrandChordCoord_oneStrandChord,
    zero_ne_one, and_true, ↓reduceIte, smul_eq_mul, mul_zero, map_zero, ite_self,
    Finset.sum_const_zero, Fintype.sum_sum_type, zero_mul, ite_mul, Fintype.sum_sigma,
    typeD_coeff_horizChain_inl, and_self, mul_one, mul_ite, sum_ite_val_eq,
    typeD_coeff_unstableChain_inl, zero_add]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin (n - 2 * C.tau).natAbs)) fun j _ ↦ by
    split_ifs <;> first | rfl | omega, add_zero]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> first | rfl | omega

/-- The coefficients along `ρ₂` only lead into the knot complex. -/
private theorem horizRow_vecMul_coeff_map_rho2_inr (c : G → R) (m : ℕ)
    (x : (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕
      Fin (n - 2 * C.tau).natAbs) :
    (horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)))
      (.inr x) = 0 := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases x with ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]

omit [DecidableEq V] [DecidableEq H] in
private theorem horizLength_le_card (h : H) : C.horizLength h ≤ Fintype.card (C.Gen n) := by
  simpa using Fintype.card_le_of_injective
    (fun k : Fin (C.horizLength h) ↦ (.inr (.inr (.inl ⟨h, k⟩)) : C.Gen n))
    fun k k' hkk' ↦ by simpa using hkk'

/-! ### The matrix of the filling with `M₀` -/

/-- **The matrix of the filling with `M₀`**, from the ends of the horizontal chains and of the
unstable chain (the rows, `H ⊕ Unit`) to the starts of the vertical chains and of the unstable chain
(the columns, `V ⊕ Unit`). The entry from a horizontal arrow `η s → η t` to a vertical arrow
`ξ s' → ξ t'` is the coefficient `P (η t) (ξ s')` of `ξ s'` in `η t`, for the change of basis `P`.
The unstable column carries the coefficients `P (η t) ξ₀` when `n < 2τ` and vanishes otherwise, and
the unstable row carries the coefficients `P η₀ (ξ s')` when `2τ < n` and vanishes otherwise. Away
from the framing `2τ`, the box tensor differential of `M₀ ⊠ N` counts the paths `ρ₂ ρ₁` from the
chain ends to the chain starts through the knot complex, with these coefficients. So, when all
arrows have positive lengths, the rank of this matrix is the rank of that differential
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`). -/
def surgeryMatrix : Matrix (H ⊕ Unit) (V ⊕ Unit) R := Matrix.of fun
  | .inl h, .inl v => (C.basisChange : Matrix G G R) (C.horizTarget h) (C.vertSource v)
  | .inl h, .inr _ =>
    if n < 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired else 0
  | .inr _, .inl v =>
    if 2 * C.tau < n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v) else 0
  | .inr _, .inr _ => 0

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inl_inl (h : H) (v : V) :
    C.surgeryMatrix n (.inl h) (.inl v) =
      (C.basisChange : Matrix G G R) (C.horizTarget h) (C.vertSource v) :=
  (rfl)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inl_inr (h : H) (u : Unit) :
    C.surgeryMatrix n (.inl h) (.inr u) =
      if n < 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired
      else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inr_inl (u : Unit) (v : V) :
    C.surgeryMatrix n (.inr u) (.inl v) =
      if 2 * C.tau < n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v)
      else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inr_inr (u u' : Unit) : C.surgeryMatrix n (.inr u) (.inr u') = 0 :=
  (rfl)

/-- The generators of the chains: those of the type `D` structure at the idempotent `ι₁`. -/
private abbrev ChainGen : Type _ :=
  (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕ Fin (n - 2 * C.tau).natAbs

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem natAbs_sub_pos (hn : n ≠ 2 * C.tau) : 0 < (n - 2 * C.tau).natAbs :=
  Int.natAbs_pos.2 (sub_ne_zero.2 hn)

/-- The last generator `λ_{ℓ-1}` of the chain of each horizontal arrow, and the last generator
`μ_{m-1}` of the unstable chain. -/
private def chainEnd (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau) :
    H ⊕ Unit → ChainGen C n
  | .inl h => .inr (.inl ⟨h, ⟨C.horizLength h - 1, Nat.sub_lt (hh h) one_pos⟩⟩)
  | .inr _ => .inr (.inr ⟨(n - 2 * C.tau).natAbs - 1, Nat.sub_lt (natAbs_sub_pos C n hn) one_pos⟩)

/-- The first generator `κ₀` of the chain of each vertical arrow, and the first generator `μ₀` of
the unstable chain. -/
private def chainStart (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau) :
    V ⊕ Unit → ChainGen C n
  | .inl v => .inl ⟨v, ⟨0, hv v⟩⟩
  | .inr _ => .inr (.inr ⟨0, natAbs_sub_pos C n hn⟩)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem chainEnd_injective (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau) :
    Function.Injective (chainEnd C n hh hn) := by
  rintro (h | ⟨⟩) (h' | ⟨⟩) hhh' <;> simp_all [chainEnd]

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem chainStart_injective (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau) :
    Function.Injective (chainStart C n hv hn) := by
  rintro (v | ⟨⟩) (v' | ⟨⟩) hvv' <;> simp_all [chainStart]

/-- The coefficients along `ρ₂` lead from the ends of the horizontal chains `η s → η t` to `η t`,
and, when `2τ < n`, from the end of the unstable chain to `η₀`, written in the basis `ξ`. -/
private theorem vecMul_coeff_map_rho2 (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau)
    (ψ : ChainGen C n → R) :
    Sum.elim 0 ψ ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) =
      Sum.elim (fun b ↦ ∑ h, ψ (chainEnd C n hh hn (.inl h)) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b +
        if 2 * C.tau < n then
          ψ (chainEnd C n hh hn (.inr ())) * (C.basisChange : Matrix G G R) C.horizUnpaired b
        else 0) 0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
  · simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Fintype.sum_sum_type, Sum.elim_inr, Matrix.map_apply, Fintype.sum_sigma,
      typeD_coeff_vertChain_inl, map_zero, mul_zero, typeD_coeff_horizChain_inl,
      apply_ite (oneStrandChordCoord _ _ _), map_smul, oneStrandChordCoord_oneStrandChord,
      typeD_coeff_unstableChain_inl, chainEnd]
    congr 1
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single ⟨C.horizLength h - 1, Nat.sub_lt (hh h) one_pos⟩
        (fun k _ hk ↦ by
          have : (k : ℕ) + 1 ≠ C.horizLength h := fun hk' ↦ hk (Fin.ext (by simp; omega))
          simp [this])
        (by simp)]
      simp [show C.horizLength h - 1 + 1 = C.horizLength h by have := hh h; omega]
    · rw [Finset.sum_eq_single ⟨(n - 2 * C.tau).natAbs - 1,
          Nat.sub_lt (natAbs_sub_pos C n hn) one_pos⟩ (fun j _ hj ↦ by
          have : (j : ℕ) + 1 ≠ (n - 2 * C.tau).natAbs := fun hj' ↦ hj (Fin.ext (by simp; omega))
          simp [this]) (by simp)]
      have := natAbs_sub_pos C n hn
      simp [show (n - 2 * C.tau).natAbs - 1 + 1 = (n - 2 * C.tau).natAbs by omega]
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]

/-- The coefficients along `ρ₁` lead from `ξ s` to the start of the chain of each vertical arrow
`ξ s → ξ t` and, when `n < 2τ`, from `ξ₀` to the start of the unstable chain. -/
private theorem elim_vecMul_coeff_map_rho1 (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau)
    (c : G → R) :
    Sum.elim c 0 ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1)) =
      Sum.elim (0 : G → R) (Function.extend (chainStart C n hv hn)
        (Sum.elim (fun v ↦ c (C.vertSource v))
          fun _ ↦ if n < 2 * C.tau then c C.vertUnpaired else 0) 0) := by
  set e : V ⊕ Unit → R := Sum.elim (fun v ↦ c (C.vertSource v))
    fun _ ↦ if n < 2 * C.tau then c C.vertUnpaired else 0
  have hinj := chainStart_injective C n hv hn
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', ⟨k', hk'⟩⟩ | ⟨h', k'⟩ | ⟨j', hj'⟩
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · by_cases hk : k' = 0
    · subst hk
      have hy := hinj.extend_apply e 0 (.inl v')
      simp only [chainStart] at hy
      rw [Sum.elim_inr, hy]
      simp [e, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
    · rw [Sum.elim_inr, Function.extend_apply' _ _ _ ?_]
      · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, hk]
      · rintro ⟨v | ⟨⟩, hy⟩
        · simp only [chainStart, Sum.inl.injEq, Sigma.mk.inj_iff] at hy
          obtain ⟨rfl, hy⟩ := hy
          exact hk (congrArg Fin.val (eq_of_heq hy)).symm
        · simp [chainStart] at hy
  · rw [Sum.elim_inr, Function.extend_apply' _ _ _ ?_]
    · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
    · rintro ⟨v | ⟨⟩, hy⟩ <;> simp [chainStart] at hy
  · by_cases hj : j' = 0
    · subst hj
      have hy := hinj.extend_apply e 0 (.inr ())
      simp only [chainStart] at hy
      rw [Sum.elim_inr, hy]
      simp only [e]
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, ite_and]
    · rw [Sum.elim_inr, Function.extend_apply' _ _ _ ?_]
      · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, hj]
      · rintro ⟨v | ⟨⟩, hy⟩ <;> simp_all [chainStart]

variable [CharP R 2]

/-! ### The filling with `M_∞` -/

/-- The box tensor differential with `M_∞` as a sum over the number of `ρ₂₃` steps. -/
private theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD (φ : C.Gen n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ =
      ∑ m ∈ Finset.range (Fintype.card (C.Gen n)),
        horizRow C n ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) m ᵥ*
          (C.typeD n).coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) := by
  have hI : (C.typeD n).coeff.map
      (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 2, 2, rfl⟩) = 0 := by
    ext
    simp
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply
    (by rw [typeD_coeff_map_rho23_pow_card_eq_zero, mul_zero]), hI, zero_add, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_coeff_map_rho3, horizRow_vecMul_pow]

/-- **The box tensor differential of `M_∞ ⊠ N` is the horizontal differential.** At the generator
`ξ b` of the knot complex it is `∑ (φ P⁻¹)(η s) P (η t) b` over the horizontal arrows `η s → η t`
of positive length, where `P` is the change of basis from `η` to `ξ`: in the basis `η`, it sends
`η s` to `η t`. -/
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl (φ : C.Gen n → R) (b : G) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ (.inl b) =
      ∑ h, if 0 < C.horizLength h then
        ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) (C.horizSource h) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b
      else 0 := by
  rw [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD, Finset.sum_apply]
  simp only [horizRow_vecMul_coeff_map_rho2_inl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  -- The chain of `h` is traversed in `ℓ - 1` steps along `ρ₂₃`, and `ℓ` is at most the number of
  -- generators.
  have := horizLength_le_card C n h
  rw [Finset.sum_eq_single (C.horizLength h - 1)
    (fun m _ hm ↦ by split_ifs <;> first | rfl | omega)
    fun hm ↦ by split_ifs <;> first | rfl | (rw [Finset.mem_range] at hm; omega)]
  split_ifs <;> first | rfl | omega

/-- The box tensor differential of `M_∞ ⊠ N` vanishes at the generators of the chains. -/
@[simp]
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inr (φ : C.Gen n → R)
    (x : (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕
      Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ (.inr x) = 0 := by
  rw [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD, Finset.sum_apply]
  simp [horizRow_vecMul_coeff_map_rho2_inr]

/-- The box tensor differential of `M_∞ ⊠ N` squares to zero, in every framing. -/
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) = 0 := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA]
  exact typeABoxDifferential_threePointTypeA_comp_self_eq_zero
    (fun x y p ↦ oneStrandIdemCoord_typeD_coeff C n p x y)
    (by rw [typeD_coeff_map_rho23_pow_card_eq_zero, mul_zero])

open TypeDStructure in
/-- The differential of the box tensor product `M_∞ ⊠ N` squares to zero, in every framing. -/
theorem typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)

/-- The box tensor product `M_∞ ⊠ N` consists of the row vectors supported on the knot complex,
whose generators lie at the idempotent `ι₀` of `M_∞`. -/
theorem mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff {φ : C.Gen n → R} :
    φ ∈ (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R) ↔ ∀ x, φ (.inr x) = 0 := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h x ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_one, genusOne_pair_two]
  · rcases y with a | x
    · exact absurd (by simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_two]) hy
    · exact h x

/-- The box tensor product `M_∞ ⊠ N` as the row vectors on the basis of the knot complex. -/
private def typeABoxTensorTorusRho₃Rho₂TypeAEquiv :
    (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R) ≃ₗ[R] (G → R) where
  toFun φ := (φ : C.Gen n → R) ∘ Sum.inl
  invFun ψ := ⟨Sum.elim ψ 0, (mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff C n).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with a | x
    · rfl
    · exact ((mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff C n).1 φ.property x).symm
  right_inv _ := rfl

private theorem typeABoxTensorTorusRho₃Rho₂TypeAEquiv_apply
    (φ : (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R)) :
    typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n φ = (φ : C.Gen n → R) ∘ Sum.inl :=
  rfl

private theorem coe_typeABoxTensorTorusRho₃Rho₂TypeAEquiv_symm_apply (ψ : G → R) :
    ((typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n).symm ψ : C.Gen n → R) = Sum.elim ψ 0 :=
  rfl

/-! ### The filling with `M₀` -/

/-- **The box tensor differential of `M₀ ⊠ N` away from the framing `2τ`** is the right action of
the product of the matrices of `ρ₂` and `ρ₁` coordinates of the coefficients: it counts the paths
from the end of a horizontal chain, or of the unstable chain when `2τ < n`, through the knot complex
to the start of a vertical chain, or of the unstable chain when `n < 2τ`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply (hn : n ≠ 2 * C.tau) (φ : C.Gen n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) φ =
      φ ᵥ* ((C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) *
        (C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))) := by
  have hI : (C.typeD n).coeff.map
      (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) = 0 := by
    ext
    simp
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply (K := 1)
    (by rw [pow_one, C.typeD_coeff_map_rho12_eq_zero_of_ne n hn, mul_zero]), hI, zero_add]
  simp

/-- The box tensor differential of `M₀ ⊠ N` squares to zero away from the framing `2τ`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero (hn : n ≠ 2 * C.tau) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  exact typeABoxDifferential_threePointTypeA_comp_self_eq_zero (K := 1)
    (fun x y p ↦ oneStrandIdemCoord_typeD_coeff C n p x y)
    (by rw [pow_one, C.typeD_coeff_map_rho12_eq_zero_of_ne n hn, mul_zero])

open TypeDStructure in
/-- The differential of the box tensor product `M₀ ⊠ N` squares to zero away from the framing
`2τ`. -/
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero (hn : n ≠ 2 * C.tau) :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n hn)

/-- The box tensor product `M₀ ⊠ N` consists of the row vectors supported on the chains, whose
generators lie at the idempotent `ι₁` of `M₀`. -/
theorem mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff {φ : C.Gen n → R} :
    φ ∈ (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R) ↔ ∀ a, φ (.inl a) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h a ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · rcases y with a | x
    · exact h a
    · exact absurd (by simp [Subtype.ext_iff]) hy

/-- **The box tensor differential of `M₀ ⊠ N` through the matrix of the filling.** Away from the
framing `2τ`, it sends a row vector `ψ` on the chains to the row vector
`(ψ ∘ chainEnd) ᵥ* surgeryMatrix` on the starts of the vertical chains and of the unstable chain,
extended by zero. -/
private theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_elim_zero (hn : n ≠ 2 * C.tau)
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) (ψ : ChainGen C n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) (Sum.elim 0 ψ) =
      Sum.elim (0 : G → R) (Function.extend (chainStart C n hv hn)
        ((ψ ∘ chainEnd C n hh hn) ᵥ* C.surgeryMatrix n) 0) := by
  rw [typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply C n hn, ← Matrix.vecMul_vecMul,
    vecMul_coeff_map_rho2 C n hh hn, elim_vecMul_coeff_map_rho1 C n hv hn]
  congr 2
  funext c
  rcases c with v | ⟨⟩
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_ite]
  · by_cases hlt : n < 2 * C.tau
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt, not_lt.2 hlt.le]
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt]

variable (R) in
/-- **The box tensor differential of `M₀` with the unknot complement of positive framing `m + 1`
vanishes**: no coefficient lies along `ρ₁`, which the last input of every higher operation of `M₀`
reads. -/
@[simp]
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot (m : ℕ) :
    ((unknot R).typeD (m + 1)).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  refine typeABoxDifferential_threePointTypeA_eq_zero_of_coord_eq_zero_right
    (fun x y ↦ oneStrandIdemCoord_typeD_coeff _ _ _ x y) fun x y ↦ ?_
  rcases x with a | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j <;> rcases y with b | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j' <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  omega

variable (R) in
/-- **The pairing of `M₀` with the unknot complement of positive framing `m + 1` has homology of
rank `m + 1`**, the rank of `HF̂` of the lens space `L(m + 1, 1)`, although neither factor is
bounded. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot (m : ℕ) :
    Module.finrank R (LinearMap.homology _
      (TypeDStructure.typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_eq_zero
        (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
        (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R m))) = m + 1 := by
  rw [finrank_homology_threePointTypeA_of_typeABoxDifferential_eq_zero _ _
    (torusRho₂Rho₁TypeA_eq_threePointTypeA R)
    (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R m)]
  -- The generators at `ι₁` are the `m + 1` generators of the unstable chain.
  refine (Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.sumIsRight)).trans
    ?_
  · rcases x with a | x <;> simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · simp
    omega

end SimplifiedKnotComplex

/-! ### The homology of the filling with `M_∞` -/

section Field

namespace SimplifiedKnotComplex

variable {R : Type*} [Field R] [CharP R 2] {G V H : Type*} [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H)
  (n : ℤ)

/-- **The homology of the filling with `M_∞`.** When the horizontal arrows have positive lengths
and injective sources and targets, the homology of `M_∞ ⊠ N` has dimension `|G| - 2 |H|`, in every
framing `n`: it is the homology of the horizontal complex `η s ↦ η t`. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card (hlen : ∀ h, 0 < C.horizLength h)
    (hs : Function.Injective C.horizSource) (ht : Function.Injective C.horizTarget) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)) +
        2 * Fintype.card H = Fintype.card G := by
  set d := (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
    (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
  set e := typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n
  set P : Matrix G G R := ↑C.basisChange
  set T := Function.ExtendByZero.linearMap R R C.horizTarget
  -- Transported to the row vectors on `G`, the differential is `ψ ↦ T (ψ P⁻¹ ∘ s) P`: change to
  -- the basis `η`, restrict to the sources, extend by zero from the targets and change back.
  have hconj : (e : _ →ₗ[R] G → R) ∘ₗ d ∘ₗ (e.symm : (G → R) →ₗ[R] _) =
      P.vecMulLinear ∘ₗ T ∘ₗ LinearMap.funLeft R R C.horizSource ∘ₗ
        (↑C.basisChange⁻¹ : Matrix G G R).vecMulLinear := by
    refine LinearMap.ext fun ψ ↦ funext fun b ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have he : e (d (e.symm ψ)) b = (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R)
        (Sum.elim ψ 0) (.inl b) := by
      simp [e, d, typeABoxTensorTorusRho₃Rho₂TypeAEquiv_apply,
        coe_typeABoxTensorTorusRho₃Rho₂TypeAEquiv_symm_apply]
    rw [he, typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl]
    simp only [hlen, ite_true, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    refine Fintype.sum_of_injective C.horizTarget ht _ _ (fun g hg ↦ ?_) fun h ↦ ?_
    · simp [T, Function.extend_apply' _ _ _ hg]
    · simp [T, P, ht.extend_apply, LinearMap.funLeft_apply, Matrix.vecMul, dotProduct]
  -- So its image is the image of the injective extension `T`, transported by `P`.
  have hR : Module.finrank R (LinearMap.range d) = Fintype.card H := by
    have h₁ : LinearMap.range ((e : _ →ₗ[R] G → R) ∘ₗ d ∘ₗ (e.symm : (G → R) →ₗ[R] _)) =
        (LinearMap.range d).map (e : _ →ₗ[R] G → R) := by
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm)]
    have h₂ : LinearMap.range (P.vecMulLinear ∘ₗ T ∘ₗ LinearMap.funLeft R R C.horizSource ∘ₗ
        (↑C.basisChange⁻¹ : Matrix G G R).vecMulLinear) =
          (LinearMap.range T).map P.vecMulLinear := by
      refine (LinearMap.range_comp _ _).trans (congrArg _ (LinearMap.range_comp_of_range_eq_top T
        (LinearMap.range_eq_top.2 fun c ↦ ?_)))
      obtain ⟨ψ, rfl⟩ := LinearMap.funLeft_surjective_of_injective R R _ hs c
      exact ⟨ψ ᵥ* P, by simp [Matrix.vecMul_vecMul, P]⟩
    have hP : Function.Injective P.vecMulLinear :=
      Matrix.vecMul_injective_of_isUnit C.basisChange.isUnit
    have hT : Function.Injective T := Function.extend_injective ht _
    rw [← LinearEquiv.finrank_map_eq e, ← h₁, hconj, h₂,
      ← (Submodule.equivMapOfInjective _ hP _).finrank_eq, LinearMap.finrank_range_of_inj hT,
      Module.finrank_fintype_fun_eq_card]
  have hB : Module.finrank R ((C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R)) =
      Fintype.card G :=
    e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card R)
  have := LinearMap.finrank_homology_add_two_mul_finrank_range d
    (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)
  rw [hR, hB] at this
  exact this

/-- **Filling a knot complement with `M_∞` gives the rank of `HF̂(S³)`.** When the horizontal arrows
have positive lengths and pair off every element of the basis `η` other than `η₀`, as for the
horizontally simplified basis of a knot Floer complex, the homology of `M_∞ ⊠ N` has rank `1` in
every framing. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one (hlen : ∀ h, 0 < C.horizLength h)
    (hpair : Function.Bijective
      (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired)) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)) = 1 := by
  have h := finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card C n hlen
    (fun h h' hh ↦ Sum.inl_injective (Sum.inl_injective (hpair.injective (a₁ := .inl (.inl h))
      (a₂ := .inl (.inl h')) hh)))
    (fun h h' hh ↦ Sum.inr_injective (Sum.inl_injective (hpair.injective (a₁ := .inl (.inr h))
      (a₂ := .inl (.inr h')) hh)))
  rw [← Fintype.card_of_bijective hpair] at h
  simp only [Fintype.card_sum, Fintype.card_unit] at h
  omega

variable (R) in
/-- The filling of the unknot complement with `M_∞` has homology of rank `1` in every framing,
including the positive framings, whose type `D` structures are not bounded. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_unknot :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero (unknot R) n)) =
      1 := by
  simpa using finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card (unknot R) n
    (fun h ↦ h.elim) (fun h ↦ h.elim) fun h ↦ h.elim

/-- The box tensor product `M₀ ⊠ N` as the row vectors on the chains. -/
private def typeABoxTensorTorusRho₂Rho₁TypeAEquiv :
    (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R) ≃ₗ[R] (ChainGen C n → R) where
  toFun φ := (φ : C.Gen n → R) ∘ Sum.inr
  invFun ψ := ⟨Sum.elim 0 ψ, (mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff C n).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with a | x
    · exact ((mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff C n).1 φ.property a).symm
    · rfl
  right_inv _ := rfl

private theorem typeABoxTensorTorusRho₂Rho₁TypeAEquiv_apply
    (φ : (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R)) :
    typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n φ = (φ : C.Gen n → R) ∘ Sum.inr :=
  rfl

private theorem coe_typeABoxTensorTorusRho₂Rho₁TypeAEquiv_symm_apply (ψ : ChainGen C n → R) :
    ((typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n).symm ψ : C.Gen n → R) = Sum.elim (0 : G → R) ψ :=
  rfl

/-- **The homology of the filling with `M₀`.** Away from the framing `2τ`, and when the vertical and
horizontal arrows have positive lengths, the homology of `M₀ ⊠ N` has dimension
`∑ ℓ(v) + ∑ ℓ(h) + |n - 2τ| - 2 rank D`, for the matrix `D` of the filling
(`TauCeti.SimplifiedKnotComplex.surgeryMatrix`): the chains have that many generators, and the
differential is `D` read from the chain ends to the chain starts. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (hn : n ≠ 2 * C.tau)
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n hn)) +
        2 * (C.surgeryMatrix n).rank =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + (n - 2 * C.tau).natAbs := by
  set d := (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
    (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
  set e := typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n
  set D := C.surgeryMatrix n
  set T := Function.ExtendByZero.linearMap R R (chainStart C n hv hn)
  -- Transported to the row vectors on the chains, the differential is `ψ ↦ T ((ψ ∘ chainEnd) D)`:
  -- read the chain ends, apply `D` and extend by zero from the chain starts.
  have hconj : (e : _ →ₗ[R] ChainGen C n → R) ∘ₗ d ∘ₗ (e.symm : (ChainGen C n → R) →ₗ[R] _) =
      T ∘ₗ D.vecMulLinear ∘ₗ LinearMap.funLeft R R (chainEnd C n hh hn) := by
    refine LinearMap.ext fun ψ ↦ funext fun y ↦ ?_
    have he : e (d (e.symm ψ)) y =
        (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) (Sum.elim 0 ψ) (.inr y) := by
      simp [e, d, typeABoxTensorTorusRho₂Rho₁TypeAEquiv_apply,
        coe_typeABoxTensorTorusRho₂Rho₁TypeAEquiv_symm_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, he,
      typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_elim_zero C n hn hv hh]
    have hf : LinearMap.funLeft R R (chainEnd C n hh hn) ψ = ψ ∘ chainEnd C n hh hn :=
      funext (LinearMap.funLeft_apply R R _ ψ)
    simp [T, D, hf]
  -- So its image is the image of `D` under the injective extension `T`.
  have hR : Module.finrank R (LinearMap.range d) = D.rank := by
    have h₁ : LinearMap.range ((e : _ →ₗ[R] ChainGen C n → R) ∘ₗ d ∘ₗ
        (e.symm : (ChainGen C n → R) →ₗ[R] _)) = (LinearMap.range d).map (e : _ →ₗ[R] _) := by
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm)]
    have h₂ : LinearMap.range (T ∘ₗ D.vecMulLinear ∘ₗ LinearMap.funLeft R R (chainEnd C n hh hn)) =
        (LinearMap.range D.vecMulLinear).map T := by
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective R R _
          (chainEnd_injective C n hh hn)))]
    have hT : Function.Injective T := Function.extend_injective (chainStart_injective C n hv hn) _
    rw [← LinearEquiv.finrank_map_eq e, ← h₁, hconj, h₂,
      ← (Submodule.equivMapOfInjective _ hT _).finrank_eq, ← Matrix.mulVecLin_transpose,
      Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hB : Module.finrank R ((C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R)) =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + (n - 2 * C.tau).natAbs := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp [add_assoc]
  have := LinearMap.finrank_homology_add_two_mul_finrank_range d
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n hn)
  rw [hR, hB] at this
  exact this

variable (R) in
/-- **Surgeries on the unknot.** In every framing `n ≠ 0`, the filling of the unknot complement with
`M₀` has homology of rank `|n|`, the rank of `HF̂` of the lens space `L(|n|, 1)`: the matrix of the
filling vanishes, the knot complex having no arrows. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot_of_ne_zero (hn : n ≠ 0) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero (unknot R) n
        (by simpa using hn))) = n.natAbs := by
  have hD : (unknot R).surgeryMatrix n = 0 := by
    ext (r | r) (c | c) <;> first | exact r.elim | exact c.elim | simp
  simpa [hD] using finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (unknot R) n
    (by simpa using hn) (fun v ↦ v.elim) fun h ↦ h.elim

variable (R) in
/-- **Large surgeries on the right-handed trefoil.** In every framing `n > 2`, the filling of the
complement of the right-handed trefoil with `M₀` has homology of rank `n`, the rank of `HF̂` of the
surgery `S³_n(T_{2,3})`: the matrix of the filling vanishes. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt (hn : 2 < n) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (rightHandedTrefoil R) n (by simp; omega))) = n.natAbs := by
  have hD : (rightHandedTrefoil R).surgeryMatrix n = 0 := by
    ext (r | r) (c | c) <;> simp [hn, not_lt.2 hn.le]
  have h := finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (rightHandedTrefoil R) n
    (by simp; omega) (fun _ ↦ by simp) fun _ ↦ by simp
  simp only [hD, Matrix.rank_zero, rightHandedTrefoil_tau] at h
  simp at h
  omega

variable (R) in
/-- **Small surgeries on the right-handed trefoil.** In every framing `n < 2`, the filling of the
complement of the right-handed trefoil with `M₀` has homology of rank `2 - n`, the rank of `HF̂` of
the surgery `S³_n(T_{2,3})`: the matrix of the filling has the single nonzero entry `P a a = 1`,
from the end of the horizontal chain `b → a` to the start of the unstable chain at `ξ₀ = a`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two (hn : n < 2) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (rightHandedTrefoil R) n (by simp; omega))) = (2 - n).natAbs := by
  have hD : (rightHandedTrefoil R).surgeryMatrix n =
      Matrix.vecMulVec (Pi.single (.inl ()) 1) (Pi.single (.inr ()) 1) := by
    ext (r | r) (c | c) <;>
      simp [Matrix.vecMulVec_apply, hn, not_lt.2 hn.le]
  have hrank : ((rightHandedTrefoil R).surgeryMatrix n).rank = 1 := by
    refine le_antisymm (hD ▸ Matrix.rank_vecMulVec_le _ _) ?_
    have hsub : ((rightHandedTrefoil R).surgeryMatrix n).submatrix (fun _ : Unit ↦ .inl ())
        (fun _ : Unit ↦ .inr ()) = 1 := by
      ext
      simp [hn]
    simpa [hsub] using Matrix.rank_submatrix_le ((rightHandedTrefoil R).surgeryMatrix n)
      (fun _ : Unit ↦ .inl ()) (fun _ : Unit ↦ .inr ())
  have h := finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (rightHandedTrefoil R) n
    (by simp; omega) (fun _ ↦ by simp) fun _ ↦ by simp
  rw [hrank] at h
  simp at h
  omega

end SimplifiedKnotComplex

end Field

end TauCeti
