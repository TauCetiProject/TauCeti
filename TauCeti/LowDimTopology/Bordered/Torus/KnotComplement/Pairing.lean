/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Bounded
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Data.Fin.Basic
import TauCeti.LowDimTopology.Bordered.TypeA.Homology
import TauCeti.LinearAlgebra.LinearMap.Range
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
For the unknot with framing `n ≠ 0`, the differential vanishes and the homology has rank `|n|`, the
rank of `HF̂` of the lens space `L(|n|, 1)`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`), although for
`0 < n` the type `D` structure is not bounded
(`TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`); the negative framings are also the
solid-torus chains of `TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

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
a field of characteristic two. For the data of the right-handed trefoil
(`TauCeti.SimplifiedKnotComplex.rightHandedTrefoil`), the matrix vanishes when `2 < n`, giving rank
`n`, and has rank one when `n < 2`, giving rank `2 - n`: these are the ranks of `HF̂` of the
surgeries `S³_n(T_{2,3})`.

**The filling with `M₀` at the framing `2τ`.** At the framing `2τ` the unstable chain is the arrow
`ξ₀ → ρ₁₂ ⊗ η₀`, a loop when `ξ₀ = η₀`, and then neither `M₀` nor `N` is bounded. The filling is
computed with the bounded model `N' = TauCeti.SimplifiedKnotComplex.boundedTypeD` of
`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Bounded`, homotopy equivalent to `N`, which
replaces that arrow by `ξ₀ → ρ₁ ⊗ ν₁`, `ν₀ → ι₁ ⊗ ν₁` and `ν₀ → ρ₂ ⊗ η₀`. It has no coefficient
along `ρ₁₂`, so the differential of `M₀ ⊠ N'` is the right action of `e + p r`, for the matrices
`e`, `p` and `r` of coordinates along `ι₁`, `ρ₂` and `ρ₁`
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply`), and it
squares to zero (`typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero`, in the
namespace `TauCeti.SimplifiedKnotComplex`). In the role of the ends and the starts of the unstable
chain, `ν₀` and `ν₁` give the unstable row and column of `surgeryMatrix (2τ)`, and the arrow
`ν₀ → ι₁ ⊗ ν₁` adds `1` to their common entry. So when all arrows have positive lengths, the
homology of `M₀ ⊠ N'` has dimension `∑ ℓ(v) + ∑ ℓ(h) + 2 - 2 rank (surgeryMatrix (2τ))`
(`finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`, in the same namespace). For
the unknot this is `2`, the rank of `HF̂(S¹ × S²)`, and for the right-handed trefoil with framing
`2` it is `2`, the rank of `HF̂(S³_2(T_{2,3}))`.

These are computations with the algebraic modules and structures. The data of a
`TauCeti.SimplifiedKnotComplex` are abstract, and identifying the pairings with `HF̂` of the filled
manifolds needs the pairing theorem and the holomorphic type `D` structures of knot complements,
which are not part of this file.

## Main definitions

* `TauCeti.SimplifiedKnotComplex.surgeryMatrix`: the matrix of the differential of `M₀ ⊠ N`, from
  the chain ends to the chain starts, and at the framing `2τ` that of `M₀ ⊠ N'` for the bounded
  model.

## Main results

* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`: the
  differential of `M_∞ ⊠ N` is the horizontal differential.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card`,
  `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`: the homology of
  `M_∞ ⊠ N` has dimension `|G| - 2 |H|`, and `1` when the horizontal arrows pair off the basis.
* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply`: away from
  the framing `2τ`, the differential of `M₀ ⊠ N` counts the paths `ρ₂ ρ₁`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`: the
  surgeries on the unknot with framing `n ≠ 0` give rank `|n|`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`: the
  homology of `M₀ ⊠ N` has dimension `∑ ℓ(v) + ∑ ℓ(h) + |n - 2τ| - 2 rank (surgeryMatrix)`.
* In the namespace `TauCeti.SimplifiedKnotComplex`,
  `finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt` and
  `finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_lt_two`: the surgeries on the
  right-handed trefoil give rank `n` for `n > 2` and `2 - n` for `n < 2`.
* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply`: at
  the framing `2τ`, the differential of `M₀ ⊠ N'` with the bounded model.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`:
  the homology of `M₀ ⊠ N'` has dimension `∑ ℓ(v) + ∑ ℓ(h) + 2 - 2 rank (surgeryMatrix (2τ))`.
* In the namespace `TauCeti.SimplifiedKnotComplex`,
  `finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_unknot` and
  `finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_rightHandedTrefoil`: the surgeries with framing
  `2τ` on the unknot and the right-handed trefoil give rank `2`.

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
The unstable column carries the coefficients `P (η t) ξ₀` when `n ≤ 2τ` and vanishes otherwise, and
the unstable row carries the coefficients `P η₀ (ξ s')` when `2τ ≤ n` and vanishes otherwise; their
common entry is `P η₀ ξ₀ + 1` when `n = 2τ` and `0` otherwise. Away from the framing `2τ`, the box
tensor differential of `M₀ ⊠ N` counts the paths `ρ₂ ρ₁` from the chain ends to the chain starts
through the knot complex, with these coefficients. At the framing `2τ` the unstable chain is
replaced by the generators `ν₀` (its end) and `ν₁` (its start) of the bounded model
`TauCeti.SimplifiedKnotComplex.boundedTypeD`, whose arrow `ν₀ → ι₁ ⊗ ν₁` gives the summand `1`. So,
when all arrows have positive lengths, the rank of this matrix is the rank of that differential
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`,
`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`).
-/
def surgeryMatrix : Matrix (H ⊕ Unit) (V ⊕ Unit) R := Matrix.of fun
  | .inl h, .inl v => (C.basisChange : Matrix G G R) (C.horizTarget h) (C.vertSource v)
  | .inl h, .inr _ =>
    if n ≤ 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired else 0
  | .inr _, .inl v =>
    if 2 * C.tau ≤ n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v) else 0
  | .inr _, .inr _ =>
    if n = 2 * C.tau then (C.basisChange : Matrix G G R) C.horizUnpaired C.vertUnpaired + 1 else 0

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
      if n ≤ 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired
      else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inr_inl (u : Unit) (v : V) :
    C.surgeryMatrix n (.inr u) (.inl v) =
      if 2 * C.tau ≤ n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v)
      else 0 :=
  (rfl)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
@[simp]
theorem surgeryMatrix_inr_inr (u u' : Unit) :
    C.surgeryMatrix n (.inr u) (.inr u') =
      if n = 2 * C.tau then (C.basisChange : Matrix G G R) C.horizUnpaired C.vertUnpaired + 1
      else 0 :=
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

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- A sum over `Fin m` of terms supported at the last index `m - 1`. -/
private theorem sum_mul_ite_add_one_eq {m : ℕ} (hm : 0 < m) (ψ : Fin m → R) (x : R) :
    ∑ k : Fin m, ψ k * (if (k : ℕ) + 1 = m then x else 0) =
      ψ ⟨m - 1, Nat.sub_lt hm one_pos⟩ * x := by
  rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm one_pos⟩ (fun k _ hk ↦ by
    have : (k : ℕ) + 1 ≠ m := fun hk' ↦ hk (Fin.ext (by simp; omega))
    simp [this]) (by simp)]
  simp [show m - 1 + 1 = m by omega]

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
      simpa using sum_mul_ite_add_one_eq (hh h) (fun k ↦ ψ (.inr (.inl ⟨h, k⟩)))
        ((C.basisChange : Matrix G G R) (C.horizTarget h) b)
    · by_cases hlt : 2 * C.tau < n
      · simpa [hlt] using sum_mul_ite_add_one_eq (natAbs_sub_pos C n hn)
          (fun j ↦ ψ (.inr (.inr j))) ((C.basisChange : Matrix G G R) C.horizUnpaired b)
      · simp [hlt]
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
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', ⟨k', hk'⟩⟩ | ⟨h', k'⟩ | j'
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · -- Only the chain of `v'` starts at the vertical chain of `v'`.
    rw [Sum.elim_inr, (chainStart_injective C n hv hn).extend_zero_eq_sum_single,
      Finset.sum_apply, Fintype.sum_eq_single (Sum.inl v' : V ⊕ Unit) fun c hc ↦
        Pi.single_eq_of_ne' (fun h ↦ hc (by rcases c with v | ⟨⟩ <;> simp_all [chainStart])) _]
    · simp [chainStart, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
        ite_and, Pi.single_apply]
  all_goals simp [(chainStart_injective C n hv hn).extend_zero_eq_sum_single, Finset.sum_apply,
    Pi.single_apply, chainStart, Fintype.sum_sum_type, ite_and,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, Fin.ext_iff,
    ite_ite_distrib_right (p := n < 2 * C.tau)]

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
  -- Away from `2τ`, the conditions `2τ ≤ n` and `n ≤ 2τ` of the matrix are strict.
  have h₁ : 2 * C.tau ≤ n ↔ 2 * C.tau < n := ⟨fun h ↦ h.lt_of_ne hn.symm, le_of_lt⟩
  have h₂ : n ≤ 2 * C.tau ↔ n < 2 * C.tau := ⟨fun h ↦ h.lt_of_ne hn, le_of_lt⟩
  rcases c with v | ⟨⟩
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_ite, h₁]
  · by_cases hlt : n < 2 * C.tau
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt, not_lt.2 hlt.le, h₂, hn]
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt, h₂, hn]

variable (R) in
/-- **The box tensor differential of `M₀` with the unknot complement of framing `n ≠ 0` vanishes**:
for `0 < n` no coefficient lies along `ρ₁`, which the last input of every higher operation of `M₀`
reads, and for `n < 0` none lies along `ρ₂`, which the first input reads. -/
@[simp]
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot (hn : n ≠ 0) :
    ((unknot R).typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  rcases hn.lt_or_gt with hn | hn <;>
    [refine typeABoxDifferential_threePointTypeA_eq_zero_of_coord_eq_zero_left
      (fun x y ↦ oneStrandIdemCoord_typeD_coeff _ _ _ x y) fun x y ↦ ?_;
    refine typeABoxDifferential_threePointTypeA_eq_zero_of_coord_eq_zero_right
      (fun x y ↦ oneStrandIdemCoord_typeD_coeff _ _ _ x y) fun x y ↦ ?_] <;>
  rcases x with a | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j <;> rcases y with b | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j' <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, hn,
      not_lt.2 hn.le]

variable (R) in
/-- **The pairing of `M₀` with the unknot complement of framing `n ≠ 0` has homology of rank
`|n|`**, the rank of `HF̂` of the lens space `L(|n|, 1)`, although for `0 < n` neither factor is
bounded. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot (hn : n ≠ 0) :
    Module.finrank R (LinearMap.homology _
      (TypeDStructure.typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_eq_zero
        (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
        (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R n hn))) = n.natAbs := by
  rw [finrank_homology_threePointTypeA_of_typeABoxDifferential_eq_zero _ _
    (torusRho₂Rho₁TypeA_eq_threePointTypeA R)
    (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R n hn)]
  -- The generators at `ι₁` are the `|n|` generators of the unstable chain.
  refine (Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.sumIsRight)).trans
    ?_
  · rcases x with a | x <;> simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · simp

/-! ### The filling with `M₀` at the framing `2τ` -/

omit [CharP R 2] in
/-- The bounded model has no coefficient along `ρ₁₂`: its arrow `ξ₀ → ρ₁₂ ⊗ η₀` is removed. -/
private theorem boundedTypeD_coeff_map_rho12_eq_zero :
    C.boundedTypeD.coeff.map
      (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 2)) = 0 := by
  ext ((a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i) ((b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]

/-- **The box tensor differential of `M₀` with the bounded model** is the right action of
`e + p * r`, for the matrices `e`, `p` and `r` of coordinates of the coefficients along the
idempotent `ι₁` and the chords `ρ₂` and `ρ₁`: the bounded model has no coefficient along `ρ₁₂`, so
the higher operations of `M₀` only contribute along the paths `ρ₂ ρ₁`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply (φ : C.BoundedGen → R) :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) φ =
      φ ᵥ* (C.boundedTypeD.coeff.map
          (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) +
        C.boundedTypeD.coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) *
          C.boundedTypeD.coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))) := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply (K := 1)
    (by rw [pow_one, boundedTypeD_coeff_map_rho12_eq_zero, mul_zero])]
  simp

omit [CharP R 2] in
/-- Nothing leaves `ν₁`. -/
private theorem boundedTypeD_coeff_inr_one (y : C.BoundedGen) :
    C.boundedTypeD.coeff (.inr 1) y = 0 := by
  rcases y with y | j <;> simp

omit [CharP R 2] in
/-- Nothing enters `ν₀`. -/
private theorem boundedTypeD_coeff_inr_zero (x : C.BoundedGen) :
    C.boundedTypeD.coeff x (.inr 0) = 0 := by
  rcases x with x | j <;> simp

omit [CharP R 2] in
/-- The only idempotent coordinate of the bounded model is that of `ν₀ → ι₁ ⊗ ν₁`: every other
coefficient is a combination of chords. -/
private theorem oneStrandIdemCoord_boundedTypeD_coeff (q : Set.range genusOne.pair)
    (x y : C.BoundedGen) (hxy : ¬(x = .inr 0 ∧ y = .inr 1)) :
    oneStrandIdemCoord R genusOne.pair q (C.boundedTypeD.coeff x y) = 0 := by
  rcases x with ((a | x) | j) <;> rcases y with ((b | y) | j') <;>
    simp_all [apply_ite (oneStrandIdemCoord _ _ _)]

omit [CharP R 2] in
/-- The chord `ρ₁` is never followed by the chord `ρ₂` in the bounded model: `ρ₁` leads to the
starts `κ₀` of the vertical chains and to `ν₁`, and `ρ₂` leaves the ends of the horizontal chains
and `ν₀`. -/
private theorem boundedTypeD_coeff_map_rho1_mul_coeff_map_rho2 :
    C.boundedTypeD.coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1)) *
      C.boundedTypeD.coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) = 0 := by
  ext x z
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  -- Each term has a vanishing factor: no `ρ₁` leads into the basis `ξ`, the horizontal chains or
  -- `ν₀`, and no `ρ₂` leaves the vertical chains or `ν₁`.
  rcases y with ((b | ⟨v, k⟩ | ⟨h, k⟩ | j) | i)
  · rcases x with ((a | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · rcases z with ((b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · rcases x with ((a | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · rcases x with ((a | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;> simp
  · fin_cases i
    · simp [boundedTypeD_coeff_inr_zero]
    · simp [boundedTypeD_coeff_inr_one]

/-- **The box tensor differential of `M₀` with the bounded model squares to zero.** In
`(e + p r) (e + p r)`, the idempotent coordinate `e` only joins `ν₀` to `ν₁`, which no coefficient
leaves and none enters, and `r p = 0`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) ∘ₗ
      C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  have he (q : Set.range genusOne.pair) (f : Module.Dual R (matchedSummand R genusOne.pair 1)) :
      C.boundedTypeD.coeff.map (oneStrandIdemCoord R genusOne.pair q) *
        C.boundedTypeD.coeff.map f = 0 := by
    ext x z
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = .inr 1
    · simp [hy, boundedTypeD_coeff_inr_one]
    · simp [oneStrandIdemCoord_boundedTypeD_coeff C _ x y fun h ↦ hy h.2]
  have he' (q : Set.range genusOne.pair) (f : Module.Dual R (matchedSummand R genusOne.pair 1)) :
      C.boundedTypeD.coeff.map f *
        C.boundedTypeD.coeff.map (oneStrandIdemCoord R genusOne.pair q) = 0 := by
    ext x z
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = .inr 0
    · simp [hy, boundedTypeD_coeff_inr_zero]
    · simp [oneStrandIdemCoord_boundedTypeD_coeff C _ y z fun h ↦ hy h.1]
  refine LinearMap.ext fun φ ↦ ?_
  rw [LinearMap.comp_apply, typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply,
    typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply, Matrix.vecMul_vecMul]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, he, zero_add]
  simp [Matrix.mul_assoc _ (C.boundedTypeD.coeff.map
      (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))),
    boundedTypeD_coeff_map_rho1_mul_coeff_map_rho2, he']

open TypeDStructure in
/-- The differential of the box tensor product `M₀ ⊠ N'` with the bounded model squares to
zero. -/
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero :
    C.boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      C.boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)

/-- The box tensor product `M₀ ⊠ N'` with the bounded model consists of the row vectors supported
on the chains and on `ν₀` and `ν₁`, the generators at the idempotent `ι₁` of `M₀`. -/
theorem mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff {φ : C.BoundedGen → R} :
    φ ∈ C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R) ↔ ∀ a, φ (.inl (.inl a)) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h a ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · rcases y with (a | x) | j
    · exact h a
    · exact absurd (by simp [Subtype.ext_iff]) hy
    · exact absurd (by simp [Subtype.ext_iff]) hy

/-- The generators of the bounded model at the idempotent `ι₁`: the chains, and `ν₀` and `ν₁`. -/
private abbrev BoundedChainGen : Type _ :=
  C.ChainGen (2 * C.tau) ⊕ Fin 2

/-- A row vector on the generators of the bounded model at `ι₁`, extended by zero on the basis
`ξ`. -/
private def boundedLift (ψ : BoundedChainGen C → R) : C.BoundedGen → R :=
  Sum.elim (Sum.elim 0 (ψ ∘ Sum.inl)) (ψ ∘ Sum.inr)

/-- The last generator `λ_{ℓ-1}` of the chain of each horizontal arrow, and the generator `ν₀` of
the bounded model, which ends its replacement of the unstable chain. -/
private def boundedChainEnd (hh : ∀ h, 0 < C.horizLength h) : H ⊕ Unit → BoundedChainGen C
  | .inl h => .inl (.inr (.inl ⟨h, ⟨C.horizLength h - 1, Nat.sub_lt (hh h) one_pos⟩⟩))
  | .inr _ => .inr 0

/-- The first generator `κ₀` of the chain of each vertical arrow, and the generator `ν₁` of the
bounded model, which starts its replacement of the unstable chain. -/
private def boundedChainStart (hv : ∀ v, 0 < C.vertLength v) : V ⊕ Unit → BoundedChainGen C
  | .inl v => .inl (.inl ⟨v, ⟨0, hv v⟩⟩)
  | .inr _ => .inr 1

omit [CharP R 2] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem boundedChainEnd_injective (hh : ∀ h, 0 < C.horizLength h) :
    Function.Injective (boundedChainEnd C hh) := by
  rintro (h | ⟨⟩) (h' | ⟨⟩) hhh' <;> simp_all [boundedChainEnd]

omit [CharP R 2] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem boundedChainStart_injective (hv : ∀ v, 0 < C.vertLength v) :
    Function.Injective (boundedChainStart C hv) := by
  rintro (v | ⟨⟩) (v' | ⟨⟩) hvv' <;> simp_all [boundedChainStart]

omit [CharP R 2] in
/-- The coefficients along `ρ₂` lead from the ends of the horizontal chains `η s → η t` to `η t`,
and from `ν₀` to `η₀`, written in the basis `ξ`. -/
private theorem vecMul_boundedTypeD_coeff_map_rho2 (hh : ∀ h, 0 < C.horizLength h)
    (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ᵥ* C.boundedTypeD.coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) =
      Sum.elim (Sum.elim (fun b ↦ ∑ h, ψ (boundedChainEnd C hh (.inl h)) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b +
        ψ (boundedChainEnd C hh (.inr ())) * (C.basisChange : Matrix G G R) C.horizUnpaired b) 0)
        0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with ((b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i')
  · simp only [boundedLift, Sum.elim_inl, Pi.zero_apply, Matrix.map_apply,
      boundedTypeD_coeff_inl_inl, Sum.isLeft_inl, and_self, ↓reduceIte, map_zero, mul_zero,
      Finset.sum_const_zero, Sum.elim_inr, Function.comp_apply, Sum.isLeft_inr, Bool.false_eq_true,
      and_true, Fintype.sum_sum_type, Fintype.sum_sigma, typeD_coeff_vertChain_inl,
      typeD_coeff_horizChain_inl, apply_ite (oneStrandChordCoord _ _ _), map_smul,
      oneStrandChordCoord_oneStrandChord, smul_eq_mul, mul_one, mul_ite, sub_self, Int.natAbs_zero,
      Fin.isEmpty_iff, Finset.univ_eq_empty, typeD_coeff_unstableChain_inl, lt_self_iff_false,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, add_zero, zero_add, boundedTypeD_coeff_inr_inl,
      Finset.sum_ite_eq', Finset.mem_univ, boundedChainEnd, add_left_inj]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simpa [mul_ite] using sum_mul_ite_add_one_eq (hh h) (fun k ↦ ψ (.inl (.inr (.inl ⟨h, k⟩))))
      ((C.basisChange : Matrix G G R) (C.horizTarget h) b)
  all_goals simp [boundedLift, Fintype.sum_sum_type, Fintype.sum_sigma,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]

omit [CharP R 2] in
/-- The coefficients along `ρ₁` lead from `ξ s` to the start of the chain of each vertical arrow
`ξ s → ξ t`, and from `ξ₀` to `ν₁`. -/
private theorem vecMul_boundedTypeD_coeff_map_rho1 (hv : ∀ v, 0 < C.vertLength v) (c : G → R) :
    Sum.elim (Sum.elim c 0) 0 ᵥ* C.boundedTypeD.coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1)) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        (Sum.elim (fun v ↦ c (C.vertSource v)) fun _ ↦ c C.vertUnpaired) 0) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with ((b | ⟨v', ⟨k', hk'⟩⟩ | ⟨h', k'⟩ | j') | i')
  · simp [boundedLift, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · -- Only the chain of `v'` starts at the vertical chain of `v'`.
    rw [boundedLift, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      (boundedChainStart_injective C hv).extend_zero_eq_sum_single, Finset.sum_apply,
      Fintype.sum_eq_single (Sum.inl v' : V ⊕ Unit) fun c hc ↦ Pi.single_eq_of_ne'
        (fun h ↦ hc (by rcases c with v | ⟨⟩ <;> simp_all [boundedChainStart])) _]
    · simp [boundedChainStart, apply_ite (oneStrandChordCoord _ _ _),
        oneStrandChordCoord_oneStrandChord, ite_and, Pi.single_apply]
  all_goals simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
    Finset.sum_apply, Pi.single_apply, boundedChainStart, Fintype.sum_sum_type,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, ite_and]

omit [CharP R 2] in
/-- The only idempotent coordinate, that of `ν₀ → ι₁ ⊗ ν₁`, leads from `ν₀` to `ν₁`. -/
private theorem vecMul_boundedTypeD_coeff_map_idem (hv : ∀ v, 0 < C.vertLength v)
    (hh : ∀ h, 0 < C.horizLength h) (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ᵥ* C.boundedTypeD.coeff.map
        (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        (Sum.elim 0 fun _ ↦ ψ (boundedChainEnd C hh (.inr ()))) 0) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_eq_single (.inr 0) fun x hx ↦ by
    rw [Matrix.map_apply, oneStrandIdemCoord_boundedTypeD_coeff C _ x y fun h ↦ hx h.1, mul_zero]]
  rcases y with ((b | y) | j)
  · simp [boundedLift]
  · simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
      boundedChainStart]
  · fin_cases j <;> simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
      boundedChainStart, boundedChainEnd, oneStrandIdemCoord_oneStrandIdem, Subtype.ext_iff]

omit [CharP R 2] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Extending by zero from the generators at `ι₁` is additive. -/
private theorem boundedLift_add (ψ ψ' : BoundedChainGen C → R) :
    boundedLift C ψ + boundedLift C ψ' = boundedLift C (ψ + ψ') := by
  funext y
  rcases y with ((b | y) | j) <;> simp [boundedLift]

/-- **The box tensor differential of `M₀ ⊠ N'` through the matrix of the filling.** It sends a row
vector `ψ` on the generators at `ι₁` of the bounded model to the row vector
`(ψ ∘ boundedChainEnd) ᵥ* surgeryMatrix (2τ)` on the starts of the vertical chains and on `ν₁`,
extended by zero. -/
private theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_boundedLift
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) (ψ : BoundedChainGen C → R) :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) (boundedLift C ψ) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        ((ψ ∘ boundedChainEnd C hh) ᵥ* C.surgeryMatrix (2 * C.tau)) 0) := by
  rw [typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply, Matrix.vecMul_add,
    ← Matrix.vecMul_vecMul, vecMul_boundedTypeD_coeff_map_rho2 C hh,
    vecMul_boundedTypeD_coeff_map_rho1 C hv, vecMul_boundedTypeD_coeff_map_idem C hv hh,
    boundedLift_add]
  congr 1
  have hs := boundedChainStart_injective C hv
  rw [hs.extend_zero_eq_sum_single, hs.extend_zero_eq_sum_single, hs.extend_zero_eq_sum_single,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Pi.single_add]
  congr 1
  rcases c with v | ⟨⟩
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inr,
      surgeryMatrix_inl_inr, surgeryMatrix_inr_inr, le_refl, ↓reduceIte,
      Finset.univ_unique, Finset.sum_singleton, mul_add, mul_one]
    abel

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
    rw [LinearMap.finrank_range_eq_of_conj e d T
      (Matrix.vecMul_injective_of_isUnit C.basisChange.isUnit) (fun c ↦ ?_) hconj,
      LinearMap.finrank_range_of_inj (Function.extend_injective ht _),
      Module.finrank_fintype_fun_eq_card]
    obtain ⟨ψ, rfl⟩ := LinearMap.funLeft_surjective_of_injective R R _ hs c
    exact ⟨ψ ᵥ* P, by simp [Matrix.vecMul_vecMul, P]⟩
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
    rw [LinearMap.finrank_range_eq_of_conj e d D.vecMulLinear
      (Function.extend_injective (chainStart_injective C n hv hn) _)
      (LinearMap.funLeft_surjective_of_injective R R _ (chainEnd_injective C n hh hn)) hconj,
      ← Matrix.mulVecLin_transpose, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hB : Module.finrank R ((C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R)) =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + (n - 2 * C.tau).natAbs := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp [add_assoc]
  have := LinearMap.finrank_homology_add_two_mul_finrank_range d
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n hn)
  rw [hR, hB] at this
  exact this

variable (R) in
/-- **Large surgeries on the right-handed trefoil.** In every framing `n > 2`, the filling of the
complement of the right-handed trefoil with `M₀` has homology of rank `n`, the rank of `HF̂` of the
surgery `S³_n(T_{2,3})`: the matrix of the filling vanishes. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_rightHandedTrefoil_of_two_lt (hn : 2 < n) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero
        (rightHandedTrefoil R) n (by simp; omega))) = n.natAbs := by
  have hD : (rightHandedTrefoil R).surgeryMatrix n = 0 := by
    ext (r | r) (c | c) <;> simp [hn, hn.ne']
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
      simp [Matrix.vecMulVec_apply, not_le.2 hn, hn.ne, hn.le]
  have hrank : ((rightHandedTrefoil R).surgeryMatrix n).rank = 1 := by
    refine le_antisymm (hD ▸ Matrix.rank_vecMulVec_le _ _) ?_
    have hsub : ((rightHandedTrefoil R).surgeryMatrix n).submatrix (fun _ : Unit ↦ .inl ())
        (fun _ : Unit ↦ .inr ()) = 1 := by
      ext
      simp [hn.le]
    simpa [hsub] using Matrix.rank_submatrix_le ((rightHandedTrefoil R).surgeryMatrix n)
      (fun _ : Unit ↦ .inl ()) (fun _ : Unit ↦ .inr ())
  have h := finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (rightHandedTrefoil R) n
    (by simp; omega) (fun _ ↦ by simp) fun _ ↦ by simp
  rw [hrank] at h
  simp at h
  omega

/-! ### The homology of the filling with `M₀` at the framing `2τ` -/

omit [CharP R 2] [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- Reading a row vector extended by zero on the generators at `ι₁` gives it back. -/
private theorem boundedLift_comp (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ∘ Sum.map Sum.inr id = ψ := by
  funext x
  rcases x with x | j <;> rfl

/-- The box tensor product `M₀ ⊠ N'` with the bounded model as the row vectors on the generators
at `ι₁`. -/
private def typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv :
    C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R) ≃ₗ[R] (BoundedChainGen C → R) where
  toFun φ := (φ : C.BoundedGen → R) ∘ Sum.map Sum.inr id
  invFun ψ := ⟨boundedLift C ψ,
    (mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff C).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with (a | x) | j
    · exact ((mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff C).1 φ.property a).symm
    · rfl
    · rfl
  right_inv := boundedLift_comp C

private theorem typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_apply
    (φ : C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R)) :
    typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C φ =
      (φ : C.BoundedGen → R) ∘ Sum.map Sum.inr id :=
  rfl

private theorem coe_typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_symm_apply
    (ψ : BoundedChainGen C → R) :
    ((typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C).symm ψ : C.BoundedGen → R) =
      boundedLift C ψ :=
  rfl

/-- **The homology of the filling with `M₀` at the framing `2τ`.** When the vertical and horizontal
arrows have positive lengths, the homology of the box tensor product `M₀ ⊠ N'` with the bounded
model `N'` has dimension `∑ ℓ(v) + ∑ ℓ(h) + 2 - 2 rank D`, for the matrix `D` of the filling
(`TauCeti.SimplifiedKnotComplex.surgeryMatrix`) at the framing `2τ`: the chains and `ν₀`, `ν₁` have
that many generators, and the differential is `D` read from the chain ends and `ν₀` to the chain
starts and `ν₁`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)) +
        2 * (C.surgeryMatrix (2 * C.tau)).rank =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + 2 := by
  set d := C.boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
    (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
  set e := typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C
  set D := C.surgeryMatrix (2 * C.tau)
  set T := Function.ExtendByZero.linearMap R R (boundedChainStart C hv)
  -- Transported to the row vectors on the generators at `ι₁`, the differential is
  -- `ψ ↦ T ((ψ ∘ boundedChainEnd) D)`: read the chain ends, apply `D` and extend by zero from the
  -- chain starts.
  have hconj : (e : _ →ₗ[R] BoundedChainGen C → R) ∘ₗ d ∘ₗ
      (e.symm : (BoundedChainGen C → R) →ₗ[R] _) =
      T ∘ₗ D.vecMulLinear ∘ₗ LinearMap.funLeft R R (boundedChainEnd C hh) := by
    refine LinearMap.ext fun ψ ↦ ?_
    have he : e (d (e.symm ψ)) =
        C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) (boundedLift C ψ) ∘
          Sum.map Sum.inr id := by
      simp [e, d, typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_apply,
        coe_typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_symm_apply]
    have hf : LinearMap.funLeft R R (boundedChainEnd C hh) ψ = ψ ∘ boundedChainEnd C hh :=
      funext (LinearMap.funLeft_apply R R _ ψ)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, he,
      typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_boundedLift C hv hh, boundedLift_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hf]
    -- Both sides extend `(ψ ∘ boundedChainEnd) ᵥ* D` by zero from the chain starts.
    rfl
  -- So its image is the image of `D` under the injective extension `T`.
  have hR : Module.finrank R (LinearMap.range d) = D.rank := by
    rw [LinearMap.finrank_range_eq_of_conj e d D.vecMulLinear
      (Function.extend_injective (boundedChainStart_injective C hv) _)
      (LinearMap.funLeft_surjective_of_injective R R _ (boundedChainEnd_injective C hh)) hconj,
      ← Matrix.mulVecLin_transpose, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hB : Module.finrank R (C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R)) =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + 2 := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp [add_assoc]
  have := LinearMap.finrank_homology_add_two_mul_finrank_range d
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)
  rw [hR, hB] at this
  exact this

variable (R) in
/-- **Zero surgery on the unknot.** At the framing `0 = 2τ`, the filling of the unknot complement
with `M₀`, through the bounded model, has homology of rank `2`, the rank of `HF̂(S¹ × S²)`: the
matrix of the filling is the `1 × 1` matrix `P η₀ ξ₀ + 1 = 1 + 1 = 0`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_unknot :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero
        (unknot R))) = 2 := by
  have hD : (unknot R).surgeryMatrix 0 = 0 := by
    ext (r | r) (c | c)
    · exact r.elim
    · exact r.elim
    · exact c.elim
    · simp [CharTwo.add_self_eq_zero]
  simpa [hD] using finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank (unknot R)
    (fun v ↦ v.elim) fun h ↦ h.elim

variable (R) in
/-- **Surgery on the right-handed trefoil with framing `2 = 2τ`.** The filling of the complement of
the right-handed trefoil with `M₀`, through the bounded model, has homology of rank `2`, the rank of
`HF̂` of the surgery `S³_2(T_{2,3})`: the matrix of the filling has the two nonzero entries
`P a a = 1`, from the end of the horizontal chain `b → a` to `ν₁`, and `P c a + 1 = 1`, from `ν₀`
to `ν₁`, and rank one. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_rightHandedTrefoil :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero
        (rightHandedTrefoil R))) = 2 := by
  set D := (rightHandedTrefoil R).surgeryMatrix (2 * (rightHandedTrefoil R).tau)
  have hD : D = Matrix.vecMulVec (fun _ ↦ 1) (Pi.single (.inr ()) 1) := by
    ext (r | r) (c | c) <;> simp [D, Matrix.vecMulVec_apply]
  have hrank : D.rank = 1 := by
    refine le_antisymm (hD ▸ Matrix.rank_vecMulVec_le _ _) ?_
    have hsub : D.submatrix (fun _ : Unit ↦ .inl ()) (fun _ : Unit ↦ .inr ()) = 1 := by
      ext
      simp [D]
    simpa [hsub] using Matrix.rank_submatrix_le D (fun _ : Unit ↦ .inl ()) fun _ : Unit ↦ .inr ()
  have h := finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank
    (rightHandedTrefoil R) (fun _ ↦ by simp) fun _ ↦ by simp
  rw [hrank] at h
  simp at h
  omega

end SimplifiedKnotComplex

end Field

end TauCeti
