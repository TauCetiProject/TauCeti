/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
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
(`TauCeti.StrandsAlgebra.typeABoxDifferential_threePointTypeA_comp_self`).

**The filling with `M_∞`.** The generators of `M_∞ ⊠ N` are the basis `ξ` of the knot complex
(`TauCeti.SimplifiedKnotComplex.mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff`). The only
contributing paths enter a horizontal chain `λ₀, …, λ_{ℓ-1}` along `ρ₃` and leave it along `ρ₂`, so
in the horizontally simplified basis `η` the differential is `∂ η s = η t` for every horizontal
arrow `η s → η t` of positive length
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`): the box
tensor product is the horizontal complex. When the horizontal arrows have injective sources and
targets, its homology has dimension `|G| - 2 |H|`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add`), and it is `1`,
the rank of `HF̂(S³)`, when the arrows pair off every basis element other than `η₀`, whatever the
framing (`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`).

**The filling with `M₀`.** Away from the framing `2τ`, the knot complex carries no `ρ₁₂`
coefficient, so the only contributing paths are `ρ₂` followed by `ρ₁`: from the end of a horizontal
chain, or of the unstable chain when `2τ < n`, through the knot complex to the start of a vertical
chain, or of the unstable chain when `n < 2τ`
(`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD`), and the
differential squares to zero
(`TauCeti.SimplifiedKnotComplex.typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self`).
For the unknot with positive framing `m + 1`, whose type `D` structure is not bounded
(`TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`), the differential vanishes and the
homology has rank `m + 1`, the rank of `HF̂` of the lens space `L(m + 1, 1)`
(`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`); the negative
framings are the solid-torus chains of `TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

These are computations with the algebraic modules and structures. The data of a
`TauCeti.SimplifiedKnotComplex` are abstract, and identifying the pairings with `HF̂` of the filled
manifolds needs the pairing theorem and the holomorphic type `D` structures of knot complements,
which are not part of this file. At the framing `2τ` with `ξ₀ = η₀` neither factor is bounded, and
the naive pairing need not be invariant (compare `TauCeti.StrandsAlgebra.torusRho₁₂TypeD`).

## Main results

* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`: the
  differential of `M_∞ ⊠ N` is the horizontal differential.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add`,
  `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`: the homology of
  `M_∞ ⊠ N` has dimension `|G| - 2 |H|`, and `1` when the horizontal arrows pair off the basis.
* `TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD`: away from the
  framing `2τ`, the differential of `M₀ ⊠ N` counts the paths `ρ₂ ρ₁`.
* `TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`: the positive
  surgeries on the unknot give rank `m + 1`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Theorem 1.3 (the pairing theorem), Chapter 11 and Appendix A, Theorem A.11 (the type `D`
  structures of knot complements).
* J. Hom, *Bordered Heegaard Floer homology and the tau-invariant of cable knots*, J. Topol. **7**
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4.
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
private theorem oneStrandIdemCoord_typeD_coeff (p : Set.range genusOne.pair) (x y : C.Gen n) :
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
private theorem pow_card_coeff_map_rho23 :
    (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) ^
      Fintype.card (C.Gen n) = 0 :=
  Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (b := chainHeight C n) fun x y hxy ↦ by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord] <;>
      simp [chainHeight] at hxy <;> grind

/-- Away from the framing `2τ`, no coefficient lies along `ρ₁₂`. -/
private theorem coeff_map_rho12_eq_zero (hn : n ≠ 2 * C.tau) :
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

/-- A sum over `Fin L` of terms supported at the value `m`. -/
private theorem sum_fin_ite_val_eq {M : Type*} [AddCommMonoid M] {L : ℕ} (m : ℕ)
    (F : Fin L → M) :
    ∑ k : Fin L, (if (k : ℕ) = m then F k else 0) = if h : m < L then F ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨m, h⟩ fun k hk ↦ ite_eq_right_iff.2 fun hkm ↦
      absurd (Fin.ext hkm) hk]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun hkm ↦ absurd (hkm ▸ k.isLt) h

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
    simp only [sum_fin_ite_val_eq, ite_and]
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
    · simp only [hn, true_and, not_lt_of_gt hn, false_and, or_false]
      rw [sum_fin_ite_val_eq]
      split_ifs <;> first | rfl | omega | (simp only at *; omega)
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
    typeD_coeff_horizChain_inl, and_self, mul_one, mul_ite, sum_fin_ite_val_eq,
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
    simp [oneStrandIdemCoord_typeD_coeff]
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply
    (by rw [pow_card_coeff_map_rho23, mul_zero]), hI, zero_add, Matrix.vecMul_sum]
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
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inr (φ : C.Gen n → R)
    (x : (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕
      Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ (.inr x) = 0 := by
  rw [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD, Finset.sum_apply]
  simp [horizRow_vecMul_coeff_map_rho2_inr]

/-- The box tensor differential of `M_∞ ⊠ N` squares to zero, in every framing. -/
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) = 0 := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA]
  exact typeABoxDifferential_threePointTypeA_comp_self
    (fun x y p ↦ oneStrandIdemCoord_typeD_coeff C n p x y)
    (by rw [pow_card_coeff_map_rho23, mul_zero])

/-- The differential of the box tensor product `M_∞ ⊠ N` squares to zero, in every framing. -/
theorem typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using LinearMap.congr_fun (typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self C n)
      (φ : C.Gen n → R)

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
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD (hn : n ≠ 2 * C.tau) (φ : C.Gen n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) φ =
      φ ᵥ* ((C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) *
        (C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))) := by
  have hI : (C.typeD n).coeff.map
      (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) = 0 := by
    ext
    simp [oneStrandIdemCoord_typeD_coeff]
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply (K := 1)
    (by rw [pow_one, coeff_map_rho12_eq_zero C n hn, mul_zero]), hI, zero_add]
  simp

/-- The box tensor differential of `M₀ ⊠ N` squares to zero away from the framing `2τ`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self (hn : n ≠ 2 * C.tau) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  exact typeABoxDifferential_threePointTypeA_comp_self (K := 1)
    (fun x y p ↦ oneStrandIdemCoord_typeD_coeff C n p x y)
    (by rw [pow_one, coeff_map_rho12_eq_zero C n hn, mul_zero])

/-- The differential of the box tensor product `M₀ ⊠ N` squares to zero away from the framing
`2τ`. -/
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self (hn : n ≠ 2 * C.tau) :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simpa using LinearMap.congr_fun
      (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self C n hn) (φ : C.Gen n → R)

variable (R) in
/-- **The box tensor differential of `M₀` with the unknot complement of positive framing `m + 1`
vanishes**: no coefficient lies along `ρ₁`, which the last input of every higher operation of `M₀`
reads. -/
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
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_add (hlen : ∀ h, 0 < C.horizLength h)
    (hs : Function.Injective C.horizSource) (ht : Function.Injective C.horizTarget) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self C n)) +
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
    have hP : Function.Injective P.vecMulLinear := fun x y hxy ↦ by
      simpa [Matrix.vecMul_vecMul, P] using
        congrArg (· ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) hxy
    have hT : Function.Injective T := fun c c' hcc' ↦ funext fun h ↦ by
      simpa [T, ht.extend_apply] using congrFun hcc' (C.horizTarget h)
    rw [← LinearEquiv.finrank_map_eq e, ← h₁, hconj, h₂,
      ← (Submodule.equivMapOfInjective _ hP _).finrank_eq, LinearMap.finrank_range_of_inj hT,
      Module.finrank_fintype_fun_eq_card]
  have hB : Module.finrank R ((C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R)) =
      Fintype.card G :=
    e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card R)
  have := LinearMap.finrank_homology_add_two_mul_finrank_range d
    (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self C n)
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
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self C n)) = 1 := by
  have h := finrank_homology_torusRho₃Rho₂TypeA_typeD_add C n hlen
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
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self (unknot R) n)) = 1 := by
  simpa using finrank_homology_torusRho₃Rho₂TypeA_typeD_add (unknot R) n (fun h ↦ h.elim)
    (fun h ↦ h.elim) fun h ↦ h.elim

end SimplifiedKnotComplex

end Field

end TauCeti
