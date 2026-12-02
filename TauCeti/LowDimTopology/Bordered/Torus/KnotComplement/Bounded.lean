/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic

/-!
# A bounded model of a knot complement at the framing `2τ`

The type `D` structure `TauCeti.SimplifiedKnotComplex.typeD` of a knot complement with framing `n`,
built from simplified arrow data `C` in
`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic`, has at the framing `n = 2τ` the
unstable chain `ξ₀ → ρ₁₂ ⊗ η₀`. When `ξ₀ = η₀` this arrow is a loop,
as for the unknot with framing `0`, whose structure is `δ¹ x = ρ₁₂ ⊗ x`; the structure is then not
bounded, and its pairing with the solid-torus module `M₀`, whose operations
`m_{k+3}(x, ρ₂, ρ₁₂, …, ρ₁₂, ρ₁)` never vanish, would be an infinite sum. This file constructs a
homotopy equivalent model which is bounded, generalizing the model
`TauCeti.StrandsAlgebra.torusBoundedRho₁₂TypeD` of `δ¹ x = ρ₁₂ ⊗ x`.

The **bounded model** `TauCeti.SimplifiedKnotComplex.boundedTypeD` has the generators of
`C.typeD (2 * C.tau)` and two more generators `ν₀ = .inr 0` and `ν₁ = .inr 1` at the idempotent
`ι₁`. It keeps the coefficients of `C.typeD (2 * C.tau)` except the arrow `ξ₀ → ρ₁₂ ⊗ η₀`, which it
replaces by the zigzag

`ξ₀ → ρ₁ ⊗ ν₁`, `ν₀ → ι₁ ⊗ ν₁`, `ν₀ → ρ₂ ⊗ η₀`,

with `η₀` written in the basis `ξ`. Its structure equation holds since `ρ₂ ρ₁ = 0`, no coefficient
leaves `ν₁` or enters `ν₀`, and the products of the old coefficients with the removed arrow vanish
in `C.typeD (2 * C.tau)` already: nothing that leads into `ξ₀` is followed by `ρ₁`, and nothing that
leaves `η₀` follows `ρ₂`, since no horizontal arrow starts at `η₀`.

* **Homotopy equivalence.** Cancelling the arrow `ν₀ → ν₁`, labelled by the idempotent, gives back
  the arrow `ξ₀ → ρ₁ ρ₂ ⊗ η₀ = ρ₁₂ ⊗ η₀`. Over a ring of characteristic two the two structures are
  homotopy equivalent, by explicit morphisms `F` and `G` with `F G = 1` and an explicit homotopy `H`
  with `∂H = G F + 1`
  (`TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`).
* **Boundedness.** When the two simplified bases coincide, the coefficients of the model increase a
  height function, whether or not `ξ₀ = η₀`, so the model is bounded
  (`TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`), unlike `C.typeD (2 * C.tau)` itself when
  `ξ₀ = η₀`.

Its pairing with `M₀`, which computes the filling with framing `2τ`, is in
`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Pairing`. These are algebraic structures:
identifying them with the type `D` structures of knot complements defined by holomorphic curves is
not part of this file.

## Main definitions

* `TauCeti.SimplifiedKnotComplex.BoundedGen`: the generators of the bounded model.
* `TauCeti.SimplifiedKnotComplex.boundedTypeD`: the bounded model at the framing `2τ`.

## Main results

* `TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_inl_inl` and the neighbouring
  `boundedTypeD_coeff_*` lemmas: the coefficients of the model.
* `TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`: the model is bounded when the two
  simplified bases coincide.
* `TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`: the model is homotopy
  equivalent to the type `D` structure with framing `2τ`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (boundedness and homotopy equivalences of type `D` structures), Chapter 11 and
  Appendix A, Theorem A.11 (the type `D` structures of knot complements).
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H)

/-- The generators of the bounded model at the framing `2τ`: the generators of the type `D`
structure `C.typeD (2 * C.tau)`, and two more generators `ν₀ = .inr 0` and `ν₁ = .inr 1` at the
idempotent `ι₁`. -/
abbrev BoundedGen : Type _ :=
  C.Gen (2 * C.tau) ⊕ Fin 2

/-- Decidable equality of the generators of the bounded model, assembled from that of its two
summands: the instance found by unfolding `BoundedGen` exceeds the size bound of typeclass
synthesis. -/
instance instDecidableEqBoundedGen : DecidableEq C.BoundedGen :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The coefficients of the arrow `ξ₀ → ρ₁ ⊗ ν₁`, as a column on the generators of the type `D`
structure with framing `2τ`. -/
private def rho₁Col : C.Gen (2 * C.tau) → matchedSummand R genusOne.pair 1 :=
  Pi.single (.inl C.vertUnpaired) (oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1))

/-- The coefficients of the arrow `ν₀ → ρ₂ ⊗ η₀`, with `η₀` written in the basis `ξ`, as a row on
the generators of the type `D` structure with framing `2τ`. -/
private def rho₂Row : C.Gen (2 * C.tau) → matchedSummand R genusOne.pair 1 :=
  Sum.elim (fun b ↦ (C.basisChange : Matrix G G R) C.horizUnpaired b •
    oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) 0

/-- The coefficient matrix of the type `D` structure with framing `2τ` squares to zero: the torus
algebra has no differential. -/
private theorem typeD_coeff_mul_self :
    (C.typeD (2 * C.tau)).coeff * (C.typeD (2 * C.tau)).coeff = 0 := by
  have h := (C.typeD (2 * C.tau)).map_coeff_add_coeff_mul_coeff
  have hd : (C.typeD (2 * C.tau)).coeff.map (matchedSummandDifferential R genusOne.pair 1) = 0 := by
    ext
    simp
  rwa [hd, zero_add] at h

/-- Nothing that leads into `ξ₀` is followed by `ρ₁`: the coefficients into `ξ₀` are `ρ₂` and
`ρ₁₂`. -/
private theorem typeD_coeff_mulVec_rho₁Col : (C.typeD (2 * C.tau)).coeff *ᵥ rho₁Col C = 0 := by
  funext x
  rw [rho₁Col, Matrix.mulVec_single]
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;>
    simp [oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- Nothing that leaves `η₀` follows `ρ₂`: the coefficients `ρ₃` out of the knot complex lead into
the horizontal chains, none of which starts at `η₀`. -/
private theorem rho₂Row_vecMul_typeD_coeff : rho₂Row C ᵥ* (C.typeD (2 * C.tau)).coeff = 0 := by
  funext z
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases z with b | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp [rho₂Row, oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
  · simp [rho₂Row, mul_add,
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
  · by_cases hk : (k : ℕ) = 0
    · simp only [rho₂Row, Sum.elim_inl, typeD_coeff_inl_horizChain, hk, ↓reduceIte,
        smul_mul_smul_comm, oneStrandChord_mul_oneStrandChord, Sum.elim_inr, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply, ← Finset.sum_smul]
      rw [← Matrix.mul_apply, Units.mul_inv,
        Matrix.one_apply_ne (C.horizSource_ne_horizUnpaired h).symm, zero_smul]
    · simp [rho₂Row, hk]
  · simp [rho₂Row]

/-- `ρ₂` is never followed by `ρ₁`. -/
private theorem rho₂Row_dotProduct_rho₁Col : rho₂Row C ⬝ᵥ rho₁Col C = 0 := by
  simp [rho₁Col, rho₂Row, dotProduct_single,
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- The idempotent `ι₁ = I({1, 3})`. -/
private abbrev iota₁ : matchedSummand R genusOne.pair 1 :=
  oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)

/-- **The bounded model of the type `D` structure with framing `2τ`**, over the torus algebra. Its
generators are those of `C.typeD (2 * C.tau)` and two more generators `ν₀`, `ν₁` at `ι₁`. Its
coefficients are those of `C.typeD (2 * C.tau)` with the arrow `ξ₀ → ρ₁₂ ⊗ η₀` of the unstable
chain removed, together with the arrows `ξ₀ → ρ₁ ⊗ ν₁`, `ν₀ → ρ₂ ⊗ η₀` and `ν₀ → ι₁ ⊗ ν₁`, with
`η₀` written in the basis `ξ`. Cancelling the arrow `ν₀ → ν₁` labelled by the idempotent gives back
the arrow `ξ₀ → ρ₁ ρ₂ ⊗ η₀ = ρ₁₂ ⊗ η₀`, so the two structures are homotopy equivalent
(`TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`). Unlike
`C.typeD (2 * C.tau)` when `ξ₀ = η₀`, the model is bounded when the two simplified bases coincide
(`TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`). -/
def boundedTypeD : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) C.BoundedGen where
  idem := Sum.elim (C.typeD (2 * C.tau)).idem fun _ ↦ Set.rangeFactorization genusOne.pair 1
  coeff := Matrix.fromBlocks
    ((C.typeD (2 * C.tau)).coeff - Matrix.vecMulVec (rho₁Col C) (rho₂Row C))
    (Matrix.vecMulVec (rho₁Col C) (Pi.single 1 1)) (Matrix.vecMulVec (Pi.single 0 1) (rho₂Row C))
    (Matrix.single 0 1 iota₁)
  idem_mul_coeff x y := by
    rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
      rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i'
    all_goals simp [rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply,
      mul_add, mul_ite, genusOne_pair_zero, genusOne_pair_one]
  coeff_mul_idem x y := by
    rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
      rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i'
    all_goals simp [rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply,
      add_mul, ite_mul, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
      genusOne_pair_three]
  map_coeff_add_coeff_mul_coeff := by
    -- The torus algebra has no differential. In the block product, every product of the rank-one
    -- blocks passes through `ρ₂ ρ₁ = 0`, or through `ν₀` or `ν₁` in the wrong order, and the
    -- products of the old coefficients with the removed arrow `ξ₀ → ρ₁₂ ⊗ η₀` vanish.
    have hd (M : Matrix C.BoundedGen C.BoundedGen (matchedSummand R genusOne.pair 1)) :
        M.map (matchedSummandDifferential R genusOne.pair 1) = 0 := by
      ext
      simp
    rw [hd, zero_add, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      typeD_coeff_mul_self, typeD_coeff_mulVec_rho₁Col, rho₂Row_vecMul_typeD_coeff,
      rho₂Row_dotProduct_rho₁Col, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec]
    have h₁ : (Pi.single 1 1 : Fin 2 → matchedSummand R genusOne.pair 1) ⬝ᵥ Pi.single 0 1 = 0 := by
      simp [dotProduct_single]
    simp only [h₁]
    ext (x | x) (y | y) <;> simp [Matrix.vecMulVec_apply]

@[simp]
theorem boundedTypeD_idem_inl (x : C.Gen (2 * C.tau)) :
    C.boundedTypeD.idem (.inl x) = (C.typeD (2 * C.tau)).idem x :=
  (rfl)

@[simp]
theorem boundedTypeD_idem_inr (j : Fin 2) :
    C.boundedTypeD.idem (.inr j) = Set.rangeFactorization genusOne.pair 1 :=
  (rfl)

/-- The coefficients between the old generators are those of `C.typeD (2 * C.tau)`, except that
the arrow `ξ₀ → ρ₁₂ ⊗ η₀` between generators of the knot complex is removed. -/
@[simp]
theorem boundedTypeD_coeff_inl_inl (x y : C.Gen (2 * C.tau)) :
    C.boundedTypeD.coeff (.inl x) (.inl y) =
      if x.isLeft ∧ y.isLeft then 0 else (C.typeD (2 * C.tau)).coeff x y := by
  rcases x with a | x <;> rcases y with b | y <;>
    simp [boundedTypeD, rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply]

/-- The coefficient `ρ₁` from `ξ₀` to `ν₁`. -/
@[simp]
theorem boundedTypeD_coeff_inl_inr (x : C.Gen (2 * C.tau)) (j : Fin 2) :
    C.boundedTypeD.coeff (.inl x) (.inr j) =
      if x = .inl C.vertUnpaired ∧ j = 1 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1)
      else 0 := by
  simp only [boundedTypeD, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply, rho₁Col,
    Pi.single_apply, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- The coefficients `ρ₂` from `ν₀` to the knot complex, those of `η₀` in the basis `ξ`. -/
@[simp]
theorem boundedTypeD_coeff_inr_inl (j : Fin 2) (y : C.Gen (2 * C.tau)) :
    C.boundedTypeD.coeff (.inr j) (.inl y) =
      if j = 0 then
        Sum.elim (fun b ↦ (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) 0 y
      else 0 := by
  simp [boundedTypeD, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply]

/-- The coefficient `ι₁` from `ν₀` to `ν₁`. -/
@[simp]
theorem boundedTypeD_coeff_inr_inr (j j' : Fin 2) :
    C.boundedTypeD.coeff (.inr j) (.inr j') =
      if j = 0 ∧ j' = 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0 := by
  simp only [boundedTypeD, Matrix.fromBlocks_apply₂₂, Matrix.single_apply, @eq_comm _ (0 : Fin 2),
    @eq_comm _ (1 : Fin 2)]

/-! ### Boundedness -/

open scoped Classical in
/-- A height function on the generators of the bounded model which its coefficients increase when
the two simplified bases coincide. In increasing order: `ν₀` and the sources of the horizontal
arrows, the horizontal chains, the other generators of the basis `ξ`, and last `ν₁` and the vertical
chains. -/
private def boundedHeight : C.BoundedGen → ℕ
  | .inl (.inl a) => if a ∈ Set.range C.horizSource then 0 else Finset.univ.sup C.horizLength + 1
  | .inl (.inr (.inl ⟨v, k⟩)) => Finset.univ.sup C.horizLength + 2 + (C.vertLength v - k)
  | .inl (.inr (.inr (.inl ⟨_, k⟩))) => 1 + k
  | .inl (.inr (.inr (.inr _))) => 0
  | .inr j => if j = 0 then 0 else Finset.univ.sup C.horizLength + 2

/-- **The bounded model is bounded** when the vertically and horizontally simplified bases coincide,
whether or not `ξ₀ = η₀`: its coefficients then increase a height function. -/
theorem isBounded_boundedTypeD (hP : C.basisChange = 1) : C.boundedTypeD.IsBounded := by
  refine C.boundedTypeD.isBounded_of_lt (boundedHeight C) fun x y hxy ↦ ?_
  have hsup (h : H) := Finset.le_sup (f := C.horizLength) (Finset.mem_univ h)
  have hη : C.horizUnpaired ∉ Set.range C.horizSource := fun ⟨h, hh⟩ ↦
    C.horizSource_ne_horizUnpaired h hh
  have hT (h : H) : C.horizTarget h ∉ Set.range C.horizSource := fun ⟨h', hh⟩ ↦
    C.horizTarget_ne_horizSource h h' hh.symm
  contrapose! hxy
  rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
    rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i' <;>
    simp [hP, Matrix.one_apply] <;> grind [boundedHeight]

/-! ### The homotopy equivalence with the type `D` structure with framing `2τ` -/

private theorem boundedTypeD_coeff_eq : C.boundedTypeD.coeff = Matrix.fromBlocks
    ((C.typeD (2 * C.tau)).coeff - Matrix.vecMulVec (rho₁Col C) (rho₂Row C))
    (Matrix.vecMulVec (rho₁Col C) (Pi.single 1 1)) (Matrix.vecMulVec (Pi.single 0 1) (rho₂Row C))
    (Matrix.single 0 1 iota₁) :=
  (rfl)

/-- The torus algebra has no differential, so neither has any matrix over it. -/
private theorem map_matchedSummandDifferential {m n : Type*}
    (M : Matrix m n (matchedSummand R genusOne.pair 1)) :
    M.map (matchedSummandDifferential R genusOne.pair 1) = 0 := by
  ext
  simp

/-- The idempotent `ι₀` of `ξ₀` fixes the coefficient `ρ₁` out of it. -/
private theorem idMorphism_mulVec_rho₁Col :
    (C.typeD (2 * C.tau)).idMorphism *ᵥ rho₁Col C = rho₁Col C := by
  funext x
  rw [rho₁Col, Matrix.mulVec_single]
  rcases x with a | x <;> simp [Pi.single_apply, genusOne_pair_zero]

/-- The idempotent `ι₀` of the basis `ξ` fixes the coefficients `ρ₂` into it. -/
private theorem rho₂Row_vecMul_idMorphism :
    rho₂Row C ᵥ* (C.typeD (2 * C.tau)).idMorphism = rho₂Row C := by
  funext y
  rcases y with b | y <;>
    simp [rho₂Row, Matrix.vecMul, dotProduct, genusOne_pair_two]

/-- The morphism `F` from the type `D` structure with framing `2τ` to the bounded model:
`F ξ₀ = ι₀ ⊗ ξ₀ + ρ₁ ⊗ ν₀`, and `F x = ι ⊗ x` on the other generators. -/
private def boundedIncl :
    Matrix (C.Gen (2 * C.tau)) C.BoundedGen (matchedSummand R genusOne.pair 1) :=
  Matrix.fromCols (C.typeD (2 * C.tau)).idMorphism (Matrix.vecMulVec (rho₁Col C) (Pi.single 0 1))

/-- The morphism `G` from the bounded model back to the type `D` structure with framing `2τ`:
`G ν₁ = ρ₂ ⊗ η₀`, `G ν₀ = 0`, and `G x = ι ⊗ x` on the old generators. -/
private def boundedProj :
    Matrix C.BoundedGen (C.Gen (2 * C.tau)) (matchedSummand R genusOne.pair 1) :=
  Matrix.fromRows (C.typeD (2 * C.tau)).idMorphism (Matrix.vecMulVec (Pi.single 1 1) (rho₂Row C))

/-- The homotopy `H` of the bounded model, with the single coefficient `ι₁` from `ν₁` to `ν₀`. -/
private def boundedHomotopy :
    Matrix C.BoundedGen C.BoundedGen (matchedSummand R genusOne.pair 1) :=
  Matrix.fromBlocks 0 0 0 (Matrix.single 1 0 iota₁)

/-- `F` respects the idempotents: on the old generators it is the identity morphism, and `ρ₁`
starts at `ι₀` and ends at `ι₁`. -/
private theorem boundedIncl_mem_morphisms :
    boundedIncl C ∈ (C.typeD (2 * C.tau)).morphisms C.boundedTypeD := by
  rw [boundedIncl]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [TypeDStructure.mem_morphisms_iff]
  rintro x (y | j)
  · exact TypeDStructure.mem_morphisms_iff.1 hι x y
  · rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j <;>
        simp [rho₁Col, Matrix.vecMulVec_apply, genusOne_pair_zero, genusOne_pair_one]
    · simp [rho₁Col, Matrix.vecMulVec_apply, hx]

/-- `G` respects the idempotents: on the old generators it is the identity morphism, and `ρ₂`
starts at `ι₁` and ends at `ι₀`. -/
private theorem boundedProj_mem_morphisms :
    boundedProj C ∈ C.boundedTypeD.morphisms (C.typeD (2 * C.tau)) := by
  rw [boundedProj]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (x | j) y
  · exact TypeDStructure.mem_morphisms_iff.1 hι x y
  · rcases y with b | y
    · fin_cases j <;>
        simp [rho₂Row, Matrix.vecMulVec_apply, genusOne_pair_one, genusOne_pair_two]
    · simp [rho₂Row, Matrix.vecMulVec_apply]

/-- `H` respects the idempotents. -/
private theorem boundedHomotopy_mem_morphisms :
    boundedHomotopy C ∈ C.boundedTypeD.morphisms C.boundedTypeD := by
  rw [boundedHomotopy]
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (x | j) (y | j')
  · simp
  · simp
  · simp
  · fin_cases j <;> fin_cases j' <;> simp

variable [CharP R 2] in
/-- `F` is a cycle: the removed arrow `ξ₀ → ρ₁₂ ⊗ η₀` is the composite `ρ₁ ρ₂` through `ν₀`, and
the two coefficients `ρ₁` into `ν₁` cancel in characteristic two. -/
private theorem morphismDifferential_boundedIncl :
    (C.typeD (2 * C.tau)).morphismDifferential C.boundedTypeD (boundedIncl C) = 0 := by
  rw [boundedIncl]
  rw [TypeDStructure.morphismDifferential_apply, map_matchedSummandDifferential, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]
  have hN := (C.typeD (2 * C.tau)).coeff_mem_morphisms
  simp only [Matrix.mul_sub, TypeDStructure.idMorphism_mul hN, TypeDStructure.mul_idMorphism hN,
    Matrix.mul_vecMulVec, idMorphism_mulVec_rho₁Col, typeD_coeff_mulVec_rho₁Col,
    Matrix.vecMulVec_mul]
  refine Matrix.ext fun x y ↦ ?_
  rcases y with y | j
  · simp only [Matrix.add_apply, Matrix.fromCols_apply_inl, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec_single, Matrix.col_apply, Pi.single_eq_same, mul_one,
      MulOpposite.op_one, one_smul, sub_add_cancel]
    exact add_self_eq_zero_of_charTwo R _
  · simp only [Matrix.add_apply, Matrix.fromCols_apply_inr, Matrix.zero_apply,
      Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, add_zero]
    -- Both terms are `ρ₁` at `(ξ₀, ν₁)`, since `ρ₁ ι₁ = ρ₁`.
    rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j <;> simp [rho₁Col, Matrix.vecMul, dotProduct, Matrix.single_apply,
        genusOne_pair_one, add_self_eq_zero_of_charTwo R]
    · simp [rho₁Col, hx]

variable [CharP R 2] in
/-- `G` is a cycle: the removed arrow `ξ₀ → ρ₁₂ ⊗ η₀` is the composite `ρ₁ ρ₂` through `ν₁`, and
the two coefficients `ρ₂` out of `ν₀` cancel in characteristic two. -/
private theorem morphismDifferential_boundedProj :
    C.boundedTypeD.morphismDifferential (C.typeD (2 * C.tau)) (boundedProj C) = 0 := by
  rw [boundedProj]
  rw [TypeDStructure.morphismDifferential_apply, map_matchedSummandDifferential, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
  have hN := (C.typeD (2 * C.tau)).coeff_mem_morphisms
  simp only [Matrix.sub_mul, TypeDStructure.idMorphism_mul hN, TypeDStructure.mul_idMorphism hN,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, rho₂Row_vecMul_idMorphism,
    rho₂Row_vecMul_typeD_coeff]
  refine Matrix.ext fun x y ↦ ?_
  rcases x with x | j
  · simp only [Matrix.add_apply, Matrix.fromRows_apply_inl, Matrix.zero_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec_single, Matrix.col_apply, Pi.single_eq_same, mul_one,
      MulOpposite.op_one, one_smul, sub_add_cancel]
    exact add_self_eq_zero_of_charTwo R _
  · simp only [Matrix.add_apply, Matrix.fromRows_apply_inr, Matrix.zero_apply,
      Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, zero_add]
    -- Both terms are `ρ₂` at `(ν₀, η₀)`, since `ι₁ ρ₂ = ρ₂`.
    rcases y with b | y
    · fin_cases j <;> simp [rho₂Row, Matrix.mulVec, dotProduct, Matrix.single_apply,
        genusOne_pair_one, add_self_eq_zero_of_charTwo R]
    · simp [rho₂Row]

/-- `F G` is the identity: the coefficient `ρ₁` of `F` leads to `ν₀`, where `G` vanishes. -/
private theorem boundedIncl_mul_boundedProj :
    boundedIncl C * boundedProj C = (C.typeD (2 * C.tau)).idMorphism := by
  rw [boundedIncl, boundedProj]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [Matrix.fromCols_mul_fromRows, TypeDStructure.idMorphism_mul hι,
    Matrix.vecMulVec_mul_vecMulVec, dotProduct_single]
  simp

variable [CharP R 2] in
/-- `∂H = G F + 1`. -/
private theorem morphismDifferential_boundedHomotopy :
    C.boundedTypeD.morphismDifferential C.boundedTypeD (boundedHomotopy C) =
      boundedProj C * boundedIncl C + C.boundedTypeD.idMorphism := by
  rw [boundedHomotopy, boundedProj, boundedIncl]
  rw [TypeDStructure.morphismDifferential_apply, map_matchedSummandDifferential, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromRows_mul_fromCols]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, idMorphism_mulVec_rho₁Col, rho₂Row_vecMul_idMorphism,
    TypeDStructure.idMorphism_mul hι]
  refine Matrix.ext fun x y ↦ ?_
  -- Entrywise: the diagonal of `G F + 1` on the old generators cancels in characteristic two,
  -- `ρ₁ ι₁ = ρ₁` and `ι₁ ρ₂ = ρ₂` give the off-diagonal blocks, and the block at `ν₀, ν₁` of
  -- `G F` passes through `ρ₂ ρ₁ = 0`.
  rcases x with x | j <;> rcases y with y | j'
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.add_apply,
      TypeDStructure.idMorphism_apply, boundedTypeD_idem_inl, Sum.inl.injEq]
    split_ifs <;> simp [add_self_eq_zero_of_charTwo R]
  · rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j' <;> simp [rho₁Col, Matrix.vecMulVec_apply, genusOne_pair_one]
    · simp [rho₁Col, Matrix.vecMulVec_apply, hx]
  · rcases y with b | y
    · fin_cases j <;> simp [rho₂Row, Matrix.vecMulVec_apply, genusOne_pair_one]
    · simp [rho₂Row, Matrix.vecMulVec_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.vecMulVec_mulVec,
      rho₂Row_dotProduct_rho₁Col, MulOpposite.op_zero, zero_smul, Matrix.zero_vecMulVec,
      Matrix.zero_apply, zero_add, TypeDStructure.idMorphism_apply,
      boundedTypeD_idem_inr, Sum.inr.injEq]
    fin_cases j <;> fin_cases j' <;> simp

variable [CharP R 2] in
/-- **The type `D` structure with framing `2τ` is homotopy equivalent to its bounded model**, over a
ring of characteristic two. The morphisms are `F ξ₀ = ι₀ ⊗ ξ₀ + ρ₁ ⊗ ν₀` and `F x = ι ⊗ x` on the
other generators, from `C.typeD (2 * C.tau)` to the model, and `G ν₁ = ρ₂ ⊗ η₀`, `G ν₀ = 0` and
`G x = ι ⊗ x` on the old generators back. Both are cycles, `F G` is the identity, and the morphism
`H` of the model with the single coefficient `ι₁` from `ν₁` to `ν₀` satisfies `∂H = G F + 1`. -/
theorem exists_homotopyEquiv_typeD_boundedTypeD :
    ∃ F ∈ (C.typeD (2 * C.tau)).morphisms C.boundedTypeD,
    ∃ G ∈ C.boundedTypeD.morphisms (C.typeD (2 * C.tau)),
      (C.typeD (2 * C.tau)).morphismDifferential C.boundedTypeD F = 0 ∧
      C.boundedTypeD.morphismDifferential (C.typeD (2 * C.tau)) G = 0 ∧
      F * G = (C.typeD (2 * C.tau)).idMorphism ∧
      ∃ H ∈ C.boundedTypeD.morphisms C.boundedTypeD,
        C.boundedTypeD.morphismDifferential C.boundedTypeD H =
          G * F + C.boundedTypeD.idMorphism :=
  ⟨boundedIncl C, boundedIncl_mem_morphisms C, boundedProj C, boundedProj_mem_morphisms C,
    morphismDifferential_boundedIncl C, morphismDifferential_boundedProj C,
    boundedIncl_mul_boundedProj C, boundedHomotopy C, boundedHomotopy_mem_morphisms C,
    morphismDifferential_boundedHomotopy C⟩

end SimplifiedKnotComplex

end TauCeti
