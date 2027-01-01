/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.DehnTwist.Basic
public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

/-!
# The Dehn twist along the meridian raises the framing of a knot complement

Gluing the mapping cylinder of the Dehn twist `τ_m` along the meridian to the complement of a knot
with framing `n` gives the complement with framing `n + 1`. This file proves the corresponding
statement for the type `D` structures over the torus algebra that Lipshitz, Ozsváth and Thurston
compute from simplified bases of the knot Floer complex
(`TauCeti.SimplifiedKnotComplex.typeD`): in characteristic two, the box tensor product of the type
`DA` bimodule of `τ_m` with the structure of framing `n` is homotopy equivalent to the structure of
framing `n + 1`, for every integer `n`.

The box tensor product has the generators `p ⊗ ξ b` at `ι₀`, and `r ⊗ ξ b` and `q ⊗ x` at `ι₁`, for
the elements `b` of the basis of the knot complex and the generators `x` of the chains. Write the
generators `r ⊗ ξ b` in the horizontally simplified basis `η`.

* Each horizontal arrow `η s → η t` gives an arrow `r ⊗ η s → q ⊗ λ₀` with the idempotent `ι₁` as
  its coefficient, which comes from the operation `δ¹₂(r, ρ₃) = ι₁ ⊗ q`. Cancelling it leaves the
  chain `q ⊗ λ₁, …, q ⊗ λ_{ℓ-1}, r ⊗ η t`, of the same length. It starts at `p ⊗ η s` by
  `δ¹₃(p, ρ₃, ρ₂₃) = ρ₃ ⊗ q`, or by `δ¹₃(p, ρ₃, ρ₂) = ρ₃ ⊗ r` if `ℓ = 1`, and ends at `p ⊗ η t` by
  `δ¹₁(r) = ρ₂ ⊗ p`.
* The vertical chains are unchanged.
* If `n < 2τ`, the arrow `r ⊗ η₀ → q ⊗ μ_{m-1}` cancels in the same way and the unstable chain loses
  its last generator. If `2τ ≤ n`, the generator `r ⊗ η₀` is added to the end of the unstable chain.
  In both cases its length changes from `|n - 2τ|` to `|n + 1 - 2τ|`.

The homotopy equivalence does all these cancellations at once. Morphisms, homotopies and type `D`
structures are written as matrices over the torus algebra with one coordinate matrix over the ground
ring for each idempotent and chord, and the coordinate matrices are products of the change of basis
with `0`-`1` matrices of relations between the generators. Each equation then becomes a list of
identities between relations.

The hypotheses are that the horizontal arrows have positive lengths and pair off every element of
`η` except `η₀`, as they do for the horizontally simplified basis of a knot Floer complex; nothing
is assumed on the vertical arrows. The structures need not be bounded. That the structures and the
bimodule are the ones defined by counting holomorphic curves in bordered Heegaard diagrams is not
part of this file.

## Main results

* `TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_add_one_torusMeridianTwistBoxTypeD`:
  the Dehn twist along the meridian raises the framing of a knot complement by one.
* `TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_unknot_torusMeridianTwistBoxTypeD`:
  the case of the unknot, whose complements are the framed solid tori.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §10.2
  (the bimodule of `τ_m`, which takes an `n`-framed knot complement to an `n + 1`-framed one).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Theorem A.11 (the type `D` structures of knot complements).
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

/-! ### Matrices over the torus algebra -/

section Tor

variable {R : Type*} [CommRing R] {X Y Z : Type*}

/-- The matrix over the torus algebra with the given coordinates. -/
private def tor (I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix X Y R) :
    Matrix X Y (matchedSummand R genusOne.pair 1) :=
  I₀.map (· • oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)) +
    I₁.map (· • oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)) +
    A₁.map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1)) +
    A₂.map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) +
    A₃.map (· • oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)) +
    A₁₂.map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 2)) +
    A₂₃.map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3)) +
    A₁₂₃.map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3))

/-- Matrices over the torus algebra are added coordinatewise. -/
private theorem tor_add (I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ J₀ J₁ B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ : Matrix X Y R) :
    tor I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ + tor J₀ J₁ B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ =
      tor (I₀ + J₀) (I₁ + J₁) (A₁ + B₁) (A₂ + B₂) (A₃ + B₃) (A₁₂ + B₁₂) (A₂₃ + B₂₃)
        (A₁₂₃ + B₁₂₃) := by
  ext x y : 1
  simp only [tor, Matrix.add_apply, Matrix.map_apply, add_smul]
  abel_nf

private theorem tor_zero : tor (0 : Matrix X Y R) 0 0 0 0 0 0 0 = 0 := by
  ext
  simp [tor]

/-- The coordinates of a product, from the multiplication table of the torus algebra. -/
private theorem tor_mul [Fintype Y] (I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix X Y R)
    (J₀ J₁ B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ : Matrix Y Z R) :
    tor I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ * tor J₀ J₁ B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ =
      tor (I₀ * J₀) (I₁ * J₁) (I₀ * B₁ + A₁ * J₁) (I₁ * B₂ + A₂ * J₀) (I₀ * B₃ + A₃ * J₁)
        (I₀ * B₁₂ + A₁₂ * J₀ + A₁ * B₂) (I₁ * B₂₃ + A₂₃ * J₁ + A₂ * B₃)
        (I₀ * B₁₂₃ + A₁₂₃ * J₁ + A₁ * B₂₃ + A₁₂ * B₃) := by
  simp (disch := decide) only [tor, Matrix.add_mul, Matrix.mul_add, Matrix.map_smul_mul_map_smul,
    oneStrandChord_mul_oneStrandChord, oneStrandChord_mul_oneStrandChord_of_ne,
    oneStrandIdem_mul_oneStrandIdem, oneStrandIdem_mul_oneStrandChord,
    oneStrandChord_mul_oneStrandIdem]
  ext x y : 1
  simp [genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two, genusOne_pair_three, add_smul]
  abel

end Tor

/-! ### The type `D` structure of the box tensor product -/

section Algebra

variable {R : Type*} [CommRing R] {G K K' : Type*} [DecidableEq G]

/-- The coefficients of a type `D` structure with generators `G` at `ι₀` and `K` at `ι₁`, from one
matrix for each chord. -/
private def torD (A₁ : Matrix G K R) (A₂ : Matrix K G R) (A₃ : Matrix G K R)
    (A₁₂ : Matrix G G R) (A₂₃ : Matrix K K R) (A₁₂₃ : Matrix G K R) :
    Matrix (G ⊕ K) (G ⊕ K) (matchedSummand R genusOne.pair 1) :=
  tor 0 0 (.fromBlocks 0 A₁ 0 0) (.fromBlocks 0 0 A₂ 0) (.fromBlocks 0 A₃ 0 0)
    (.fromBlocks A₁₂ 0 0 0) (.fromBlocks 0 0 0 A₂₃) (.fromBlocks 0 A₁₂₃ 0 0)

/-- The coefficients of the box tensor product of the bimodule of the Dehn twist with a type `D`
structure with coefficients `torD`, on the generators `p ⊗ a`, `r ⊗ a` and `q ⊗ x` for `a` in `G`
and `x` in `K`. -/
private def torM [Fintype K] (A₁ : Matrix G K R) (A₂ : Matrix K G R) (A₃ : Matrix G K R)
    (A₁₂ : Matrix G G R) (A₂₃ : Matrix K K R) (A₁₂₃ : Matrix G K R) :
    Matrix (G ⊕ G ⊕ K) (G ⊕ G ⊕ K) (matchedSummand R genusOne.pair 1) :=
  tor 0 (.fromBlocks 0 0 0 (.fromBlocks 0 A₃ 0 0)) (.fromBlocks 0 (.fromCols 0 A₁) 0 0)
    (.fromBlocks 0 0 (.fromRows 1 0) 0)
    (.fromBlocks 0 (.fromCols (A₃ * A₂) (A₃ * A₂₃)) 0 0) 0
    (.fromBlocks 0 0 0 (.fromBlocks 0 0 A₂ A₂₃)) (.fromBlocks 0 (.fromCols A₁₂ A₁₂₃) 0 0)

/-- The matrix of a morphism `P` from the box tensor product: the identity on `p ⊗ a`, `S` on
`r ⊗ a`, and `Q` and `ρ₂ W` on `q ⊗ x`. -/
private def torG (S : Matrix G K' R) (Q : Matrix K K' R) (W : Matrix K G R) :
    Matrix (G ⊕ G ⊕ K) (G ⊕ K') (matchedSummand R genusOne.pair 1) :=
  tor (.fromBlocks 1 0 0 0) (.fromBlocks 0 0 0 (.fromRows S Q)) 0
    (.fromBlocks 0 0 (.fromRows 0 W) 0) 0 0 0 0

/-- The matrix of a morphism `F` to the box tensor product: the identity to `p ⊗ a`, `ρ₁ Z` and `S'`
to `r ⊗ a`, and `Q'` to `q ⊗ x`. -/
private def torF (Z : Matrix G G R) (S' : Matrix K' G R) (Q' : Matrix K' K R) :
    Matrix (G ⊕ K') (G ⊕ G ⊕ K) (matchedSummand R genusOne.pair 1) :=
  tor (.fromBlocks 1 0 0 0) (.fromBlocks 0 0 0 (.fromCols S' Q'))
    (.fromBlocks 0 (.fromCols Z 0) 0 0) 0 0 0 0 0

/-- The matrix of a homotopy of the box tensor product, with coefficient `W` from `q ⊗ x` to
`r ⊗ a`. -/
private def torH (W : Matrix K G R) :
    Matrix (G ⊕ G ⊕ K) (G ⊕ G ⊕ K) (matchedSummand R genusOne.pair 1) :=
  tor 0 (.fromBlocks 0 0 0 (.fromBlocks 0 0 W 0)) 0 0 0 0 0 0

/-- The identity morphism of a structure with the generators `X` at `ι₀` and `Y` at `ι₁`. -/
private def torOne (X Y : Type*) [DecidableEq X] [DecidableEq Y] :
    Matrix (X ⊕ Y) (X ⊕ Y) (matchedSummand R genusOne.pair 1) :=
  tor (.fromBlocks 1 0 0 0) (.fromBlocks 0 0 0 1) 0 0 0 0 0 0

/-- A matrix over the torus algebra vanishes when its coordinates do. -/
private theorem tor_eq_zero {X Y : Type*} {I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ : Matrix X Y R} (h₀ : I₀ = 0)
    (h₁ : I₁ = 0) (h₂ : A₁ = 0) (h₃ : A₂ = 0) (h₄ : A₃ = 0) (h₅ : A₁₂ = 0) (h₆ : A₂₃ = 0)
    (h₇ : A₁₂₃ = 0) : tor I₀ I₁ A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ = 0 := by
  rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, tor_zero]

variable [Fintype G] [Fintype K] [Fintype K'] [CharP R 2]
  {A₁ : Matrix G K R} {A₂ : Matrix K G R} {A₃ : Matrix G K R}
  {A₁₂ : Matrix G G R} {A₂₃ : Matrix K K R} {A₁₂₃ : Matrix G K R}
  {B₁ : Matrix G K' R} {B₂ : Matrix K' G R} {B₃ : Matrix G K' R}
  {B₁₂ : Matrix G G R} {B₂₃ : Matrix K' K' R} {B₁₂₃ : Matrix G K' R}
  {S : Matrix G K' R} {Q : Matrix K K' R} {W : Matrix K G R}
  {Z : Matrix G G R} {S' : Matrix K' G R} {Q' : Matrix K' K R}

/-- The conditions for the morphism `torG` to be a cycle. -/
private theorem torG_cycle (h₁₂ : A₁ * W = B₁₂) (h₁ : A₁ * Q = B₁)
    (h₁₂₃ : A₁₂ * S + A₁₂₃ * Q = B₁₂₃) (h₃ : A₃ * A₂ * S + A₃ * A₂₃ * Q = B₃)
    (hS₂ : S * B₂ + A₃ * W = 1) (hQ₃ : A₃ * Q = 0) (hS₂₃ : S * B₂₃ = 0) (hQ₂ : Q * B₂ = 0)
    (hQ₂₃ : Q * B₂₃ + W * B₃ = A₂ * S + A₂₃ * Q) :
    torG S Q W * torD B₁ B₂ B₃ B₁₂ B₂₃ B₁₂₃ + torM A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ * torG S Q W = 0 := by
  simp only [torG, torD, torM, tor_mul, tor_add, Matrix.fromBlocks_multiply, Matrix.fromRows_mul,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  apply tor_eq_zero
  · simp
  · simp [hQ₃]
  · simp [h₁, add_self_eq_zero_of_charTwo R]
  · simp [Matrix.fromBlocks_add, ← add_assoc, hS₂, hQ₂,
      add_self_eq_zero_of_charTwo R]
  · simp [h₃, add_self_eq_zero_of_charTwo R]
  · simp [h₁₂, add_self_eq_zero_of_charTwo R]
  · simp [Matrix.fromBlocks_add, hS₂₃, hQ₂₃, add_self_eq_zero_of_charTwo R]
  · simp [h₁₂₃, add_self_eq_zero_of_charTwo R]

omit [Fintype K'] [CharP R 2] in
/-- The product of the matrices `F` and `P` is the identity. -/
private theorem torF_mul_torG [DecidableEq K'] (hZS : Z * S = 0)
    (hQ : Q' * Q + S' * S = 1) (hW : Q' * W = 0) :
    torF Z S' Q' * torG S Q W = torOne G K' := by
  simp only [torG, torF, torOne, tor_mul]
  congr 1 <;>
    simp [Matrix.fromBlocks_multiply, Matrix.fromCols_mul_fromRows, hZS, hW, add_comm (S' * S), hQ]

/-- The conditions for the homotopy `torH` to have boundary `P F + 1`. -/
private theorem torH_boundary [DecidableEq K] (hZ : A₁ * W = Z) (h₁₂₃W : A₁₂₃ * W = 0)
    (h₂₃W : A₂₃ * W = 0) (hS : S * S' + A₃ * W = 1) (hSQ : S * Q' = 0) (hQS : Q * S' = 0)
    (hQ : Q * Q' + W * A₃ = 1) :
    torH W * torM A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ + torM A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ * torH W =
      torG S Q W * torF Z S' Q' + torOne G (G ⊕ K) := by
  have hS' : A₃ * W = S * S' + 1 := by
    rw [← hS, ← add_assoc, add_self_eq_zero_of_charTwo R, zero_add]
  have hQ' : W * A₃ = Q * Q' + 1 := by
    rw [← hQ, ← add_assoc, add_self_eq_zero_of_charTwo R, zero_add]
  simp only [torG, torF, torH, torM, torOne, tor_mul, tor_add, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromBlocks, Matrix.fromRows_mul_fromCols]
  congr 1
  · simp [add_self_eq_zero_of_charTwo R]
  · simp [Matrix.fromBlocks_add, hS', hQ', hSQ, hQS, ← Matrix.fromBlocks_one]
  · simp [hZ]
  · simp
  · simp [Matrix.mul_assoc, h₂₃W]
  · simp
  · simp [h₂₃W]
  · simp [h₁₂₃W]

end Algebra

/-! ### The box tensor product in coordinates -/

section Reindex

variable {R : Type*} [CommRing R] {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {T : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) X}
  {N : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) Z}

/-- A homotopy equivalence between `N` and `T` remains one after the generators of `T` are
relabelled. -/
private theorem exists_homotopyEquiv_reindex (e : X ≃ Y)
    {F : Matrix Z X (matchedSummand R genusOne.pair 1)} (hF : F ∈ N.morphisms T)
    {P : Matrix X Z (matchedSummand R genusOne.pair 1)} (hP : P ∈ T.morphisms N)
    {H : Matrix X X (matchedSummand R genusOne.pair 1)} (hH : H ∈ T.morphisms T)
    (hdF : N.morphismDifferential T F = 0) (hdP : T.morphismDifferential N P = 0)
    (hFP : F * P = N.idMorphism) (hdH : T.morphismDifferential T H = P * F + T.idMorphism) :
    ∃ F ∈ N.morphisms (T.reindex e), ∃ P ∈ (T.reindex e).morphisms N,
      N.morphismDifferential (T.reindex e) F = 0 ∧ (T.reindex e).morphismDifferential N P = 0 ∧
      F * P = N.idMorphism ∧ ∃ H ∈ (T.reindex e).morphisms (T.reindex e),
        (T.reindex e).morphismDifferential (T.reindex e) H = P * F + (T.reindex e).idMorphism := by
  have hN : N = N.reindex (.refl _) := by ext <;> simp
  have hF' := (TypeDStructure.reindex_mem_morphisms_reindex_iff (.refl _) e).2 hF
  have hP' := (TypeDStructure.reindex_mem_morphisms_reindex_iff e (.refl _)).2 hP
  have hdF' := TypeDStructure.morphismDifferential_reindex (N := N) (.refl _) T e F
  have hdP' := TypeDStructure.morphismDifferential_reindex (N := T) e N (.refl _) P
  rw [← hN] at hF' hP' hdF' hdP'
  refine ⟨_, hF', _, hP', by rw [hdF', hdF]; ext; simp, by rw [hdP', hdP]; ext; simp, ?_, _,
    (TypeDStructure.reindex_mem_morphisms_reindex_iff e e).2 hH, ?_⟩
  · simpa [Matrix.submatrix_mul_equiv] using hFP
  · rw [TypeDStructure.morphismDifferential_reindex, hdH, TypeDStructure.idMorphism_reindex]
    ext x y
    simp [Matrix.mul_apply]

end Reindex

section Box

variable {R : Type*} [CommRing R] [CharP R 2] {G K K' : Type*} [Fintype G] [DecidableEq G]
  [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']
  {N : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) (G ⊕ K)}
  {N' : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) (G ⊕ K')}
  (h₀ : ∀ a, N.idem (.inl a) = Set.rangeFactorization genusOne.pair 0)
  (h₁ : ∀ x, N.idem (.inr x) = Set.rangeFactorization genusOne.pair 1)
  (h₀' : ∀ a, N'.idem (.inl a) = Set.rangeFactorization genusOne.pair 0)
  (h₁' : ∀ x, N'.idem (.inr x) = Set.rangeFactorization genusOne.pair 1)

/-- The generators `p ⊗ a`, `r ⊗ a` and `q ⊗ x` of the box tensor product of the bimodule of the
Dehn twist with a type `D` structure having generators `a` at `ι₀` and `x` at `ι₁`. -/
private def boxGen :
    G ⊕ G ⊕ K → {p : MeridianTwistGen × (G ⊕ K) // p.1.rightIdem = N.idem p.2}
  | .inl a => ⟨(.p, .inl a), by simp [h₀]⟩
  | .inr (.inl a) => ⟨(.r, .inl a), by simp [h₀]⟩
  | .inr (.inr x) => ⟨(.q, .inr x), by simp [h₁]⟩

omit [CharP R 2] [DecidableEq G] [DecidableEq K] in
/-- Every generator of the box tensor product is of the form `p ⊗ a`, `r ⊗ a` or `q ⊗ x`. -/
private theorem boxGen_bijective : Function.Bijective (boxGen h₀ h₁) := by
  have hne : Set.rangeFactorization genusOne.pair 0 ≠ Set.rangeFactorization genusOne.pair 1 :=
    fun h ↦ by simpa [genusOne_pair_zero, genusOne_pair_one] using congrArg Subtype.val h
  constructor
  · rintro (a | a | x) (b | b | y) h <;> simp_all [boxGen]
  · rintro ⟨⟨_ | _ | _, a | x⟩, h⟩
    · exact ⟨.inl a, rfl⟩
    · simp [h₁, hne] at h
    · simp [h₀, hne.symm] at h
    · exact ⟨.inr (.inr x), rfl⟩
    · exact ⟨.inr (.inl a), rfl⟩
    · simp [h₁, hne] at h

/-- The labelling of the generators of the box tensor product. -/
private def boxEquiv :
    G ⊕ G ⊕ K ≃ {p : MeridianTwistGen × (G ⊕ K) // p.1.rightIdem = N.idem p.2} :=
  Equiv.ofBijective _ (boxGen_bijective h₀ h₁)

/-- The box tensor product of the bimodule of the Dehn twist with `N`, with its generators labelled
by `boxEquiv`. -/
private def twisted : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) (G ⊕ G ⊕ K) :=
  (torusMeridianTwistBoxTypeD N).reindex (boxEquiv h₀ h₁).symm

private theorem twisted_idem_p (a : G) :
    (twisted h₀ h₁).idem (.inl a) = Set.rangeFactorization genusOne.pair 0 := by
  simp [twisted, boxEquiv, boxGen]

private theorem twisted_idem_r (a : G) :
    (twisted h₀ h₁).idem (.inr (.inl a)) = Set.rangeFactorization genusOne.pair 1 := by
  simp [twisted, boxEquiv, boxGen]

private theorem twisted_idem_q (x : K) :
    (twisted h₀ h₁).idem (.inr (.inr x)) = Set.rangeFactorization genusOne.pair 1 := by
  simp [twisted, boxEquiv, boxGen]

/-- The coefficients of the box tensor product with a type `D` structure with coefficients `torD`
are `torM`. -/
private theorem twisted_coeff {A₁ : Matrix G K R} {A₂ : Matrix K G R} {A₃ : Matrix G K R}
    {A₁₂ : Matrix G G R} {A₂₃ : Matrix K K R} {A₁₂₃ : Matrix G K R}
    (hN : N.coeff = torD A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃) :
    (twisted h₀ h₁).coeff = torM A₁ A₂ A₃ A₁₂ A₂₃ A₁₂₃ := by
  ext x y : 1
  rw [twisted, TypeDStructure.reindex_coeff, torusMeridianTwistBoxTypeD_coeff, hN]
  rcases x with a | a | x <;> rcases y with b | b | y <;>
    simp [boxEquiv, boxGen, torusMeridianTwistTypeDA_coeff_one, torusMeridianTwistTypeDA_coeff_two,
      torD, torM, tor, Fintype.sum_sum_type, Matrix.mul_apply, Finset.sum_smul,
      Matrix.one_apply] <;>
    abel

omit [CharP R 2] in
include h₀ h₁ in
private theorem idMorphism_eq_torOne : N.idMorphism = torOne G K := by
  ext (a | x) (b | y) : 1 <;> simp [torOne, tor, Matrix.one_apply, h₀, h₁]

private theorem idMorphism_twisted : (twisted h₀ h₁).idMorphism = torOne G (G ⊕ K) := by
  ext (a | a | x) (b | b | y) : 1 <;>
    simp [torOne, tor, Matrix.one_apply, twisted_idem_p, twisted_idem_q, twisted_idem_r]

omit [DecidableEq K'] in
include h₀' h₁' in
private theorem torG_mem_morphisms (S : Matrix G K' R) (Q : Matrix K K' R) (W : Matrix K G R) :
    torG S Q W ∈ (twisted h₀ h₁).morphisms N' := by
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (a | a | x) (b | y) <;>
    simp [torG, tor, twisted_idem_p, twisted_idem_q, twisted_idem_r, h₀', h₁', genusOne_pair_zero,
      genusOne_pair_one, genusOne_pair_two, Matrix.one_apply]

omit [DecidableEq K'] in
include h₀' h₁' in
private theorem torF_mem_morphisms (Z : Matrix G G R) (S' : Matrix K' G R) (Q' : Matrix K' K R) :
    torF Z S' Q' ∈ N'.morphisms (twisted h₀ h₁) := by
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (a | x) (b | b | y) <;>
    simp [torF, tor, twisted_idem_p, twisted_idem_q, twisted_idem_r, h₀', h₁', genusOne_pair_zero,
      genusOne_pair_one, Matrix.one_apply]

private theorem torH_mem_morphisms (W : Matrix K G R) :
    torH W ∈ (twisted h₀ h₁).morphisms (twisted h₀ h₁) := by
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (a | a | x) (b | b | y) <;>
    simp [torH, tor, twisted_idem_p, twisted_idem_q, twisted_idem_r]

/-- A pair of morphisms `F` and `P` and a homotopy `H` for the relabelled box tensor product give a
homotopy equivalence with the box tensor product itself. That `F` is a cycle follows from the other
equations. -/
private theorem exists_homotopyEquiv_of_twisted
    {F : Matrix (G ⊕ K') (G ⊕ G ⊕ K) (matchedSummand R genusOne.pair 1)}
    (hF : F ∈ N'.morphisms (twisted h₀ h₁))
    {P : Matrix (G ⊕ G ⊕ K) (G ⊕ K') (matchedSummand R genusOne.pair 1)}
    (hP : P ∈ (twisted h₀ h₁).morphisms N')
    {H : Matrix (G ⊕ G ⊕ K) (G ⊕ G ⊕ K) (matchedSummand R genusOne.pair 1)}
    (hH : H ∈ (twisted h₀ h₁).morphisms (twisted h₀ h₁))
    (hdP : (twisted h₀ h₁).morphismDifferential N' P = 0) (hFP : F * P = N'.idMorphism)
    (hdH : (twisted h₀ h₁).morphismDifferential (twisted h₀ h₁) H =
      P * F + torOne G (G ⊕ K)) :
    ∃ F ∈ N'.morphisms (torusMeridianTwistBoxTypeD N),
      ∃ P ∈ (torusMeridianTwistBoxTypeD N).morphisms N',
        N'.morphismDifferential (torusMeridianTwistBoxTypeD N) F = 0 ∧
        (torusMeridianTwistBoxTypeD N).morphismDifferential N' P = 0 ∧
        F * P = N'.idMorphism ∧
        ∃ H ∈ (torusMeridianTwistBoxTypeD N).morphisms (torusMeridianTwistBoxTypeD N),
          (torusMeridianTwistBoxTypeD N).morphismDifferential (torusMeridianTwistBoxTypeD N) H =
            P * F + (torusMeridianTwistBoxTypeD N).idMorphism := by
  rw [← idMorphism_twisted h₀ h₁] at hdH
  have hd := isUngradedDGAlgebra_matchedSummandDifferential (R := R) (M := genusOne.pair) 1
  have hι (s : Set.range genusOne.pair) :
      matchedSummandDifferential R genusOne.pair 1 (oneStrandIdem R genusOne.pair s) = 0 :=
    matchedSummandDifferential_apply_of_le_one le_rfl _
  -- `P ∂F = ∂(P F) = ∂(∂H + 1) = 0`, and `F P = 1`, so `∂F = 0`.
  have hPF : P * F = (twisted h₀ h₁).morphismDifferential (twisted h₀ h₁) H +
      (twisted h₀ h₁).idMorphism := by
    rw [hdH, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]
  have hPdF : P * N'.morphismDifferential (twisted h₀ h₁) F = 0 := by
    have := TypeDStructure.morphismDifferential_mul (N := twisted h₀ h₁) (N' := N')
      (N'' := twisted h₀ h₁) hd P F
    rw [hdP, Matrix.zero_mul, zero_add, hPF, map_add,
      TypeDStructure.morphismDifferential_morphismDifferential hd,
      TypeDStructure.morphismDifferential_idMorphism _ hι, add_zero] at this
    exact this.symm
  have hdF : N'.morphismDifferential (twisted h₀ h₁) F = 0 := by
    rw [← TypeDStructure.idMorphism_mul
      (TypeDStructure.morphismDifferential_mem_morphisms hd hι hF), ← hFP, Matrix.mul_assoc, hPdF,
      Matrix.mul_zero]
  have hM : torusMeridianTwistBoxTypeD N = (twisted h₀ h₁).reindex (boxEquiv h₀ h₁) := by
    ext <;> simp [twisted]
  rw [hM]
  exact exists_homotopyEquiv_reindex _ hF hP hH hdF hdP hFP hdH

end Box

/-! ### Matrices of relations -/

section Rel

variable {R : Type*} [CommRing R] {X Y Z : Type*}

open scoped Classical in
variable (R) in
/-- The truth value of a proposition as an element `0` or `1` of `R`. -/
private def truth (p : Prop) : R := if p then 1 else 0

private theorem truth_eq (p : Prop) [Decidable p] : truth R p = if p then 1 else 0 := by
  by_cases hp : p <;> simp [truth, hp]

variable (R) in
/-- The `0`-`1` matrix of a relation. For a partial injection this is the matrix `PEquiv.toMatrix`,
but several vertical arrows may share an endpoint, so the relations below are not all of that
form. -/
private def relMat (r : X → Y → Prop) : Matrix X Y R :=
  Matrix.of fun x y ↦ truth R (r x y)

private theorem relMat_apply (r : X → Y → Prop) (x : X) (y : Y) :
    relMat R r x y = truth R (r x y) :=
  (rfl)

private theorem relMat_transpose (r : X → Y → Prop) : (relMat R r)ᵀ = relMat R fun y x ↦ r x y :=
  (rfl)

/-- The product of the `0`-`1` matrices of two relations is that of their composite, when at most
one middle element relates any two given ones. -/
private theorem relMat_mul [Fintype Y] {r : X → Y → Prop} {s : Y → Z → Prop}
    (h : ∀ x z y y', r x y → s y z → r x y' → s y' z → y = y') :
    relMat R r * relMat R s = relMat R fun x z ↦ ∃ y, r x y ∧ s y z := by
  classical
  ext x z
  simp only [Matrix.mul_apply, relMat_apply, truth_eq, ite_mul, one_mul, zero_mul, ← ite_and]
  split_ifs with hex
  · obtain ⟨y, hy⟩ := hex
    rw [Fintype.sum_eq_single y fun y' hy' ↦
        ite_eq_right fun hc ↦ hy' (h x z _ _ hc.1 hc.2 hy.1 hy.2),
      ite_eq_left hy]
  · exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun hy ↦ hex ⟨y, hy⟩

private theorem relMat_eq_zero {r : X → Y → Prop} (h : ∀ x y, ¬ r x y) : relMat R r = 0 := by
  ext x y
  simp [relMat_apply, truth_eq, h]

/-- The sum of the `0`-`1` matrices of disjoint relations is that of their union. -/
private theorem relMat_add {r s : X → Y → Prop} (h : ∀ x y, r x y → ¬ s x y) :
    relMat R r + relMat R s = relMat R fun x y ↦ r x y ∨ s x y := by
  ext x y
  by_cases hr : r x y <;> by_cases hs : s x y <;> simp_all [relMat_apply, truth_eq]

private theorem relMat_congr {r s : X → Y → Prop} (h : ∀ x y, r x y ↔ s x y) :
    relMat R r = relMat R s := by
  rw [show r = s from funext₂ fun x y ↦ propext (h x y)]

private theorem relMat_eq_one [DecidableEq X] {r : X → X → Prop} (h : ∀ x y, r x y ↔ x = y) :
    relMat R r = 1 := by
  ext x y
  simp [relMat_apply, truth_eq, h, Matrix.one_apply]

/-- The `0`-`1` matrix of a partial injection times its transpose is the projection onto the
domain. -/
private theorem relMat_mul_transpose_self [Fintype Y] {r : X → Y → Prop}
    (h₁ : ∀ x y y', r x y → r x y' → y = y') (h₂ : ∀ x x' y, r x y → r x' y → x = x') :
    relMat R r * (relMat R r)ᵀ = relMat R fun x x' ↦ x = x' ∧ ∃ y, r x y := by
  rw [relMat_transpose, relMat_mul fun x _ y y' h _ h' _ ↦ h₁ x y y' h h']
  exact relMat_congr fun x x' ↦ ⟨fun ⟨y, h, h'⟩ ↦ ⟨h₂ x x' y h h', y, h⟩,
    fun ⟨h, y, hy⟩ ↦ ⟨y, hy, h ▸ hy⟩⟩

/-- The transpose of the `0`-`1` matrix of a partial injection times the matrix is the projection
onto the range. -/
private theorem relMat_transpose_mul_self [Fintype X] {r : X → Y → Prop}
    (h₁ : ∀ x y y', r x y → r x y' → y = y') (h₂ : ∀ x x' y, r x y → r x' y → x = x') :
    (relMat R r)ᵀ * relMat R r = relMat R fun y y' ↦ y = y' ∧ ∃ x, r x y :=
  relMat_mul_transpose_self (fun y x x' ↦ h₂ x x' y) fun y y' x ↦ h₁ x y y'

/-- Complementary projections sum to `1`. -/
private theorem relMat_projection_add [DecidableEq X] {p q : X → Prop} (h : ∀ x, q x ↔ ¬p x) :
    (relMat R fun x y ↦ x = y ∧ p x) + relMat R (fun x y ↦ x = y ∧ q x) = 1 := by
  rw [relMat_add fun x y hp hq ↦ (h x).1 hq.2 hp.2]
  exact relMat_eq_one fun x y ↦ by grind

end Rel

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-- The relation of the coefficient `ρ₁`: from `ξ` at the start of a vertical arrow to the generator
at index `0` of its chain and, when `n < 2τ`, from `ξ₀` to the first generator of the unstable
chain. -/
private def rel₁ : G → C.ChainGen n → Prop
  | a, .inl ⟨v, k⟩ => a = C.vertSource v ∧ (k : ℕ) = 0
  | _, .inr (.inl _) => False
  | a, .inr (.inr j) => n < 2 * C.tau ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0

/-- The relation of the coefficient `ρ₂`: from the last generator of a horizontal chain to `η` at
the end of the arrow and, when `2τ < n`, from the last generator of the unstable chain to `η₀`. The
second argument indexes the basis `η`. -/
private def rel₂ : C.ChainGen n → G → Prop
  | .inl _, _ => False
  | .inr (.inl ⟨h, k⟩), c => (k : ℕ) + 1 = C.horizLength h ∧ c = C.horizTarget h
  | .inr (.inr j), c => 2 * C.tau < n ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs ∧ c = C.horizUnpaired

/-- The transpose of the relation of the coefficient `ρ₃`: a horizontal chain receives `ρ₃` at its
first generator from `η` at the start of the arrow and, when `n < 2τ`, the unstable chain receives
it at its last generator from `η₀`. The second argument indexes the basis `η`. -/
private def rel₃ : C.ChainGen n → G → Prop
  | .inl _, _ => False
  | .inr (.inl ⟨h, k⟩), c => (k : ℕ) = 0 ∧ c = C.horizSource h
  | .inr (.inr j), c => n < 2 * C.tau ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs ∧ c = C.horizUnpaired

/-- The relation of the coefficient `ρ₁₂`: from `ξ₀` to `η₀` when `n = 2τ`. The second argument
indexes the basis `η`. -/
private def rel₁₂ (a c : G) : Prop := n = 2 * C.tau ∧ a = C.vertUnpaired ∧ c = C.horizUnpaired

/-- The relation of the coefficient `ρ₂₃`, between consecutive generators of a chain. -/
private def rel₂₃ : C.ChainGen n → C.ChainGen n → Prop
  | .inl ⟨v, k⟩, .inl ⟨v', k'⟩ => v = v' ∧ (k : ℕ) = k' + 1
  | .inr (.inl ⟨h, k⟩), .inr (.inl ⟨h', k'⟩) => h = h' ∧ (k' : ℕ) = k + 1
  | .inr (.inr j), .inr (.inr j') =>
    n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨ 2 * C.tau < n ∧ (j' : ℕ) = j + 1
  | _, _ => False

/-- The relation of the coefficient `ρ₁₂₃`: from `ξ` at the end of a vertical arrow to the last
generator of its chain and, when `2τ < n`, from `ξ₀` to the first generator of the unstable
chain. -/
private def rel₁₂₃ : G → C.ChainGen n → Prop
  | a, .inl ⟨v, k⟩ => a = C.vertTarget v ∧ (k : ℕ) + 1 = C.vertLength v
  | _, .inr (.inl _) => False
  | a, .inr (.inr j) => 2 * C.tau < n ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0

/-- The relation between the generators of the chains in framing `n` and those in framing `n + 1`
given by the morphism `P`: the identity on vertical chains, a shift by one on horizontal chains, and
equality of indices on the unstable chains. -/
private def relShift : C.ChainGen n → C.ChainGen (n + 1) → Prop
  | .inl ⟨v, k⟩, .inl ⟨v', k'⟩ => v = v' ∧ (k : ℕ) = k'
  | .inr (.inl ⟨h, k⟩), .inr (.inl ⟨h', k'⟩) => h = h' ∧ (k : ℕ) = k' + 1
  | .inr (.inr j), .inr (.inr j') => (j : ℕ) = j'
  | _, _ => False

/-- The coefficients of the type `D` structure of a knot complement, in terms of its relations and
the change of basis from `ξ` to `η`. -/
private theorem typeD_coeff_eq :
    (C.typeD n).coeff = torD (relMat R (C.rel₁ n))
      (relMat R (C.rel₂ n) * (C.basisChange : Matrix G G R))
      ((↑C.basisChange⁻¹ : Matrix G G R) * (relMat R (C.rel₃ n))ᵀ)
      (relMat R (C.rel₁₂ n) * (C.basisChange : Matrix G G R))
      (relMat R (C.rel₂₃ n)) (relMat R (C.rel₁₂₃ n)) := by
  ext x y : 1
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [torD, tor, rel₁, rel₂, rel₃, rel₁₂, rel₂₃, rel₁₂₃, relMat_apply, truth_eq,
      Matrix.mul_apply, ite_and, ite_smul]

/-! ### Identities between the relations -/

/-- Unfold the relations and split the quantifiers over the generators of the chains into one
statement for each kind of chain. Every identity below is then linear arithmetic of the indices. -/
local macro "rel_cases" : tactic =>
  `(tactic| (
    simp only [Sum.forall, Sigma.forall, Sum.exists, Sigma.exists, rel₁, rel₂, rel₃, rel₁₂, rel₂₃,
      rel₁₂₃, relShift, false_and, and_false, exists_false, or_false, false_or, Fin.exists_iff,
      Fin.forall_iff]))

section Relations

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G]
  (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-- The change of basis cancels its inverse inside a product. -/
private theorem mul_basisChange_mul_inv_mul {X Y : Type*} (M : Matrix X G R) (N : Matrix G Y R) :
    M * (C.basisChange : Matrix G G R) * ((↑C.basisChange⁻¹ : Matrix G G R) * N) = M * N := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ N, Units.mul_inv, Matrix.one_mul]

private theorem rel₂_mul_rel₃_transpose :
    relMat R (C.rel₂ n) * (relMat R (C.rel₃ n))ᵀ = 0 := by
  rw [relMat_transpose, relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind [C.horizTarget_ne_horizSource, C.horizSource_ne_horizUnpaired,
      C.horizTarget_ne_horizUnpaired]
  · rel_cases
    grind [C.horizTarget_ne_horizSource, C.horizSource_ne_horizUnpaired,
      C.horizTarget_ne_horizUnpaired]

private theorem rel₁₂_mul_rel₂_transpose :
    relMat R (C.rel₁₂ n) * (relMat R (C.rel₂ n))ᵀ = 0 := by
  rw [relMat_transpose, relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind [C.horizTarget_ne_horizUnpaired]
  · rel_cases
    grind [C.horizTarget_ne_horizUnpaired]

private theorem relShift_right_unique (x : C.ChainGen n) (y y' : C.ChainGen (n + 1)) :
    C.relShift n x y → C.relShift n x y' → y = y' := by
  revert x y y'
  rel_cases
  grind

private theorem relShift_left_unique (x x' : C.ChainGen n) (y : C.ChainGen (n + 1)) :
    C.relShift n x y → C.relShift n x' y → x = x' := by
  revert x x' y
  rel_cases
  grind

private theorem rel₃_right_unique (x : C.ChainGen n) (c c' : G) :
    C.rel₃ n x c → C.rel₃ n x c' → c = c' := by
  revert x
  rel_cases
  grind

private theorem rel₃_left_unique (hs : Function.Injective C.horizSource) (x x' : C.ChainGen n)
    (c : G) : C.rel₃ n x c → C.rel₃ n x' c → x = x' := by
  revert x x'
  rel_cases
  grind [Function.Injective, C.horizSource_ne_horizUnpaired]

private theorem rel₂_right_unique (x : C.ChainGen n) (c c' : G) :
    C.rel₂ n x c → C.rel₂ n x c' → c = c' := by
  revert x
  rel_cases
  grind

private theorem rel₂_left_unique (ht : Function.Injective C.horizTarget) (x x' : C.ChainGen n)
    (c : G) : C.rel₂ n x c → C.rel₂ n x' c → x = x' := by
  revert x x'
  rel_cases
  grind [Function.Injective, C.horizTarget_ne_horizUnpaired]

end Relations

section Combinatorics

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [Fintype H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

private theorem rel₁_mul_rel₃ :
    relMat R (C.rel₁ n) * relMat R (C.rel₃ n) = relMat R (C.rel₁₂ (n + 1)) := by
  rw [relMat_mul]
  · refine relMat_congr ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₁_mul_relShift :
    relMat R (C.rel₁ n) * relMat R (C.relShift n) = relMat R (C.rel₁ (n + 1)) := by
  rw [relMat_mul]
  · refine relMat_congr ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₃_transpose_mul_relShift :
    (relMat R (C.rel₃ n))ᵀ * relMat R (C.relShift n) = 0 := by
  rw [relMat_transpose, relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₂_transpose_mul_rel₂₃ :
    (relMat R (C.rel₂ n))ᵀ * relMat R (C.rel₂₃ n) = 0 := by
  rw [relMat_transpose, relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem relShift_mul_rel₂ :
    relMat R (C.relShift n) * relMat R (C.rel₂ (n + 1)) = 0 := by
  rw [relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₁₂₃_mul_rel₃ :
    relMat R (C.rel₁₂₃ n) * relMat R (C.rel₃ n) = 0 := by
  rw [relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₂₃_mul_rel₃ :
    relMat R (C.rel₂₃ n) * relMat R (C.rel₃ n) = 0 := by
  rw [relMat_mul]
  · refine relMat_eq_zero ?_
    rel_cases
    grind
  · rel_cases
    grind

private theorem rel₁₂₃_mul_relShift_add :
    relMat R (C.rel₁₂₃ n) * relMat R (C.relShift n) +
        relMat R (C.rel₁₂ n) * (relMat R (C.rel₂ (n + 1)))ᵀ =
      relMat R (C.rel₁₂₃ (n + 1)) := by
  rw [relMat_transpose, relMat_mul, relMat_mul, relMat_add]
  · refine relMat_congr ?_
    rel_cases
    grind [C.horizTarget_ne_horizUnpaired]
  all_goals
    rel_cases
    grind [C.horizTarget_ne_horizUnpaired]

private theorem relShift_mul_transpose_add [DecidableEq V] [DecidableEq H]
    (hs : Function.Injective C.horizSource) :
    relMat R (C.relShift n) * (relMat R (C.relShift n))ᵀ +
        relMat R (C.rel₃ n) * (relMat R (C.rel₃ n))ᵀ = 1 := by
  rw [relMat_mul_transpose_self (C.relShift_right_unique n) (C.relShift_left_unique n),
    relMat_mul_transpose_self (C.rel₃_right_unique n) (C.rel₃_left_unique n hs)]
  refine relMat_projection_add ?_
  simp only [Sum.forall, Sigma.forall, Fin.forall_iff]
  refine ⟨?_, ?_, ?_⟩ <;> [intros; rintro h (_ | k) hk; intros] <;>
    simp [rel₃, relShift, Fin.exists_iff] <;> grind

private theorem relShift_transpose_mul_add [DecidableEq V] [DecidableEq H]
    (ht : Function.Injective C.horizTarget) :
    (relMat R (C.relShift n))ᵀ * relMat R (C.relShift n) +
        relMat R (C.rel₂ (n + 1)) * (relMat R (C.rel₂ (n + 1)))ᵀ = 1 := by
  rw [relMat_transpose_mul_self (C.relShift_right_unique n) (C.relShift_left_unique n),
    relMat_mul_transpose_self (C.rel₂_right_unique _) (C.rel₂_left_unique _ ht)]
  refine relMat_projection_add ?_
  rel_cases
  grind

private theorem rel₂_transpose_mul_add (hlen : ∀ h, 0 < C.horizLength h)
    (hpair : Function.Bijective
      (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired)) :
    (relMat R (C.rel₂ (n + 1)))ᵀ * relMat R (C.rel₂ (n + 1)) +
        (relMat R (C.rel₃ n))ᵀ * relMat R (C.rel₃ n) = 1 := by
  have hs := horizSource_injective hpair
  have ht := horizTarget_injective hpair
  have hsurj (c : G) : (∃ h, C.horizSource h = c) ∨ (∃ h, C.horizTarget h = c) ∨
      c = C.horizUnpaired := by
    obtain ⟨(h | h) | u, hc⟩ := hpair.surjective c
    exacts [.inl ⟨h, hc⟩, .inr (.inl ⟨h, hc⟩), .inr (.inr hc.symm)]
  rw [relMat_transpose_mul_self (C.rel₂_right_unique _) (C.rel₂_left_unique _ ht),
    relMat_transpose_mul_self (C.rel₃_right_unique n) (C.rel₃_left_unique n hs)]
  refine relMat_projection_add fun c ↦ ?_
  -- `c` is a source, a target or `η₀`, and only one of these.
  rcases hsurj c with ⟨h, rfl⟩ | ⟨h, rfl⟩ | rfl
  · refine iff_of_true ⟨.inr (.inl ⟨h, 0, hlen h⟩), rfl, rfl⟩ ?_
    rel_cases
    grind [C.horizSource_ne_horizUnpaired, C.horizTarget_ne_horizUnpaired,
      C.horizTarget_ne_horizSource]
  · refine iff_of_false ?_ (not_not.2
      ⟨.inr (.inl ⟨h, C.horizLength h - 1, Nat.sub_one_lt (hlen h).ne'⟩), ?_, rfl⟩)
    · rel_cases
      grind [C.horizSource_ne_horizUnpaired, C.horizTarget_ne_horizUnpaired,
        C.horizTarget_ne_horizSource]
    · exact Nat.sub_add_cancel (hlen h)
  · rcases lt_or_ge n (2 * C.tau) with hn | hn
    · refine iff_of_true ⟨.inr (.inr ⟨(n - 2 * C.tau).natAbs - 1, by omega⟩), hn, ?_, rfl⟩ ?_
      · exact Nat.sub_add_cancel (by omega)
      · rel_cases
        grind [C.horizTarget_ne_horizUnpaired]
    · refine iff_of_false ?_ (not_not.2
        ⟨.inr (.inr ⟨(n + 1 - 2 * C.tau).natAbs - 1, by omega⟩), by omega, ?_, rfl⟩)
      · rel_cases
        grind [C.horizSource_ne_horizUnpaired]
      · exact Nat.sub_add_cancel (by omega)

/-- The common value of the two sides of the coefficient `ρ₂₃` of `∂P = 0`: consecutive generators
of the chains in framing `n`, labelled in framing `n + 1`. -/
private def relStep : C.ChainGen n → C.ChainGen (n + 1) → Prop
  | .inl ⟨v, k⟩, .inl ⟨v', k'⟩ => v = v' ∧ (k : ℕ) = k' + 1
  | .inr (.inl ⟨h, k⟩), .inr (.inl ⟨h', k'⟩) => h = h' ∧ (k : ℕ) = k'
  | .inr (.inr j), .inr (.inr j') => n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨
      2 * C.tau ≤ n ∧ (j' : ℕ) = j + 1
  | _, _ => False

private theorem relShift_mul_rel₂₃_add (hs : Function.Injective C.horizSource) :
    relMat R (C.relShift n) * relMat R (C.rel₂₃ (n + 1)) +
        relMat R (C.rel₃ n) * (relMat R (C.rel₃ (n + 1)))ᵀ =
      relMat R (C.relStep n) := by
  have h₁ : relMat R (C.relShift n) * relMat R (C.rel₂₃ (n + 1)) =
      relMat R fun x z ↦ C.relStep n x z ∧ ∀ c, ¬C.rel₃ n x c := by
    rw [relMat_mul fun x _ y y' h _ h' _ ↦ C.relShift_right_unique n x y y' h h']
    refine relMat_congr ?_
    simp only [relStep]
    simp only [Sum.forall, Sigma.forall, Fin.forall_iff]
    refine ⟨?_, ?_, ?_⟩ <;> [intros; rintro h (_ | k) hk; intros] <;>
      simp [rel₃, rel₂₃, relShift, Fin.exists_iff] <;> grind
  have h₂ : relMat R (C.rel₃ n) * (relMat R (C.rel₃ (n + 1)))ᵀ =
      relMat R fun x z ↦ C.relStep n x z ∧ ∃ c, C.rel₃ n x c := by
    rw [relMat_transpose, relMat_mul fun x _ y y' h _ h' _ ↦ C.rel₃_right_unique n x y y' h h']
    refine relMat_congr ?_
    simp only [relStep]
    rel_cases
    grind [Function.Injective, C.horizSource_ne_horizUnpaired]
  rw [h₁, h₂, relMat_add fun x z h h' ↦ h'.2.elim h.2]
  exact relMat_congr fun x z ↦ by grind

private theorem rel₂₃_mul_relShift_add (ht : Function.Injective C.horizTarget) :
    relMat R (C.rel₂₃ n) * relMat R (C.relShift n) +
        relMat R (C.rel₂ n) * (relMat R (C.rel₂ (n + 1)))ᵀ =
      relMat R (C.relStep n) := by
  have h₁ : relMat R (C.rel₂₃ n) * relMat R (C.relShift n) =
      relMat R fun x z ↦ C.relStep n x z ∧ ∀ c, ¬C.rel₂ n x c := by
    rw [relMat_mul fun _ z y y' _ h _ h' ↦ C.relShift_left_unique n y y' z h h']
    refine relMat_congr ?_
    simp only [relStep]
    simp only [Sum.forall, Sigma.forall, Fin.forall_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [rel₂, rel₂₃, relShift, Fin.exists_iff] <;> grind
  have h₂ : relMat R (C.rel₂ n) * (relMat R (C.rel₂ (n + 1)))ᵀ =
      relMat R fun x z ↦ C.relStep n x z ∧ ∃ c, C.rel₂ n x c := by
    rw [relMat_transpose, relMat_mul fun x _ y y' h _ h' _ ↦ C.rel₂_right_unique n x y y' h h']
    refine relMat_congr ?_
    simp only [relStep]
    rel_cases
    grind [Function.Injective, C.horizTarget_ne_horizUnpaired]
  rw [h₁, h₂, relMat_add fun x z h h' ↦ h'.2.elim h.2]
  exact relMat_congr fun x z ↦ by grind

private theorem rel₃_transpose_mul_add (hlen : ∀ h, 0 < C.horizLength h)
    (hpair : Function.Bijective
      (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired)) :
    (relMat R (C.rel₃ n))ᵀ * (relMat R (C.rel₂₃ n) * relMat R (C.relShift n) +
      relMat R (C.rel₂ n) * (relMat R (C.rel₂ (n + 1)))ᵀ) = (relMat R (C.rel₃ (n + 1)))ᵀ := by
  rw [rel₂₃_mul_relShift_add C n (horizTarget_injective hpair),
    ← relShift_mul_rel₂₃_add C n (horizSource_injective hpair), Matrix.mul_add,
    ← Matrix.mul_assoc, rel₃_transpose_mul_relShift, Matrix.zero_mul, zero_add,
    ← Matrix.mul_assoc, eq_sub_of_add_eq' (rel₂_transpose_mul_add C n hlen hpair), Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, rel₂_mul_rel₃_transpose, Matrix.mul_zero, sub_zero]

end Combinatorics

/-! ### The Dehn twist raises the framing by one -/

section Framing

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [Fintype H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-- The targets of `ρ₂` in framing `n + 1` and the sources of `ρ₃` in framing `n` make up the basis
`η`, so the two projections onto them, written in the basis `ξ`, sum to `1`. -/
private theorem inv_mul_add_mul_basisChange (hlen : ∀ h, 0 < C.horizLength h)
    (hpair : Function.Bijective
      (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired)) :
    (↑C.basisChange⁻¹ : Matrix G G R) * (relMat R (C.rel₂ (n + 1)))ᵀ *
        (relMat R (C.rel₂ (n + 1)) * (C.basisChange : Matrix G G R)) +
      (↑C.basisChange⁻¹ : Matrix G G R) * (relMat R (C.rel₃ n))ᵀ *
        (relMat R (C.rel₃ n) * (C.basisChange : Matrix G G R)) = 1 := by
  simp only [← Matrix.mul_assoc, ← Matrix.add_mul]
  rw [Matrix.mul_assoc _ _ (relMat R (C.rel₂ (n + 1))), Matrix.mul_assoc _ _ (relMat R (C.rel₃ n)),
    ← Matrix.mul_add, rel₂_transpose_mul_add C n hlen hpair, Matrix.mul_one, Units.inv_mul]

variable (R) in
/-- The morphism `P` from the twisted structure of framing `n` to the structure of framing `n + 1`:
`p ⊗ ξ b ↦ ξ b`, `q ⊗ x ↦` the generator related to `x` by `relShift`, `r ⊗ η t ↦` the last
generator of the chain ending at `η t`, and `q ⊗ x ↦ ρ₂ ⊗ η s` for the generator `x` of a chain
which receives `ρ₃` from `η s`. -/
private def framingProj (C : SimplifiedKnotComplex R G V H) (n : ℤ) :
    Matrix (G ⊕ G ⊕ C.ChainGen n) (C.Gen (n + 1)) (matchedSummand R genusOne.pair 1) :=
  torG ((↑C.basisChange⁻¹ : Matrix G G R) * (relMat R (C.rel₂ (n + 1)))ᵀ) (relMat R (C.relShift n))
    (relMat R (C.rel₃ n) * (C.basisChange : Matrix G G R))

variable (R) in
/-- The morphism `F` from the structure of framing `n + 1` to the twisted structure of framing `n`:
`ξ b ↦ p ⊗ ξ b`, a generator `y` of a chain goes to `q ⊗ x` for the generator `x` related to `y` by
`relShift`, and the last generator of a chain ending at `η t` to `r ⊗ η t`. When `n + 1 = 2τ`, the
image of `ξ₀` also has the term `ρ₁ ⊗ (r ⊗ η₀)`. -/
private def framingIncl (C : SimplifiedKnotComplex R G V H) (n : ℤ) :
    Matrix (C.Gen (n + 1)) (G ⊕ G ⊕ C.ChainGen n) (matchedSummand R genusOne.pair 1) :=
  torF (relMat R (C.rel₁₂ (n + 1)) * (C.basisChange : Matrix G G R))
    (relMat R (C.rel₂ (n + 1)) * (C.basisChange : Matrix G G R)) (relMat R (C.relShift n))ᵀ

/-- Decidable equality of the generators of the box tensor product, assembled from that of the two
factors: the instance found by unfolding `MeridianTwistBoxGen` exceeds the size bound of typeclass
synthesis. -/
instance instDecidableEqMeridianTwistBoxGenTypeD [DecidableEq V] [DecidableEq H] :
    DecidableEq (MeridianTwistBoxGen (C.typeD n)) :=
  @Subtype.instDecidableEq _ _ (@instDecidableEqProd _ _ inferInstance inferInstance)

variable [CharP R 2] [DecidableEq V] [DecidableEq H] (hlen : ∀ h, 0 < C.horizLength h)
  (hpair : Function.Bijective
    (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired))

include hlen hpair in
/-- `P` is a cycle. -/
private theorem morphismDifferential_framingProj :
    (twisted (C.typeD_idem_inl n) (C.typeD_idem_inr n)).morphismDifferential (C.typeD (n + 1))
      (framingProj R C n) = 0 := by
  rw [TypeDStructure.morphismDifferential_apply,
    Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
    twisted_coeff _ _ (typeD_coeff_eq C n), typeD_coeff_eq, framingProj]
  apply torG_cycle
  · rw [← Matrix.mul_assoc, rel₁_mul_rel₃]
  · exact rel₁_mul_relShift C n
  · rw [mul_basisChange_mul_inv_mul]
    exact (add_comm _ _).trans (rel₁₂₃_mul_relShift_add C n)
  · rw [← Matrix.mul_assoc _ _ (C.basisChange : Matrix G G R), mul_basisChange_mul_inv_mul,
      ← rel₃_transpose_mul_add C n hlen hpair]
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    exact add_comm _ _
  · exact C.inv_mul_add_mul_basisChange n hlen hpair
  · rw [Matrix.mul_assoc, rel₃_transpose_mul_relShift, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, rel₂_transpose_mul_rel₂₃, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, relShift_mul_rel₂, Matrix.zero_mul]
  · rw [mul_basisChange_mul_inv_mul, mul_basisChange_mul_inv_mul,
      relShift_mul_rel₂₃_add C n (horizSource_injective hpair)]
    exact (rel₂₃_mul_relShift_add C n (horizTarget_injective hpair)).symm.trans (add_comm _ _)

omit [CharP R 2] in
include hpair in
/-- `F P` is the identity. -/
private theorem framingIncl_mul_framingProj :
    framingIncl R C n * framingProj R C n = (C.typeD (n + 1)).idMorphism := by
  rw [framingIncl, framingProj,
    idMorphism_eq_torOne (C.typeD_idem_inl (n + 1)) (C.typeD_idem_inr (n + 1))]
  apply torF_mul_torG
  · rw [mul_basisChange_mul_inv_mul, rel₁₂_mul_rel₂_transpose]
  · rw [mul_basisChange_mul_inv_mul,
      relShift_transpose_mul_add C n (horizTarget_injective hpair)]
  · rw [← Matrix.mul_assoc, ← Matrix.transpose_transpose (relMat R (C.rel₃ n)),
      ← Matrix.transpose_mul, rel₃_transpose_mul_relShift, Matrix.transpose_zero, Matrix.zero_mul]

include hlen hpair in
/-- `∂H = P F + 1` for the homotopy `H` with coefficient `ι₁` from `q ⊗ x` to `r ⊗ η s`, for the
generator `x` of a chain which receives `ρ₃` from `η s`. -/
private theorem morphismDifferential_torH :
    (twisted (C.typeD_idem_inl n) (C.typeD_idem_inr n)).morphismDifferential
        (twisted (C.typeD_idem_inl n) (C.typeD_idem_inr n))
        (torH (relMat R (C.rel₃ n) * (C.basisChange : Matrix G G R))) =
      framingProj R C n * framingIncl R C n + torOne G (G ⊕ C.ChainGen n) := by
  rw [TypeDStructure.morphismDifferential_apply,
    Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
    twisted_coeff _ _ (typeD_coeff_eq C n), framingProj, framingIncl]
  apply torH_boundary
  · rw [← Matrix.mul_assoc, rel₁_mul_rel₃]
  · rw [← Matrix.mul_assoc, rel₁₂₃_mul_rel₃, Matrix.zero_mul]
  · rw [← Matrix.mul_assoc, rel₂₃_mul_rel₃, Matrix.zero_mul]
  · exact C.inv_mul_add_mul_basisChange n hlen hpair
  · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, relShift_mul_rel₂, Matrix.transpose_zero,
      Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, relShift_mul_rel₂, Matrix.zero_mul]
  · rw [mul_basisChange_mul_inv_mul,
      relShift_mul_transpose_add C n (horizSource_injective hpair)]

include hlen hpair in
/-- **The Dehn twist along the meridian raises the framing of a knot complement by one.** Suppose
that the horizontal arrows have positive lengths and pair off every element of the basis `η` other
than `η₀`, as for the horizontally simplified basis of a knot Floer complex. Then, in every framing
`n` and over a ring of characteristic two, the type `D` structure with framing `n + 1` is homotopy
equivalent to the box tensor product of the type `DA` bimodule of the Dehn twist along the meridian
with the type `D` structure with framing `n`, by morphisms `F` and `P` with `F P = 1` and a
homotopy `K` with `∂K = P F + 1`. -/
theorem exists_homotopyEquiv_typeD_add_one_torusMeridianTwistBoxTypeD :
    ∃ F ∈ (C.typeD (n + 1)).morphisms (torusMeridianTwistBoxTypeD (C.typeD n)),
      ∃ P ∈ (torusMeridianTwistBoxTypeD (C.typeD n)).morphisms (C.typeD (n + 1)),
        (C.typeD (n + 1)).morphismDifferential (torusMeridianTwistBoxTypeD (C.typeD n)) F = 0 ∧
        (torusMeridianTwistBoxTypeD (C.typeD n)).morphismDifferential (C.typeD (n + 1)) P = 0 ∧
        F * P = (C.typeD (n + 1)).idMorphism ∧
        ∃ K ∈ (torusMeridianTwistBoxTypeD (C.typeD n)).morphisms
            (torusMeridianTwistBoxTypeD (C.typeD n)),
          (torusMeridianTwistBoxTypeD (C.typeD n)).morphismDifferential
              (torusMeridianTwistBoxTypeD (C.typeD n)) K =
            P * F + (torusMeridianTwistBoxTypeD (C.typeD n)).idMorphism :=
  exists_homotopyEquiv_of_twisted (C.typeD_idem_inl n) (C.typeD_idem_inr n)
    (torF_mem_morphisms _ _ (C.typeD_idem_inl _) (C.typeD_idem_inr _) _ _ _)
    (torG_mem_morphisms _ _ (C.typeD_idem_inl _) (C.typeD_idem_inr _) _ _ _)
    (torH_mem_morphisms _ _ _) (C.morphismDifferential_framingProj n hlen hpair)
    (C.framingIncl_mul_framingProj n hpair) (C.morphismDifferential_torH n hlen hpair)

end Framing

section Unknot

variable (R : Type*) [CommRing R] [CharP R 2]

/-- **The Dehn twist on framed solid tori.** The Dehn twist along the meridian takes the type `D`
structure of the complement of the unknot with framing `n`, a solid torus, to the one with framing
`n + 1`, up to homotopy equivalence. The unknot has no arrows, so nothing is assumed. -/
theorem exists_homotopyEquiv_typeD_unknot_torusMeridianTwistBoxTypeD (n : ℤ) :
    ∃ F ∈ ((unknot R).typeD (n + 1)).morphisms (torusMeridianTwistBoxTypeD ((unknot R).typeD n)),
      ∃ P ∈ (torusMeridianTwistBoxTypeD ((unknot R).typeD n)).morphisms ((unknot R).typeD (n + 1)),
        ((unknot R).typeD (n + 1)).morphismDifferential
          (torusMeridianTwistBoxTypeD ((unknot R).typeD n)) F = 0 ∧
        (torusMeridianTwistBoxTypeD ((unknot R).typeD n)).morphismDifferential
          ((unknot R).typeD (n + 1)) P = 0 ∧
        F * P = ((unknot R).typeD (n + 1)).idMorphism ∧
        ∃ K ∈ (torusMeridianTwistBoxTypeD ((unknot R).typeD n)).morphisms
            (torusMeridianTwistBoxTypeD ((unknot R).typeD n)),
          (torusMeridianTwistBoxTypeD ((unknot R).typeD n)).morphismDifferential
              (torusMeridianTwistBoxTypeD ((unknot R).typeD n)) K =
            P * F + (torusMeridianTwistBoxTypeD ((unknot R).typeD n)).idMorphism :=
  (unknot R).exists_homotopyEquiv_typeD_add_one_torusMeridianTwistBoxTypeD n (fun h ↦ h.elim)
    ⟨fun x y _ ↦ Subsingleton.elim x y,
      fun _ ↦ ⟨.inr (), rfl⟩⟩

end Unknot

end SimplifiedKnotComplex

end TauCeti
