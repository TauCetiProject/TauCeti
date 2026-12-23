/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.MixedCartan
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Poly

/-!
# The Fock polynomial of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with a hermitian space `W` on the
basis `r`, signs `ε`, a numbering of the basis of `W`, `V = I_n`, and column counts `k⁺`, `k⁻`.
The forms on `V` have the weight with column counts `c_O(τ, i) = k⁺(τ, i) + k⁻(τ, n - i)`. At
each infinite place `τ` this file attaches Young diagrams (`YoungDiagram.ofColCounts`) to `k⁺`,
`k⁻` and `c_O`. The diagram of `c_O` is the row-wise sum of that of `k⁺` and of the complement of
that of `k⁻`, so the mixed Cartan matrix `TauCeti.DualWeylModule.mixedCartanMatrix` embeds the
Weyl module of `c_O` integrally into the tensor product of those of `k⁺` and `k⁻`.

The *Fock polynomial* `P_ξ` of a vector `ξ` of the Weyl module of `c_O` is a polynomial in the
Fock variables `x_{τ,i,a}` (`i` in the basis of `V`, `a` in that of `W`). The vector `ξ` is
carried into the tensor product by the Kronecker product over the places of the mixed Cartan
matrices. A pure tensor `α ⊗ β` goes to the product of two polynomials: the polynomial of `α`
(`TauCeti.DualWeylModule.prodGramPoly`), with each variable `y_{τ,i,h}` replaced by the sum of
the `x_{τ,i,a}` over the basis vectors `a` of `W` of sign `1` and number `h`; and the polynomial
of `β`, with the same substitution over the basis vectors of sign `-1`.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.plusShape`, `minusShape`, `weightShape`, `complementShape`:
  the diagrams of `k⁺`, `k⁻`, `c_O` and of the complement of `k⁻`.
* `TauCeti.ThetaLift.DescentPair.fockMatrix`: the integer matrix embedding the Weyl module of
  `c_O` into the tensor product of those of `k⁺` and `k⁻`.
* `TauCeti.ThetaLift.DescentPair.fockLetters`: the substitution `y_{τ,i,h} ↦ Σ x_{τ,i,a}` over the
  basis vectors `a` of a given sign and number `h`.
* `TauCeti.ThetaLift.DescentPair.tensorPoly` and `TauCeti.ThetaLift.DescentPair.fockPoly`: the
  polynomial of a tensor and the Fock polynomial `ξ ↦ P_ξ`.

## Main results

* `TauCeti.ThetaLift.DescentPair.rowLen_weightShape`: the diagram of `c_O` is the row-wise sum of
  those of `k⁺` and of the complement of `k⁻`.
* `TauCeti.ThetaLift.DescentPair.complementShape_eq`: the complement of `k⁻` has the reflected
  column counts `h ↦ k⁻(τ, n - h)`.
* `TauCeti.ThetaLift.DescentPair.tensorPoly_apply`: the expansion of `tensorPoly v` as a sum over
  the pairs of families of tableaux, for any vector `v`.
* `TauCeti.ThetaLift.DescentPair.tensorPoly_apply_mul`: on a pure tensor `α ⊗ β`, `tensorPoly` is
  the product of the substituted polynomials of `α` and `β`.
* `TauCeti.ThetaLift.DescentPair.fockPoly_apply`: `P_ξ` is `tensorPoly` of the image of `ξ`.
* `TauCeti.ThetaLift.DescentPair.exists_mul_fockMatrix_eq_one`: `fockMatrix` has a left inverse
  with integer entries, so the embedding is split over `ℤ`.

## Provenance

Follows `New.DescentPair.tensorPoly`, `New.DescentPair.tensorPoly_vecMulVec` and
`New.DescentPair.fockPoly` in `grh/src/New/UpperBound/Objects/AuxiliaryPair.lean`, with
`New.fockLetters` and `New.letterPoly` of `grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`,
of lsernau/grh-lean at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
embedding is a chosen one (`New.mixedCartan`); here it is the explicit mixed Cartan matrix of
`TauCeti.DualWeylModule.mixedCartanMatrix` at each place.
-/

public noncomputable section

open MvPolynomial Matrix Finset NumberField TauCeti.DualWeylModule

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {r : Type*}
  [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-! ### The diagrams of the weights -/

/-- The Young diagram of `k⁺` at `τ`: `k⁺(τ, h)` columns of height `h`. -/
def plusShape (τ : InfinitePlace E) : YoungDiagram :=
  YoungDiagram.ofColCounts n (O.colsPlus τ)

/-- The Young diagram of `k⁻` at `τ`: `k⁻(τ, h)` columns of height `h`. -/
def minusShape (τ : InfinitePlace E) : YoungDiagram :=
  YoungDiagram.ofColCounts n (O.colsMinus τ)

/-- The Young diagram of the weight `c_O` of the forms on `V` at `τ`: `c_O(τ, h)` columns of
height `h`. -/
def weightShape (τ : InfinitePlace E) : YoungDiagram :=
  YoungDiagram.ofColCounts n (O.columnWeight τ)

/-- `plusShape` is the diagram of the column counts of `k⁺`. -/
theorem plusShape_def (τ : InfinitePlace E) :
    O.plusShape τ = YoungDiagram.ofColCounts n (O.colsPlus τ) :=
  (rfl)

/-- `minusShape` is the diagram of the column counts of `k⁻`. -/
theorem minusShape_def (τ : InfinitePlace E) :
    O.minusShape τ = YoungDiagram.ofColCounts n (O.colsMinus τ) :=
  (rfl)

/-- `weightShape` is the diagram of the column counts of `c_O`. -/
theorem weightShape_def (τ : InfinitePlace E) :
    O.weightShape τ = YoungDiagram.ofColCounts n (O.columnWeight τ) :=
  (rfl)

/-- The diagram of `k⁺` fits into the rectangle with `n` rows and as many columns as the
diagram. -/
theorem plusShape_le_rect (τ : InfinitePlace E) :
    O.plusShape τ ≤ YoungDiagram.rect n ((O.plusShape τ).rowLen 0) := by
  rw [plusShape_def]
  exact YoungDiagram.ofColCounts_le_rect n (O.colsPlus τ)

/-- The diagram of `k⁻` fits into the rectangle with `n` rows and as many columns as the
diagram. -/
theorem minusShape_le_rect (τ : InfinitePlace E) :
    O.minusShape τ ≤ YoungDiagram.rect n ((O.minusShape τ).rowLen 0) := by
  rw [minusShape_def]
  exact YoungDiagram.ofColCounts_le_rect n (O.colsMinus τ)

/-- The complement of the diagram of `k⁻` at `τ`, turned by a half-turn, in the rectangle with
`n` rows and as many columns as the diagram of `k⁻`. -/
def complementShape (τ : InfinitePlace E) : YoungDiagram :=
  (YoungDiagram.rectComplement ⟨O.minusShape τ, O.minusShape_le_rect τ⟩).val

/-- `complementShape` is the half-turned complement of `minusShape` in the rectangle with `n` rows
and as many columns as `minusShape`. -/
theorem complementShape_def (τ : InfinitePlace E) :
    O.complementShape τ =
      (YoungDiagram.rectComplement ⟨O.minusShape τ, O.minusShape_le_rect τ⟩).val :=
  (rfl)

/-- The complement of the diagram of `k⁻` has the reflected column counts `h ↦ k⁻(τ, n - h)`. -/
theorem complementShape_eq (τ : InfinitePlace E) :
    O.complementShape τ = YoungDiagram.ofColCounts n fun h ↦ O.colsMinus τ (n - h) := by
  rw [complementShape_def]
  -- The bound of the rectangle also mentions `minusShape`, so it is generalized before rewriting.
  generalize_proofs h
  revert h
  rw [minusShape_def]
  exact fun _ ↦ YoungDiagram.rectComplement_ofColCounts n (O.colsMinus τ)

/-- **The weight `c_O` is the mixed weight of `k⁺` and `k⁻`.** The rows of the diagram of `c_O`
are those of the diagram of `k⁺` and of the complement of that of `k⁻` added up. -/
theorem rowLen_weightShape (τ : InfinitePlace E) (i : ℕ) :
    (O.weightShape τ).rowLen i = (O.plusShape τ).rowLen i + (O.complementShape τ).rowLen i := by
  -- `columnWeight_def` is pointwise; the `show` packages it as an equation of functions so that it
  -- rewrites the column counts inside `ofColCounts`.
  rw [complementShape_eq, plusShape, ← YoungDiagram.rowLen_ofColCounts_add, weightShape,
    show O.columnWeight τ = fun h ↦ O.colsPlus τ h + O.colsMinus τ (n - h) from
      funext (O.columnWeight_def τ)]

/-- The complement of the diagram of `k⁻` has as many columns as that diagram. -/
theorem rowLen_zero_complementShape (τ : InfinitePlace E) :
    (O.complementShape τ).rowLen 0 = (O.minusShape τ).rowLen 0 := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt O.card_lt
  have h0 : (O.minusShape τ).rowLen (n - (0 + 1)) = 0 := by
    rw [minusShape, YoungDiagram.rowLen_ofColCounts]
    exact sum_eq_zero fun h hh ↦ by rw [mem_Ioo] at hh; omega
  have h := YoungDiagram.rowLen_rectComplement
    ⟨O.minusShape τ, O.minusShape_le_rect τ⟩ ⟨0, hn⟩
  simp only [Fin.val_rev] at h
  rw [complementShape_def]
  exact h.trans (by rw [h0, Nat.sub_zero])

/-- The columns of the complement of the diagram of `k⁻`, read in reversed order, complete those
of that diagram to height `n`. -/
theorem colLen_complementShape_add_colLen_minusShape (τ : InfinitePlace E)
    (j : Fin ((O.minusShape τ).rowLen 0)) :
    (O.complementShape τ).colLen (j.rev.cast (O.rowLen_zero_complementShape τ).symm) +
      (O.minusShape τ).colLen j = n := by
  have hle := ((O.minusShape τ).colLen_anti 0 j (Nat.zero_le _)).trans
    (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1
  have hc : (O.complementShape τ).colLen j.rev =
      n - (O.minusShape τ).colLen ((O.minusShape τ).rowLen 0 - 1 - j.rev) := by
    rw [complementShape_def]
    exact YoungDiagram.colLen_rectComplement _ j.rev.isLt
  -- Reversing the columns twice gives back the column `j`.
  have hj : (O.minusShape τ).rowLen 0 - 1 - j.rev = j := by
    have := j.isLt
    rw [Fin.val_rev]
    omega
  rw [Fin.val_cast, hc, hj, Nat.sub_add_cancel hle]

/-! ### The integral embedding of the mixed weight -/

open Classical in
/-- The integer matrix embedding the Weyl module of the weight `c_O` into the tensor product of
the Weyl modules of `k⁺` and `k⁻`: the Kronecker product `Matrix.kroneckerPi` over the infinite
places of the mixed Cartan matrices `TauCeti.DualWeylModule.mixedCartanMatrix`, the multiplication
matrix splitting the diagram of `c_O` into that of `k⁺` and the complement of that of `k⁻`,
followed by the duality between the complement and the diagram of `k⁻`. Its rows are reindexed
from families of pairs of tableaux to pairs of families (`Equiv.arrowProdEquivProdArrow`). -/
def fockMatrix :
    Matrix ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ)))
      (∀ τ, BoundedSSYT n (O.weightShape τ)) ℤ :=
  (kroneckerPi fun τ ↦ mixedCartanMatrix (O.rowLen_zero_complementShape τ)
    (O.colLen_complementShape_add_colLen_minusShape τ) (O.rowLen_weightShape τ)).submatrix
    (Equiv.arrowProdEquivProdArrow _ _ _).symm id

open Classical in
/-- The entry of `fockMatrix` at a pair `p` of families of tableaux and a family `U` is the product
over the infinite places of the entries of the mixed Cartan matrices. -/
@[simp]
theorem fockMatrix_apply
    (p : (∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ)))
    (U : ∀ τ, BoundedSSYT n (O.weightShape τ)) :
    O.fockMatrix p U = ∏ τ, mixedCartanMatrix (O.rowLen_zero_complementShape τ)
      (O.colLen_complementShape_add_colLen_minusShape τ) (O.rowLen_weightShape τ) (p.1 τ, p.2 τ)
      (U τ) := by
  simp only [fockMatrix, submatrix_apply, kroneckerPi_apply, id,
    Equiv.arrowProdEquivProdArrow_symm_apply]

open Classical in
/-- **`fockMatrix` is split over `ℤ`.** It has a left inverse with integer entries. -/
theorem exists_mul_fockMatrix_eq_one :
    ∃ L : Matrix (∀ τ, BoundedSSYT n (O.weightShape τ))
      ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ))) ℤ,
      L * O.fockMatrix = 1 := by
  -- The left inverse is the Kronecker product of left inverses of the mixed Cartan matrices, with
  -- its columns reindexed.
  choose L hL using fun τ ↦ exists_mul_mixedCartanMatrix_eq_one
    (O.rowLen_zero_complementShape τ) (O.colLen_complementShape_add_colLen_minusShape τ)
    (O.rowLen_weightShape τ)
  refine ⟨(kroneckerPi L).submatrix id (Equiv.arrowProdEquivProdArrow _ _ _).symm, ?_⟩
  rw [fockMatrix, submatrix_mul_equiv, ← kroneckerPi_mul]
  simp only [hL, kroneckerPi_one, submatrix_id_id]

/-! ### The Fock polynomial -/

/-- The substitution `y_{τ,i,h} ↦ Σ x_{τ,i,a}`, the sum running over the basis vectors `a` of `W`
of sign `ε` and number `h`: an algebra map from the polynomials in the matrix variables of the
Weyl modules (`n` letters and `n` columns at each infinite place) to those in the Fock variables
`x_{τ,i,a}`. -/
def fockLetters (ε : ℤˣ) :
    MvPolynomial (Σ _ : InfinitePlace E, Fin n × Fin n) ℂ →ₐ[ℂ]
      MvPolynomial (InfinitePlace E × Fin n × r) ℂ :=
  aeval fun y ↦ ∑ a with O.signs a = ε ∧ O.numbering a = y.2.2, X (y.1, y.2.1, a)

/-- `fockLetters ε` sends the variable `y_{τ,i,h}` to the sum of the Fock variables `x_{τ,i,a}`
over the basis vectors `a` of sign `ε` and number `h`. -/
@[simp]
theorem fockLetters_X (ε : ℤˣ) (y : Σ _ : InfinitePlace E, Fin n × Fin n) :
    O.fockLetters ε (X y) = ∑ a with O.signs a = ε ∧ O.numbering a = y.2.2, X (y.1, y.2.1, a) :=
  aeval_X _ _

open Classical in
/-- The polynomial of a tensor of the Weyl modules of `k⁺` and `k⁻`: the linear map sending
`α ⊗ β` to the product of the polynomial of `α` with the variables of sign `1` substituted and
the polynomial of `β` with the variables of sign `-1` substituted (`fockLetters`). -/
def tensorPoly :
    ((∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ)) → ℂ) →ₗ[ℂ]
      MvPolynomial (InfinitePlace E × Fin n × r) ℂ :=
  Fintype.linearCombination ℂ fun p ↦
    O.fockLetters 1 (prodGramPoly ℂ (fun _ ↦ n) O.plusShape
        (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.plusShape_le_rect τ)).1)
        (Pi.single p.1 1)) *
      O.fockLetters (-1) (prodGramPoly ℂ (fun _ ↦ n) O.minusShape
        (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1)
        (Pi.single p.2 1))

open Classical in
/-- Expansion of `tensorPoly` in the coordinates of a vector `v` of the tensor product: the sum over
the pairs `p` of families of tableaux of `v p` times the polynomial of the basis tensor of `p`.
With `fockPoly_apply` this expands the Fock polynomials, whose vectors are rarely pure tensors. -/
theorem tensorPoly_apply
    (v : (∀ τ, BoundedSSYT n (O.plusShape τ)) × (∀ τ, BoundedSSYT n (O.minusShape τ)) → ℂ) :
    O.tensorPoly v = ∑ p, v p •
      (O.fockLetters 1 (prodGramPoly ℂ (fun _ ↦ n) O.plusShape
          (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.plusShape_le_rect τ)).1)
          (Pi.single p.1 1)) *
        O.fockLetters (-1) (prodGramPoly ℂ (fun _ ↦ n) O.minusShape
          (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1)
          (Pi.single p.2 1))) :=
  Fintype.linearCombination_apply ..

open Classical in
/-- **The Fock polynomial** `ξ ↦ P_ξ` of a vector of the Weyl module of the weight `c_O`: the
image of `ξ` under the integral embedding `fockMatrix`, read as a polynomial in the Fock variables
by `tensorPoly`. -/
def fockPoly :
    ((∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) →ₗ[ℂ]
      MvPolynomial (InfinitePlace E × Fin n × r) ℂ :=
  O.tensorPoly ∘ₗ (O.fockMatrix.map (Int.cast : ℤ → ℂ)).mulVecLin

open Classical in
/-- On a pure tensor `α ⊗ β`, `tensorPoly` is the product of the polynomial of `α` in the
variables of sign `1` and that of `β` in the variables of sign `-1`. -/
theorem tensorPoly_apply_mul (α : (∀ τ, BoundedSSYT n (O.plusShape τ)) → ℂ)
    (β : (∀ τ, BoundedSSYT n (O.minusShape τ)) → ℂ) :
    O.tensorPoly (fun p ↦ α p.1 * β p.2) =
      O.fockLetters 1 (prodGramPoly ℂ (fun _ ↦ n) O.plusShape
          (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.plusShape_le_rect τ)).1)
          α) *
        O.fockLetters (-1) (prodGramPoly ℂ (fun _ ↦ n) O.minusShape
          (fun τ ↦ (YoungDiagram.le_rect_iff.mp (O.minusShape_le_rect τ)).1)
          β) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' α, pi_eq_sum_univ' β]
  simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm, tensorPoly_apply,
    Fintype.sum_prod_type]

open Classical in
/-- The Fock polynomial of `ξ` is `tensorPoly` of the image of `ξ` under `fockMatrix`. -/
@[simp]
theorem fockPoly_apply (ξ : (∀ τ, BoundedSSYT n (O.weightShape τ)) → ℂ) :
    O.fockPoly ξ = O.tensorPoly (O.fockMatrix.map (Int.cast : ℤ → ℂ) *ᵥ ξ) :=
  (rfl)

end TauCeti.ThetaLift.DescentPair
