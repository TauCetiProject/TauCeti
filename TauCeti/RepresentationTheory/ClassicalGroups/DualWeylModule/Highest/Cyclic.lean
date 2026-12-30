/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Coefficient
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary.Irreducible
import TauCeti.Algebra.Star.Pi
import TauCeti.Order.Preorder.StrictRank
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Dual

/-!
# The highest vector of a multi-place dual Weyl module is cyclic

For `l : Fin n → α` with values in a linear order, the *highest array* of `l` is the `n × n`
matrix with entry `1` in row `i` and column `#{j | l i < l j}` (the position of `l i` in the
decreasing order of `l`), and `0` elsewhere. For a finite family of places `Φ`, Young diagrams
`μ τ` with `(μ τ).colLen 0 ≤ N τ` and `l τ : Fin (N τ) → α`, the *highest vector* `v⁺_l` is the
product evaluation vector of the highest arrays of the `l τ`.

When every `l τ` has distinct entries, the highest array of `l τ` is the permutation matrix of the
permutation `i ↦ #{j | l τ i < l τ j}`, so `v⁺_l` has Hermitian Gram norm `1`; hence it is
nonzero, and so is the linear form `⟨v⁺_l, ·⟩ = Matrix.toLinearMap₂' ℂ G (star v⁺_l)` of the
multi-place Gram matrix `G`. By irreducibility of the conjugated action
`ρ(z) = ρ_{μ, e}(conj z)` of `∏_τ U(N_τ)`, the translates `ρ(z)v⁺_l` span the module and the
linear forms `⟨v⁺_l, ρ(z)·⟩` span its dual: `v⁺_l` is cyclic.

## Main definitions

* `TauCeti.DualWeylModule.highestArray`: the array with entry `1` at `(i, #{j | l i < l j})`.
* `TauCeti.DualWeylModule.highestPerm`: for `l` with distinct entries, the permutation
  `i ↦ #{j | l i < l j}`.
* `TauCeti.DualWeylModule.highestVector`: the product evaluation vector of the highest arrays.

## Main results

* `TauCeti.DualWeylModule.highestArray_eq_permMatrix`: for `l` with distinct entries, the highest
  array is the permutation matrix of `highestPerm l`.
* `TauCeti.DualWeylModule.highestArray_of_strictAnti`: for strictly decreasing `l`, the highest
  array is the identity matrix.
* `TauCeti.DualWeylModule.star_highestVector_dotProduct_prodGramMatrix_mulVec_self`:
  `⟨v⁺_l, v⁺_l⟩ = 1`.
* `TauCeti.DualWeylModule.span_range_kroneckerPiConjSchurRep_highestVector_eq_top`: the
  translates `ρ(z)v⁺_l`, `z ∈ ∏_τ U(N_τ)`, span the module.
* `TauCeti.DualWeylModule.span_range_toLinearMap₂'_prodGramMatrix_star_highestVector_comp_eq_top`:
  the linear forms `⟨v⁺_l, ρ(z)·⟩` span the dual.

## Provenance

Adapted from grh-lean `New.highestVector_cyclic`
(`src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic PBC), with
the dual statement derived here from the general
`Representation.IsIrreducible.span_range_comp_eq_top`.
-/

public section

open Matrix Representation Finset

namespace TauCeti.DualWeylModule

section HighestArray

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The *highest array* of `l`: the matrix with entry `1` in row `i` and column `#{j | l i < l j}`
(the position of `l i` in the decreasing order of `l`), and `0` elsewhere. -/
def highestArray (R : Type*) [Zero R] [One R] (l : Fin n → α) : Matrix (Fin n) (Fin n) R :=
  of fun i c ↦ if (c : ℕ) = #{j | l i < l j} then 1 else 0

/-- Entry formula for `highestArray`. -/
@[simp]
theorem highestArray_apply (R : Type*) [Zero R] [One R] (l : Fin n → α) (i c : Fin n) :
    highestArray R l i c = if (c : ℕ) = #{j | l i < l j} then 1 else 0 :=
  (rfl)

/-- The highest array does not depend on the ring. -/
@[simp]
theorem highestArray_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (φ : R →+* S)
    (l : Fin n → α) : (highestArray R l).map φ = highestArray S l := by
  ext i c
  simp [apply_ite φ]

/-- For `l` with distinct entries, the permutation sending `i` to the position
`#{j | l i < l j}` of `l i` in the decreasing order of `l`. -/
noncomputable def highestPerm (l : Fin n → α) (hl : Function.Injective l) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ ⟨strictRank (OrderDual.toDual ∘ l) i,
    (strictRank_lt_card _ i).trans_eq (Fintype.card_fin n)⟩) <|
    Finite.injective_iff_bijective.mp fun _ _ h ↦
      hl ((strictRank_eq_strictRank_iff (x := OrderDual.toDual ∘ l)).mp (congrArg Fin.val h))

/-- `highestPerm l hl` sends `i` to `#{j | l i < l j}`. -/
@[simp]
theorem coe_highestPerm_apply (l : Fin n → α) (hl : Function.Injective l) (i : Fin n) :
    (highestPerm l hl i : ℕ) = #{j | l i < l j} :=
  strictRank_def _ i

/-- For `l` with distinct entries, the highest array of `l` is the permutation matrix of
`highestPerm l`. -/
theorem highestArray_eq_permMatrix (R : Type*) [Zero R] [One R] {l : Fin n → α}
    (hl : Function.Injective l) : highestArray R l = (highestPerm l hl).permMatrix R := by
  ext i c
  simp [Fin.ext_iff, eq_comm]

/-- For strictly decreasing `l : Fin n → α`, the highest array of `l` is the identity matrix. -/
theorem highestArray_of_strictAnti (R : Type*) [Zero R] [One R] {l : Fin n → α}
    (hl : StrictAnti l) : highestArray R l = 1 := by
  ext i c
  have hcard : #{j : Fin n | l i < l j} = (i : ℕ) := by
    have hfilt : (univ.filter fun j : Fin n ↦ l i < l j) = Finset.Iio i := by
      ext j; simp [hl.lt_iff_gt]
    rw [hfilt, Fin.card_Iio]
  simp [highestArray_apply, Matrix.one_apply, hcard, Fin.ext_iff, eq_comm]

end HighestArray

variable {α : Type*} [LinearOrder α] {Φ : Type*} [Fintype Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- The *highest vector* `v⁺_l`: the product evaluation vector of the highest arrays of the
`l τ`. -/
noncomputable def highestVector (R : Type*) [CommRing R] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (l : ∀ τ, Fin (N τ) → α) : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R :=
  prodEvalVector μ hμ fun τ ↦ highestArray R (l τ)

/-- Defining formula for `highestVector`. -/
theorem highestVector_def (R : Type*) [CommRing R] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (l : ∀ τ, Fin (N τ) → α) :
    highestVector R hμ l = prodEvalVector μ hμ fun τ ↦ highestArray R (l τ) :=
  (rfl)

/-- **Base change of the highest vector**: it does not depend on the ring. -/
@[simp]
theorem highestVector_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (l : ∀ τ, Fin (N τ) → α) :
    φ ∘ highestVector R hμ l = highestVector S hμ l := by
  simp only [highestVector_def, ← prodEvalVector_map, highestArray_map]

/-- The highest vector is real. -/
@[simp]
theorem star_highestVector {R : Type*} [CommRing R] [StarRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (l : ∀ τ, Fin (N τ) → α) :
    star (highestVector R hμ l) = highestVector R hμ l := by
  rw [← starRingEnd_comp_eq_star, highestVector_map]

/-- For `l τ` with distinct entries, `v⁺_l` is the pure tensor of the evaluation vectors of the
permutation matrices of `highestPerm (l τ)`. -/
theorem highestVector_eq_prodEvalVector_permMatrix (R : Type*) [CommRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) :
    highestVector R hμ l = prodEvalVector μ hμ fun τ ↦ (highestPerm (l τ) (hl τ)).permMatrix R := by
  simp only [highestVector_def, highestArray_eq_permMatrix R (hl _)]

variable [DecidableEq Φ]

/-- For `l τ` with distinct entries, the highest vector has Hermitian Gram norm `1`:
`⟨v⁺_l, v⁺_l⟩ = 1`. -/
theorem star_highestVector_dotProduct_prodGramMatrix_mulVec_self (R : Type*) [CommRing R]
    [StarRing R] (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) :
    star (highestVector R hμ l) ⬝ᵥ (prodGramMatrix R N μ *ᵥ highestVector R hμ l) = 1 := by
  rw [highestVector_eq_prodEvalVector_permMatrix R hμ hl, prodGramMatrix_def,
    prodEvalVector_def]
  exact star_prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_self (R := R) hμ _

omit [DecidableEq Φ] in
/-- Over a nontrivial commutative ring, the highest vector `v⁺_l` of `l τ` with distinct entries
is nonzero. -/
theorem highestVector_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) : highestVector R hμ l ≠ 0 := by
  classical
  -- the trivial star structure on `R` makes the Gram norm identity available
  let : StarRing R := starRingOfComm
  intro h
  simpa [h] using star_highestVector_dotProduct_prodGramMatrix_mulVec_self R hμ hl

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- **The highest vector is cyclic:** if every `l τ` has distinct entries, the translates
`ρ(z)v⁺_l` under `∏_τ U(N_τ)`, acting by `ρ(z) = ρ_{μ, e}(conj z)`, span the module. -/
theorem span_range_kroneckerPiConjSchurRep_highestVector_eq_top
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun z : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPiConjSchurRep N μ e z (highestVector ℂ hμ l)) = ⊤ := by
  have := isIrreducible_kroneckerPiConjSchurRep hμ e
  exact IsIrreducible.span_range_apply_eq_top (highestVector_ne_zero ℂ hμ hl)

/-- **The dual of the highest vector is cyclic:** if every `l τ` has distinct entries, the linear
forms `⟨v⁺_l, ρ(z)·⟩`, `z ∈ ∏_τ U(N_τ)`, with `ρ(z) = ρ_{μ, e}(conj z)`, span the dual of the
module. -/
theorem span_range_toLinearMap₂'_prodGramMatrix_star_highestVector_comp_eq_top
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun z : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      toLinearMap₂' ℂ (prodGramMatrix ℂ N μ) (star (highestVector ℂ hμ l)) ∘ₗ
        kroneckerPiConjSchurRep N μ e z) = ⊤ := by
  refine (isIrreducible_kroneckerPiConjSchurRep hμ e).span_range_comp_eq_top fun h ↦ ?_
  have := LinearMap.congr_fun h (highestVector ℂ hμ l)
  rw [toLinearMap₂'_apply',
    star_highestVector_dotProduct_prodGramMatrix_mulVec_self ℂ hμ hl] at this
  exact one_ne_zero this

end TauCeti.DualWeylModule
