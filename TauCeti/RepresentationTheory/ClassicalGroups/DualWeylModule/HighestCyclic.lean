/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.HighestCoefficient
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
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
nonzero, and so is the linear form `⟨v⁺_l, ·⟩` of the multi-place Gram matrix. By irreducibility
of the conjugated action `ρ(z) = ρ_{μ, e}(conj z)` of `∏_τ U(N_τ)`, the translates `ρ(z)v⁺_l`
span the module and the linear forms `⟨v⁺_l, ρ(z)·⟩` span its dual: `v⁺_l` is cyclic.

## Main definitions

* `TauCeti.DualWeylModule.highestArray`: the array with entry `1` at `(i, #{j | l i < l j})`.
* `TauCeti.DualWeylModule.highestPerm`: for `l` with distinct entries, the permutation
  `i ↦ #{j | l i < l j}`.
* `TauCeti.DualWeylModule.highestVector`: the product evaluation vector of the highest arrays.
* `TauCeti.DualWeylModule.gramForm`: the linear form `⟨w, ·⟩` of the multi-place Gram matrix.

## Main results

* `TauCeti.DualWeylModule.highestArray_eq_permMatrix`: for `l` with distinct entries, the highest
  array is the permutation matrix of `highestPerm l`.
* `TauCeti.DualWeylModule.gramForm_highestVector_self`: `⟨v⁺_l, v⁺_l⟩ = 1`.
* `TauCeti.DualWeylModule.span_range_kroneckerPiConjSchurRep_highestVector_eq_top`: the
  translates `ρ(z)v⁺_l`, `z ∈ ∏_τ U(N_τ)`, span the module.
* `TauCeti.DualWeylModule.span_range_gramForm_highestVector_comp_eq_top`: the linear forms
  `⟨v⁺_l, ρ(z)·⟩` span the dual.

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
theorem highestArray_apply (R : Type*) [Zero R] [One R] (l : Fin n → α) (i c : Fin n) :
    highestArray R l i c = if (c : ℕ) = #{j | l i < l j} then 1 else 0 :=
  (rfl)

/-- Fewer than `n` entries of `l : Fin n → α` exceed `l i`. -/
theorem card_filter_lt_lt (l : Fin n → α) (i : Fin n) : #{j | l i < l j} < n := by
  simpa using card_lt_univ_of_notMem (s := {j | l i < l j}) (x := i) (by simp)

/-- The number of entries of `l` exceeding `l i` is strictly antitone in `l i`. -/
theorem card_filter_lt_lt_card_filter_lt {l : Fin n → α} {i i' : Fin n} (h : l i < l i') :
    #{j | l i' < l j} < #{j | l i < l j} := by
  refine card_lt_card ((ssubset_iff_of_subset fun j hj ↦ ?_).mpr ⟨i', by simpa using h, by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact h.trans hj

/-- For `l` with distinct entries, the permutation sending `i` to the position
`#{j | l i < l j}` of `l i` in the decreasing order of `l`. -/
noncomputable def highestPerm (l : Fin n → α) (hl : Function.Injective l) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ ⟨#{j | l i < l j}, card_filter_lt_lt l i⟩) <|
    Finite.injective_iff_bijective.mp fun i i' h ↦ by
      by_contra hne
      have h' := congrArg Fin.val h
      dsimp only at h'
      rcases (hl.ne hne).lt_or_gt with hii' | hii'
      · exact (card_filter_lt_lt_card_filter_lt hii').ne' h'
      · exact (card_filter_lt_lt_card_filter_lt hii').ne h'

/-- `highestPerm l hl` sends `i` to `#{j | l i < l j}`. -/
theorem coe_highestPerm_apply (l : Fin n → α) (hl : Function.Injective l) (i : Fin n) :
    (highestPerm l hl i : ℕ) = #{j | l i < l j} :=
  (rfl)

/-- For `l` with distinct entries, the highest array of `l` is the permutation matrix of
`highestPerm l`. -/
theorem highestArray_eq_permMatrix (R : Type*) [Zero R] [One R] {l : Fin n → α}
    (hl : Function.Injective l) : highestArray R l = (highestPerm l hl).permMatrix R := by
  ext i c
  simp [highestArray_apply, Fin.ext_iff, coe_highestPerm_apply, eq_comm]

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

/-- For `l τ` with distinct entries, `v⁺_l` is the pure tensor of the evaluation vectors of the
permutation matrices of `highestPerm (l τ)`. -/
theorem highestVector_eq_prodEvalVector_permMatrix (R : Type*) [CommRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) :
    highestVector R hμ l = prodEvalVector μ hμ fun τ ↦ (highestPerm (l τ) (hl τ)).permMatrix R := by
  simp only [highestVector_def, highestArray_eq_permMatrix R (hl _)]

variable [DecidableEq Φ] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- The linear form `⟨w, ·⟩ = star w ⬝ᵥ (G *ᵥ ·)` of the multi-place Gram matrix
`G = prodGramMatrix R N μ`. -/
noncomputable def gramForm (R : Type*) [CommRing R] [StarRing R]
    (w : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    Module.Dual R ((∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :=
  dotProductEquiv R _ (star w ᵥ* prodGramMatrix R N μ)

/-- `gramForm R w u = star w ⬝ᵥ (G *ᵥ u)` for the multi-place Gram matrix `G`. -/
theorem gramForm_apply (R : Type*) [CommRing R] [StarRing R]
    (w u : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R) :
    gramForm R w u = star w ⬝ᵥ (prodGramMatrix R N μ *ᵥ u) := by
  simp [gramForm, dotProduct_mulVec]

/-- For `l τ` with distinct entries, the highest vector has Hermitian Gram norm `1`:
`⟨v⁺_l, v⁺_l⟩ = 1`. -/
theorem gramForm_highestVector_self (R : Type*) [CommRing R] [StarRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) :
    gramForm R (highestVector R hμ l) (highestVector R hμ l) = 1 := by
  rw [gramForm_apply, highestVector_eq_prodEvalVector_permMatrix R hμ hl, prodGramMatrix_def,
    prodEvalVector_def]
  exact star_prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_self (R := R) hμ _

omit [DecidableEq Φ] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] in
/-- Over a nontrivial commutative ring, the highest vector `v⁺_l` of `l τ` with distinct entries
is nonzero. -/
theorem highestVector_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) : highestVector R hμ l ≠ 0 := by
  classical
  -- the trivial star structure on `R` makes the Gram norm identity available
  let : StarRing R := starRingOfComm
  intro h
  simpa [h] using gramForm_highestVector_self R hμ hl

/-- Over a nontrivial commutative star ring, the linear form `⟨v⁺_l, ·⟩` of the highest vector of
`l τ` with distinct entries is nonzero. -/
theorem gramForm_highestVector_ne_zero (R : Type*) [CommRing R] [StarRing R] [Nontrivial R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) : gramForm R (highestVector R hμ l) ≠ 0 := by
  intro h
  simpa [h] using gramForm_highestVector_self R hμ hl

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
theorem span_range_gramForm_highestVector_comp_eq_top
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) {l : ∀ τ, Fin (N τ) → α}
    (hl : ∀ τ, Function.Injective (l τ)) (e : Φ → ℤ) :
    Submodule.span ℂ (Set.range fun z : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      gramForm ℂ (highestVector ℂ hμ l) ∘ₗ kroneckerPiConjSchurRep N μ e z) = ⊤ :=
  (isIrreducible_kroneckerPiConjSchurRep hμ e).span_range_comp_eq_top
    (gramForm_highestVector_ne_zero ℂ hμ hl)

end TauCeti.DualWeylModule
