/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Parity
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Examples of Paley graphs

Small Paley graphs, computed from the definition and from the structure theorems of
`TauCeti.Combinatorics.SimpleGraph.Paley.Basic`.

* Over `𝔽₅` the Paley graph is the pentagon, and over `𝔽₁₃` the neighbours of `0` are
  `1, 3, 4, 9, 10, 12`.
* Over `𝔽₉ = 𝔽₃[i]`, with `i² = -1`, the nonzero squares are `±1, ±i`, and the Paley graph is the
  `3 × 3` rook's graph `K₃ □ K₃`: `a + bi ~ a' + b'i` exactly when `a = a'` or `b = b'`, but not
  both. The field `𝔽₉` is `TauCeti.PaleyExample.F9`, Mathlib's quadratic algebra
  `QuadraticAlgebra (ZMod 3) (-1) 0`, in which adjacency can be decided by evaluation.
* The strongly regular parameters `(q, (q - 1)/2, (q - 5)/4, (q - 1)/4)` for
  `q = 5, 9, 13, 17, 25, 29, 49, 81`, and the edge count `q (q - 1)/4`.
* Multiplication by the non-square `2` maps the pentagon onto its complement, and the
  automorphisms of the Paley graph of `𝔽₉` act on its `36` ordered adjacent pairs.
* Over `𝔽₃`, `𝔽₄` and `𝔽₇` the Paley graph is complete. This shows that the hypothesis
  `q ≡ 1 (mod 4)` is needed for the strongly regular parameters above, since over `𝔽₃` the degree is
  `2` and not `(q - 1)/2 = 1`, and for self-complementarity, which fails over `𝔽₇`. Over `𝔽₃`
  the unsymmetrised relation "`x - y` is a square" is not symmetric.
-/

@[expose] public section

open Finset SimpleGraph TauCeti

namespace TauCeti.PaleyExample

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- `-1` is not a square in `𝔽₃`, so adjoining a square root of `-1` gives a field. -/
instance : Fact (¬IsSquare (-1 : ZMod 3)) := ⟨by decide⟩

/-- The field `𝔽₉ = 𝔽₃[i]` with `i² = -1`, as Mathlib's quadratic algebra over `ZMod 3`. Its
elements are pairs `a + b i` of elements of `ZMod 3`, so equalities in it can be decided by
evaluation. -/
abbrev F9 : Type := QuadraticAlgebra (ZMod 3) (-1) 0

/-- `𝔽₉` has `9` elements. -/
theorem card_F9 : Fintype.card F9 = 9 :=
  rfl

/-- `2` is not a square in `𝔽₅`, so adjoining a square root of `2` gives a field. -/
instance : Fact (¬IsSquare (2 : ZMod 5)) := ⟨by decide⟩

/-- The field `𝔽₂₅ = 𝔽₅[√2]`, as Mathlib's quadratic algebra over `ZMod 5`. Its elements are pairs
`a + b √2` of elements of `ZMod 5`, so equalities in it can be decided by evaluation. -/
abbrev F25 : Type := QuadraticAlgebra (ZMod 5) 2 0

/-- `𝔽₂₅` has `25` elements. -/
@[simp]
theorem card_F25 : Fintype.card F25 = 25 :=
  rfl

/-! ### The graph -/

-- Over `𝔽₅` the nonzero squares are `1` and `4`, and the Paley graph is the pentagon.
example : paleyGraph (ZMod 5) = cycleGraph 5 := by
  ext x y
  rw [paleyGraph_adj]
  exact (show ∀ x y : ZMod 5, (x ≠ y ∧ (IsSquare (x - y) ∨ IsSquare (y - x))) ↔
    (x - y = 1 ∨ y - x = 1) by decide) x y |>.trans cycleGraph_adj.symm

-- Over `𝔽₁₃` the neighbours of `0` are `1, 3, 4, 9, 10, 12`.
example (x : ZMod 13) :
    (paleyGraph (ZMod 13)).Adj 0 x ↔ x ∈ ({1, 3, 4, 9, 10, 12} : Finset (ZMod 13)) := by
  rw [paleyGraph_adj]
  revert x
  decide

-- Over `𝔽₉` the nonzero squares are `±1` and `±i`.
example (x : F9) : IsSquare x ∧ x ≠ 0 ↔ x ∈ ({1, -1, .omega, -.omega} : Finset F9) := by
  revert x
  decide

-- Over `𝔽₉` two distinct elements are adjacent exactly when they share a coordinate.
example (x y : F9) : (paleyGraph F9).Adj x y ↔ x ≠ y ∧ (x.re = y.re ∨ x.im = y.im) := by
  rw [paleyGraph_adj]
  revert x y
  decide

/-- The Paley graph of `𝔽₉` is the `3 × 3` rook's graph `K₃ □ K₃`, through the coordinates
`a + b i ↦ (a, b)`. -/
def paleyGraphF9IsoBoxProd :
    paleyGraph F9 ≃g (⊤ : SimpleGraph (ZMod 3)) □ (⊤ : SimpleGraph (ZMod 3)) where
  toEquiv := QuadraticAlgebra.equivProd (-1 : ZMod 3) 0
  map_rel_iff' {x y} := by
    rw [boxProd_adj, paleyGraph_adj]
    revert x y
    decide

-- Over `𝔽₃` the Paley graph is the triangle, since `-1 = 2` is not a square.
example : paleyGraph (ZMod 3) = ⊤ := paleyGraph_eq_top (by decide)

-- The unsymmetrised relation is not symmetric over `𝔽₃`: `1 - 0` is a square and `0 - 1` is not.
example : IsSquare (1 - 0 : ZMod 3) ∧ ¬IsSquare (0 - 1 : ZMod 3) := by decide

-- Over `𝔽₇` the Paley graph is complete, since `-1 = 6` is not a square.
example : paleyGraph (ZMod 7) = ⊤ := paleyGraph_eq_top (by decide)

/-- Over `𝔽₄` every element is a square, so the Paley graph is complete although `-1 = 1` is a
square: `TauCeti.paleyGraph_ne_top` needs odd characteristic. -/
theorem paleyGraph_galoisField_two_two_eq_top : paleyGraph (GaloisField 2 2) = ⊤ := by
  ext x y
  simpa using fun _ ↦ .inl (isSquare_of_charTwo' (x - y))

/-! ### Strong regularity -/

/-- `TauCeti.paleyGraph_isSRGWith` for a field with `q ≡ 1 (mod 4)` elements, with the parameters
given as numerals and any `Fintype` and `DecidableEq` instances on the field. -/
private theorem paleyGraph_isSRGWith_of_natCard_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q k ℓ μ : ℕ} (hq : Nat.card F = q) (h4 : q % 4 = 1) (hk : (q - 1) / 2 = k)
    (hℓ : (q - 5) / 4 = ℓ) (hμ : (q - 1) / 4 = μ) : (paleyGraph F).IsSRGWith q k ℓ μ := by
  subst hq hk hℓ hμ
  convert paleyGraph_isSRGWith h4

/-- The pentagon, the Paley graph of `𝔽₅`, is strongly regular with parameters `(5, 2, 0, 1)`. -/
theorem paleyGraph_zmod_five_isSRGWith : (paleyGraph (ZMod 5)).IsSRGWith 5 2 0 1 :=
  paleyGraph_isSRGWith_of_natCard_eq (Nat.card_zmod 5) rfl rfl rfl rfl

/-- The Paley graph of `𝔽₉` is strongly regular with parameters `(9, 4, 1, 2)`. -/
theorem paleyGraph_F9_isSRGWith : (paleyGraph F9).IsSRGWith 9 4 1 2 :=
  paleyGraph_isSRGWith_of_natCard_eq (Nat.card_eq_fintype_card.trans card_F9) rfl rfl rfl rfl

example : (paleyGraph (ZMod 13)).IsSRGWith 13 6 2 3 :=
  paleyGraph_isSRGWith_of_natCard_eq (Nat.card_zmod 13) rfl rfl rfl rfl

example : (paleyGraph (ZMod 17)).IsSRGWith 17 8 3 4 :=
  paleyGraph_isSRGWith_of_natCard_eq (Nat.card_zmod 17) rfl rfl rfl rfl

example : (paleyGraph (ZMod 29)).IsSRGWith 29 14 6 7 :=
  paleyGraph_isSRGWith_of_natCard_eq (Nat.card_zmod 29) rfl rfl rfl rfl

-- Over `𝔽₂₅`, `𝔽₄₉` and `𝔽₈₁`, the Galois fields with `5²`, `7²` and `3⁴` elements.
example [Fintype (GaloisField 5 2)] [DecidableEq (GaloisField 5 2)] :
    (paleyGraph (GaloisField 5 2)).IsSRGWith 25 12 5 6 :=
  paleyGraph_isSRGWith_of_natCard_eq (GaloisField.card 5 2 two_ne_zero) rfl rfl rfl rfl

example [Fintype (GaloisField 7 2)] [DecidableEq (GaloisField 7 2)] :
    (paleyGraph (GaloisField 7 2)).IsSRGWith 49 24 11 12 :=
  paleyGraph_isSRGWith_of_natCard_eq (GaloisField.card 7 2 two_ne_zero) rfl rfl rfl rfl

example [Fintype (GaloisField 3 4)] [DecidableEq (GaloisField 3 4)] :
    (paleyGraph (GaloisField 3 4)).IsSRGWith 81 40 19 20 :=
  paleyGraph_isSRGWith_of_natCard_eq (GaloisField.card 3 4 four_ne_zero) rfl rfl rfl rfl

-- The hypothesis `q ≡ 1 (mod 4)` is needed: over `𝔽₃` the Paley graph is the triangle, of degree
-- `2`, while `(q - 1)/2 = 1`.
example : ¬(paleyGraph (ZMod 3)).IsRegularOfDegree 1 := by
  have h3 : paleyGraph (ZMod 3) = ⊤ := paleyGraph_eq_top (by decide)
  intro h
  -- In the triangle the vertex `0` has the two neighbours `1` and `2`.
  have h2 : ({1, 2} : Finset (ZMod 3)) ⊆ (paleyGraph (ZMod 3)).neighborFinset 0 := by
    intro x hx
    rw [mem_neighborFinset, h3, top_adj]
    revert x
    decide
  have := card_le_card h2
  rw [card_neighborFinset_eq_degree, h.degree_eq] at this
  exact absurd this (by decide)

/-! ### Self-complementarity -/

-- Multiplication by the non-square `2` maps the pentagon onto its complement.
example : ∃ e : paleyGraph (ZMod 5) ≃g (paleyGraph (ZMod 5))ᶜ, ∀ x, e x = 2 * x :=
  exists_iso_compl_mul (by simp) (by decide)

-- It maps the edge `{0, 1}` to the non-edge `{0, 2}`, and the non-edge `{0, 2}` to the edge
-- `{0, 4}`.
example : (paleyGraph (ZMod 5)).Adj 0 1 ∧ ¬(paleyGraph (ZMod 5)).Adj 0 2 ∧
    (paleyGraph (ZMod 5)).Adj 0 4 := by
  simp only [paleyGraph_adj]
  decide

-- A self-complementary Paley graph has `q (q - 1)/4` edges, half of all pairs: `5` for `q = 5`.
example : #(paleyGraph (ZMod 5)).edgeFinset = 5 := by
  have := paleyGraph_zmod_five_isSRGWith.regular.two_mul_card_edgeFinset
  rw [ZMod.card] at this
  omega

-- `18` edges for `q = 9`.
example : #(paleyGraph F9).edgeFinset = 18 := by
  have := paleyGraph_F9_isSRGWith.regular.two_mul_card_edgeFinset
  rw [card_F9] at this
  omega

-- The hypothesis `q ≡ 1 (mod 4)` is needed: `3` is not a square in `𝔽₇`, but the Paley graph of
-- `𝔽₇` is complete and its complement has no edges, so they are not isomorphic.
example : ¬IsSquare (3 : ZMod 7) ∧ IsEmpty (paleyGraph (ZMod 7) ≃g (paleyGraph (ZMod 7))ᶜ) := by
  refine ⟨by decide, ⟨fun e ↦ ?_⟩⟩
  have h : paleyGraph (ZMod 7) = ⊤ := paleyGraph_eq_top (by decide)
  have := e.map_rel_iff (a := 0) (b := 1)
  simp [h] at this

/-! ### Arc-transitivity -/

-- Over `𝔽₉` the Paley graph has `9 · 4 = 36` ordered adjacent pairs, and some automorphism
-- carries any of them to any other.
example : Fintype.card (paleyGraph F9).Dart = 36 := by
  rw [dart_card_eq_twice_card_edges, paleyGraph_F9_isSRGWith.regular.two_mul_card_edgeFinset,
    card_F9]

example {u v u' v' : F9} (h : (paleyGraph F9).Adj u v) (h' : (paleyGraph F9).Adj u' v') :
    ∃ e : paleyGraph F9 ≃g paleyGraph F9, e u = u' ∧ e v = v' :=
  exists_iso_apply_eq_apply_eq h h'

-- Over `𝔽₇` the Paley graph is complete, and every permutation is an automorphism.
example (σ : Equiv.Perm (ZMod 7)) : ∃ e : paleyGraph (ZMod 7) ≃g paleyGraph (ZMod 7), ⇑e = σ := by
  have h : paleyGraph (ZMod 7) = ⊤ := paleyGraph_eq_top (by decide)
  exact ⟨⟨σ, by simp [h, σ.injective.ne_iff]⟩, rfl⟩

end TauCeti.PaleyExample
