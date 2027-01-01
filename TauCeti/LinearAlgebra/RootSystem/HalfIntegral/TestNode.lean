/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HalfIntegral.Basic
public import TauCeti.LinearAlgebra.RootSystem.Minuscule
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Module.Submodule.Lattice
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.Matrix.RowLattice

/-!
# The test nodes of a Dynkin type

A half-integral point `ν` of a root system need not be half-integral on every integral weight. This
file gives, for each Dynkin type, a short list of fundamental weights `ϖᵢ` that detects the
difference: if `ν` lies in the region of
`TauCeti/LinearAlgebra/RootSystem/HalfIntegral/Basic.lean`, is carried to `-ν` by the Weyl group,
and is half-integral on the roots and on the `ϖᵢ` of the list, then it vanishes on the integral
weights. In the Bourbaki numbering `1, …, n` the list is

* `1` in type `Aₙ` for `n` odd, the standard representation of `SLₙ₊₁`, and nothing for `n` even,
* `n` in type `Bₙ`, the spin representation,
* `1` in type `Cₙ`, the vector representation,
* `1` and `n` in type `Dₙ`, the vector representation and a half-spin representation,
* `7` in type `E₇`, the representation of dimension `56`,

and it is empty in types `E₆`, `E₈`, `F₄` and `G₂`: there, and in type `Aₙ` for `n` even,
half-integrality on the roots suffices. For a root datum with several components see
`TauCeti/LinearAlgebra/RootSystem/HalfIntegral/TestRoot.lean`.
The nodes `TauCeti.DynkinType.IsTestNode` are those of `TauCeti.DynkinType.cartanMatrix`, numbered
from `0`; in type `D` that numbering is the reverse of Bourbaki's.

What makes the list work is that the root lattice, the listed fundamental weights and the doubles of
all weights together generate the weight lattice
(`TauCeti.DynkinType.eq_top_of_forall_isTestNode_single_mem`). For the types with an empty list this
is because the determinant of the Cartan matrix is odd. For the others the fundamental weights are
reached one after the other from the listed ones, along the edges of the Dynkin diagram.

The list is not always the shortest possible: in type `Dₙ` with `n` odd the half-spin weight alone
generates the weight lattice modulo the root lattice. For `n` even both weights are needed.

## Main definitions

* `TauCeti.DynkinType.IsTestNode`: the nodes in the list.

## Main results

* `TauCeti.DynkinType.IsTestNode.isMinuscule`: the listed fundamental weights are minuscule.
* `TauCeti.DynkinType.eq_top_of_forall_isTestNode_single_mem`: the rows of the Cartan matrix, the
  coordinate vectors of the test nodes and the doubles of all vectors generate `ℤʳ`.
* `RootPairing.Base.map_eq_zero_of_forall_isTestNode_halfIntegral`: the detection statement for a
  root pairing of a given Cartan type.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6.12, where these representations separate the half-integral points
  from zero.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plates I–IX.
-/

public section

open Matrix

namespace TauCeti.DynkinType

/-- The **test nodes of a Dynkin type**, in the numbering of `TauCeti.DynkinType.cartanMatrix`: the
nodes whose fundamental weights, together with the roots, detect that a generic half-integral point
vanishes on the integral weights; see
`RootPairing.Base.map_eq_zero_of_forall_isTestNode_halfIntegral`. -/
def IsTestNode : (t : DynkinType) → Fin t.rank → Prop
  | .A n, k => Odd n ∧ (k : ℕ) = 0
  | .B n, k => (k : ℕ) + 1 = n
  | .C _, k => (k : ℕ) = 0
  | .D n, k => (k : ℕ) = 0 ∨ (k : ℕ) + 1 = n
  | .E7, k => (k : ℕ) = 6
  | .E6, _ | .E8, _ | .F4, _ | .G2, _ => False

instance (t : DynkinType) (k : Fin t.rank) : Decidable (t.IsTestNode k) :=
  match t with
  | .A n => inferInstanceAs (Decidable (Odd n ∧ (k : ℕ) = 0))
  | .B n => inferInstanceAs (Decidable ((k : ℕ) + 1 = n))
  | .C _ => inferInstanceAs (Decidable ((k : ℕ) = 0))
  | .D n => inferInstanceAs (Decidable ((k : ℕ) = 0 ∨ (k : ℕ) + 1 = n))
  | .E7 => inferInstanceAs (Decidable ((k : ℕ) = 6))
  | .E6 | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp] theorem isTestNode_A_iff {n : ℕ} {k : Fin n} :
    (A n).IsTestNode k ↔ Odd n ∧ (k : ℕ) = 0 := Iff.rfl

@[simp] theorem isTestNode_B_iff {n : ℕ} {k : Fin n} :
    (B n).IsTestNode k ↔ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isTestNode_C_iff {n : ℕ} {k : Fin n} :
    (C n).IsTestNode k ↔ (k : ℕ) = 0 := Iff.rfl

@[simp] theorem isTestNode_D_iff {n : ℕ} {k : Fin n} :
    (D n).IsTestNode k ↔ (k : ℕ) = 0 ∨ (k : ℕ) + 1 = n := Iff.rfl

@[simp] theorem isTestNode_E7_iff {k : Fin 7} : E7.IsTestNode k ↔ (k : ℕ) = 6 := Iff.rfl

@[simp] theorem not_isTestNode_E6 (k : Fin 6) : ¬ E6.IsTestNode k := id

@[simp] theorem not_isTestNode_E8 (k : Fin 8) : ¬ E8.IsTestNode k := id

@[simp] theorem not_isTestNode_F4 (k : Fin 4) : ¬ F4.IsTestNode k := id

@[simp] theorem not_isTestNode_G2 (k : Fin 2) : ¬ G2.IsTestNode k := id

/-- The fundamental weight of a test node is minuscule. -/
theorem IsTestNode.isMinuscule {t : DynkinType} {k : Fin t.rank} (h : t.IsTestNode k) :
    t.IsMinuscule k := by
  cases t with
  | A n => exact isMinuscule_A k
  | B n => exact isMinuscule_B_iff.mpr (isTestNode_B_iff.mp h)
  | C n => exact isMinuscule_C_iff.mpr (isTestNode_C_iff.mp h)
  | D n => exact isMinuscule_D_iff.mpr ((isTestNode_D_iff.mp h).imp_left (by omega))
  | E7 => exact isMinuscule_E7_iff.mpr (isTestNode_E7_iff.mp h)
  | E6 => exact absurd h (not_isTestNode_E6 k)
  | E8 => exact absurd h (not_isTestNode_E8 k)
  | F4 => exact absurd h (not_isTestNode_F4 k)
  | G2 => exact absurd h (not_isTestNode_G2 k)

/-! ### Reaching each node from the test nodes

For each node `j` other than a test node, these lemmas give a row `i` of the Cartan matrix whose
`j`-th entry is odd and whose other odd entries lie at nodes that come earlier. In types `A` and `C`
the nodes are taken in increasing order, in types `B` and `D` in decreasing order, except that in
type `D` the test node `0` comes first. In type `E₇` they are taken in the order
`7, 6, 5, 4, 1, 3, 2` of Bourbaki labels. -/

section Chains

variable {n : ℕ}

private theorem exists_odd_A {j : Fin n} (hj : (j : ℕ) ≠ 0) :
    ∃ i, Odd (CartanMatrix.A n i j) ∧ ∀ l ≠ j, Even (CartanMatrix.A n i l) ∨ (l : ℕ) < j := by
  refine ⟨⟨j - 1, by omega⟩, ?_, fun l hl ↦ ?_⟩ <;>
    simp only [CartanMatrix.A, of_apply, Fin.ext_iff] at * <;> grind

private theorem exists_odd_B {j : Fin n} (hj : (j : ℕ) + 1 ≠ n) :
    ∃ i, Odd (CartanMatrix.B n i j) ∧ ∀ l ≠ j, Even (CartanMatrix.B n i l) ∨ n - l < n - j := by
  refine ⟨⟨j + 1, by omega⟩, ?_, fun l hl ↦ ?_⟩ <;>
    simp only [CartanMatrix.B, of_apply, Fin.ext_iff] at * <;> grind

private theorem exists_odd_C {j : Fin n} (hj : (j : ℕ) ≠ 0) :
    ∃ i, Odd (CartanMatrix.C n i j) ∧ ∀ l ≠ j, Even (CartanMatrix.C n i l) ∨ (l : ℕ) < j := by
  refine ⟨⟨j - 1, by omega⟩, ?_, fun l hl ↦ ?_⟩ <;>
    simp only [CartanMatrix.C, of_apply, Fin.ext_iff] at * <;> grind

private theorem exists_odd_D {j : Fin n} (hj : (j : ℕ) ≠ 0) (hj' : (j : ℕ) + 1 ≠ n) :
    ∃ i, Odd (CartanMatrix.D n i j) ∧
      ∀ l ≠ j, Even (CartanMatrix.D n i l) ∨ (l : ℕ) = 0 ∨ n - l < n - j := by
  refine ⟨⟨j + 1, by omega⟩, ?_, fun l hl ↦ ?_⟩ <;>
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff] at * <;> grind

/-- In type `E₇`, the row chosen for each node has an odd entry there. The vector lists the chosen
row for each node, the last entry being unused. -/
private theorem odd_E7 : ∀ j : Fin 7, (j : ℕ) ≠ 6 →
    Odd (CartanMatrix.E 7 ((![2, 3, 0, 4, 5, 6, 6] : Fin 7 → Fin 7) j) j) := by
  decide

/-- In type `E₇`, the other odd entries of the chosen row lie at nodes that come earlier. The second
vector lists the position of each node in the order. -/
private theorem even_E7 : ∀ j l : Fin 7, (j : ℕ) ≠ 6 → l ≠ j →
    Even (CartanMatrix.E 7 ((![2, 3, 0, 4, 5, 6, 6] : Fin 7 → Fin 7) j) l) ∨
      (![4, 6, 5, 3, 2, 1, 0] : Fin 7 → ℕ) l < (![4, 6, 5, 3, 2, 1, 0] : Fin 7 → ℕ) j := by
  decide

end Chains

/-- Let `S` be a subgroup of `ℤʳ` containing the rows of the Cartan matrix, the doubles of all
vectors and the coordinate vectors of the test nodes. If for every other node `j` some row has an
odd entry at `j` and its other odd entries lie at test nodes or at nodes coming before `j` in the
order given by `f`, then `S` is everything. -/
private theorem eq_top_of_forall_exists_odd {t : DynkinType} {S : AddSubgroup (Fin t.rank → ℤ)}
    (hS : t.cartanMatrix.rowLattice 2 ≤ S.toIntSubmodule)
    (htest : ∀ i, t.IsTestNode i → Pi.single i 1 ∈ S) (f : Fin t.rank → ℕ)
    (h : ∀ j, ¬ t.IsTestNode j → ∃ i, Odd (t.cartanMatrix i j) ∧
      ∀ l ≠ j, Even (t.cartanMatrix i l) ∨ t.IsTestNode l ∨ f l < f j) : S = ⊤ := by
  have h' := eq_top_of_rowLattice_le hS f fun j ↦ or_iff_not_imp_left.mpr fun hj ↦ by
    obtain ⟨i, hi, hl⟩ := h j fun hj' ↦ hj (htest j hj')
    exact ⟨i, Int.isCoprime_two_right.mpr hi, fun l hlj ↦
      (hl l hlj).imp even_iff_two_dvd.mp (.imp_left (htest l))⟩
  simpa using h'

/-- **The test nodes generate the weight lattice modulo the root lattice and `2`.** In the
coordinates of the fundamental weights the simple roots are the rows of the Cartan matrix. A
subgroup of `ℤʳ` containing them, the coordinate vectors of the test nodes and the double of every
vector is all of `ℤʳ`. -/
theorem eq_top_of_forall_isTestNode_single_mem {t : DynkinType}
    {S : AddSubgroup (Fin t.rank → ℤ)} (hrow : ∀ i, t.cartanMatrix i ∈ S)
    (h2 : ∀ m, 2 • m ∈ S) (htest : ∀ i, t.IsTestNode i → Pi.single i 1 ∈ S) : S = ⊤ := by
  have hS : t.cartanMatrix.rowLattice 2 ≤ S.toIntSubmodule :=
    rowLattice_le_iff.mpr ⟨fun i ↦ (S.mem_toIntSubmodule _).mpr (hrow i), fun j ↦ by
      simpa [AddSubgroup.mem_toIntSubmodule] using h2 (Pi.single j 1)⟩
  -- Either the determinant of the Cartan matrix is odd, or the nodes are reached successively.
  have hdet {d : ℤ} (hd : t.cartanMatrix.det = d) (h : Odd d) : S = ⊤ := by
    subst hd
    rw [rowLattice_eq_top_of_isCoprime_det (Int.isCoprime_two_right.mpr h)] at hS
    simpa using hS
  have hchain := eq_top_of_forall_exists_odd hS htest
  cases t with
  | A n =>
    rw [cartanMatrix_A] at hchain
    rcases Nat.even_or_odd n with hn | hn
    · exact hdet (d := n + 1) (by rw [cartanMatrix_A]; exact CartanMatrix.A_det n)
        (by exact_mod_cast hn.add_one)
    · refine hchain (fun j ↦ j) fun j hj ↦ ?_
      obtain ⟨i, hi, hl⟩ := exists_odd_A fun h ↦ hj (isTestNode_A_iff.mpr ⟨hn, h⟩)
      exact ⟨i, hi, fun l h ↦ (hl l h).imp_right .inr⟩
  | B n =>
    rw [cartanMatrix_B] at hchain
    refine hchain (fun j ↦ n - j) fun j hj ↦ ?_
    obtain ⟨i, hi, hl⟩ := exists_odd_B fun h ↦ hj (isTestNode_B_iff.mpr h)
    exact ⟨i, hi, fun l h ↦ (hl l h).imp_right .inr⟩
  | C n =>
    rw [cartanMatrix_C] at hchain
    refine hchain (fun j ↦ j) fun j hj ↦ ?_
    obtain ⟨i, hi, hl⟩ := exists_odd_C fun h ↦ hj (isTestNode_C_iff.mpr h)
    exact ⟨i, hi, fun l h ↦ (hl l h).imp_right .inr⟩
  | D n =>
    rw [cartanMatrix_D] at hchain
    refine hchain (fun j ↦ n - j) fun j hj ↦ ?_
    obtain ⟨i, hi, hl⟩ := exists_odd_D (fun h ↦ hj (isTestNode_D_iff.mpr (.inl h)))
      fun h ↦ hj (isTestNode_D_iff.mpr (.inr h))
    exact ⟨i, hi, fun l h ↦ (hl l h).imp_right (.imp_left fun h ↦ isTestNode_D_iff.mpr (.inl h))⟩
  | E7 =>
    rw [cartanMatrix_E7] at hchain
    refine hchain ![4, 6, 5, 3, 2, 1, 0] fun j hj ↦ ?_
    have hj (h : (j : ℕ) = 6) : False := hj (isTestNode_E7_iff.mpr h)
    exact ⟨_, odd_E7 j hj, fun l h ↦ (even_E7 j l hj h).imp_right .inr⟩
  | E6 => exact hdet (d := 3) (by rw [cartanMatrix_E6]; exact CartanMatrix.E₆_det) (by decide)
  | E8 => exact hdet (d := 1) (by rw [cartanMatrix_E8]; exact CartanMatrix.E₈_det) (by decide)
  | F4 => exact hdet (d := 1) (by rw [cartanMatrix_F4]; exact CartanMatrix.F₄_det) (by decide)
  | G2 =>
    exact hdet (d := 1)
      (by rw [cartanMatrix_G2]; exact (det_transpose _).trans CartanMatrix.G₂_det) (by decide)

end TauCeti.DynkinType

namespace RootPairing.Base

open TauCeti

variable {ι R M N 𝕜 : Type*} [Finite ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The roots and the test weights detect zero among the generic half-integral points.** Let `b`
be a base of Cartan type `t`, with the simple roots numbered by `e`, and let `ωᵢ` be a fundamental
weight for each test node `i` of `t`. Suppose that

* `ν` takes values between `0` and `1` on the simple roots (`hnonneg`, `hle`),
* `ν` never takes the value `1` on a positive root (`hne`),
* some element of the Weyl group carries `ν` to `-ν` on the integral weights (`hw`), and
* `ν` is half-integral on the simple roots and on the `ωᵢ` (`hhalf`, `htest`).

Then `ν` is zero on the integral weights. -/
theorem map_eq_zero_of_forall_isTestNode_halfIntegral (b : P.Base) {t : DynkinType}
    (e : Fin t.rank ≃ b.support)
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = t.cartanMatrix i j) {ω : {i // t.IsTestNode i} → M}
    (hω : ∀ i j, P.coroot' (e j) (ω i) = if j = i then 1 else 0)
    {ν : M →+ 𝕜} (hnonneg : ∀ i ∈ b.support, 0 ≤ ν (P.root i))
    (hle : ∀ i ∈ b.support, ν (P.root i) ≤ 1) (hne : ∀ j, b.IsPos j → ν (P.root j) ≠ 1)
    {w : P.weylGroup} (hw : ∀ x ∈ P.flip.coweightLattice, ν (w • x) = -ν x)
    (hhalf : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν (P.root i) = n)
    (htest : ∀ i, ∃ n : ℤ, 2 * ν (ω i) = n) {x : M}
    (hx : x ∈ P.flip.coweightLattice) : ν x = 0 := by
  exact b.map_eq_zero_of_forall_mem_halfIntegral e (J := {i | t.IsTestNode i})
    (fun S hrow h2 htest ↦ DynkinType.eq_top_of_forall_isTestNode_single_mem
      (fun i ↦ by simpa only [he] using hrow i) h2 htest) hω hnonneg hle hne hw hhalf htest hx

end RootPairing.Base
