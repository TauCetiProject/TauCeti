/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# The norm-two shell of a simply laced Gram matrix

Let `B` be an integer matrix indexed by a finite type `I`, read as the Gram matrix of the lattice
`Q = I → ℤ` with the pairing `⟪a, b⟫ = a ⬝ᵥ B *ᵥ b`. Its **norm-two shell** is the set
`Φ = {a | ⟪a, a⟫ = 2}` (`Matrix.normTwoShell`). When `B` is the Cartan matrix of a simply laced
Dynkin diagram, possibly disconnected, `Q` is the root lattice in simple-root coordinates and `Φ` is
its set of roots; the coordinate vector `Pi.single i 1` is the simple root `αᵢ`.

The file develops the elementary theory of `Φ` in layers of hypotheses.

* For symmetric `B`, `⟪a + b, a + b⟫ = ⟪a, a⟫ + ⟪b, b⟫ + 2⟪a, b⟫`, so for `a, b ∈ Φ` the sum
  `a + b` lies in `Φ` exactly when `⟪a, b⟫ = -1`, and `a - b` exactly when `⟪a, b⟫ = 1`;
  likewise the reflection `x ↦ x - ⟪x, a⟫ a` in a vector of `Φ` preserves `Φ`.
* For positive definite `B`, two vectors of `Φ` pair to `2` exactly when they are equal and to `-2`
  exactly when they are opposite, and otherwise to `-1`, `0` or `1`. The shell is finite.
* If in addition the diagonal is even, every nonzero vector has norm at least two. When also the
  off-diagonal entries are nonpositive, as for a simply laced Cartan matrix, every vector of `Φ`
  has coefficients of one sign: writing `a = a⁺ - a⁻` with disjointly supported nonnegative parts,
  `⟪a⁺, a⁻⟫ ≤ 0`, so two nonzero parts would give `⟪a, a⟫ ≥ 4`.
* For positive definite `B` with diagonal `2` alone, a nonnegative vector of `Φ` that is not simple
  pairs to `1` with some simple root `αᵢ`, and `a - αᵢ` is again a nonnegative vector of `Φ`, of
  height one less. This is the height induction `Matrix.PosDef.normTwoShell_nonneg_induction`:
  every nonnegative vector of `Φ` is reached from a simple root by adding simple roots one at a
  time without leaving `Φ`.

These are the facts about the root set that the integral Chevalley lattice of a simply laced
diagram is built on: its root vectors are indexed by `Φ`, and its bracket on root vectors is
nonzero exactly in the cases `a + b ∈ Φ` and `a = -b` isolated here.
The nonzero height also gives a single integral vector separating all shell vectors by the
pairing, invariant under a specified diagram permutation. Mathlib's `Matrix.cramer` constructs
it, and `Matrix.mulVec_cramer` identifies its root pairings with determinant times height.

## Main definitions

* `Matrix.normTwoShell`: the vectors of norm two of an integer Gram matrix.
* `Matrix.normTwoShellSimple`: the coordinate vectors as elements of the shell, for diagonal `2`.
* `Matrix.normTwoShellCongr`: the bijection of norm-two shells induced by a relabelling of the
  vertices.
* `Matrix.normTwoShellEquivOfIsometry`: the bijection of norm-two shells induced by a linear
  isometry of Gram lattices.

## Main results

* `Matrix.IsSymm.add_mem_normTwoShell_iff`: for `a, b ∈ Φ`, `a + b ∈ Φ ↔ ⟪a, b⟫ = -1`.
* `Matrix.IsSymm.dotProduct_mulVec_add_add_of_mem_normTwoShell`: the norm of `a + b + c` for
  `a, b, c ∈ Φ` in terms of their pairings.
* `Matrix.PosDef.dotProduct_mulVec_eq_two_iff` and
  `Matrix.PosDef.dotProduct_mulVec_eq_neg_two_iff`: for `a, b ∈ Φ`, `⟪a, b⟫ = 2 ↔ a = b` and
  `⟪a, b⟫ = -2 ↔ a = -b`.
* `Matrix.PosDef.dotProduct_mulVec_le_one` and `Matrix.PosDef.neg_one_le_dotProduct_mulVec`: two
  vectors of `Φ` that are neither equal nor opposite pair to at most `1` and at least `-1`;
  `Matrix.PosDef.dotProduct_mulVec_cases` combines them: the pairing is `-1`, `0` or `1`.
* `Matrix.PosDef.finite_normTwoShell`: the shell of a positive definite matrix is finite.
* `Matrix.dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two`: the same trichotomy for two
  vectors of squared length two with integral dot product over any ordered ring.
* `Matrix.PosDef.nonneg_or_nonpos_of_mem_normTwoShell`: with nonpositive off-diagonal entries,
  every vector of `Φ` is nonnegative or nonpositive.
* `Matrix.PosDef.exists_invariant_pairing_ne_zero`: an invariant integral vector pairs
  nontrivially with every shell vector.
* `Matrix.PosDef.exists_sub_single_mem_normTwoShell`: a positive root that is not simple has a
  simple root whose subtraction leaves a positive root.
* `Matrix.PosDef.normTwoShell_nonneg_induction`: the height induction principle for positive roots.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter VI, §1.6 and §4.
* V. G. Kac, *Infinite dimensional Lie algebras*, third edition, Proposition 5.10 and §7.8.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §10.2.
-/

public section

namespace Matrix

open Finset

variable {I : Type*} [Fintype I]

/-- The **norm-two shell** of an integer Gram matrix `B`: the integer vectors `a` with
`a ⬝ᵥ B *ᵥ a = 2`. For the Cartan matrix of a simply laced Dynkin diagram, read in simple-root
coordinates, these are the roots. -/
def normTwoShell (B : Matrix I I ℤ) : Set (I → ℤ) :=
  {a | a ⬝ᵥ B *ᵥ a = 2}

variable {B : Matrix I I ℤ} {a b x : I → ℤ}

theorem mem_normTwoShell : a ∈ B.normTwoShell ↔ a ⬝ᵥ B *ᵥ a = 2 :=
  Iff.rfl

/-- The norm-two shell is symmetric under negation. -/
@[simp]
theorem neg_mem_normTwoShell : -a ∈ B.normTwoShell ↔ a ∈ B.normTwoShell := by
  simp [mem_normTwoShell, mulVec_neg]

/-- The norm-two shell is stable under multiplication by a sign `ζ`, an integer with
`ζ * ζ = 1`. -/
theorem smul_mem_normTwoShell {ζ : ℤ} (hζ : ζ * ζ = 1) (ha : a ∈ B.normTwoShell) :
    ζ • a ∈ B.normTwoShell := by
  rw [mem_normTwoShell] at ha ⊢
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, hζ, one_mul,
    ha]

/-- A vector of the norm-two shell is nonzero. -/
theorem ne_zero_of_mem_normTwoShell (ha : a ∈ B.normTwoShell) : a ≠ 0 := by
  rintro rfl
  simp [mem_normTwoShell] at ha

/-- A coordinate vector lies in the norm-two shell exactly when the diagonal entry is `2`. -/
@[simp]
theorem single_mem_normTwoShell_iff [DecidableEq I] {i : I} :
    Pi.single i 1 ∈ B.normTwoShell ↔ B i i = 2 := by
  rw [mem_normTwoShell, single_one_dotProduct, mulVec_single_one, col_apply]

/-- A coordinate vector lies in the norm-two shell when the diagonal entry is `2`. -/
theorem single_mem_normTwoShell [DecidableEq I] {i : I} (hi : B i i = 2) :
    Pi.single i 1 ∈ B.normTwoShell :=
  single_mem_normTwoShell_iff.mpr hi

section Simple

variable {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ} (hdiag : ∀ i, B i i = 2)

/-- The coordinate vector `Pi.single i 1`, a vector of the norm-two shell as the diagonal entries
are `2`. -/
def normTwoShellSimple (i : I) : B.normTwoShell :=
  ⟨Pi.single i 1, single_mem_normTwoShell (hdiag i)⟩

@[simp]
theorem coe_normTwoShellSimple (i : I) : (normTwoShellSimple hdiag i : I → ℤ) = Pi.single i 1 :=
  (rfl)

theorem normTwoShellSimple_injective : Function.Injective (normTwoShellSimple (B := B) hdiag) :=
  fun _ _ h ↦ Pi.single_left_injective one_ne_zero (congrArg Subtype.val h)

/-- Equality of coordinate roots is equality of their indices. -/
@[simp]
theorem normTwoShellSimple_inj {i j : I} :
    normTwoShellSimple hdiag i = normTwoShellSimple hdiag j ↔ i = j :=
  (normTwoShellSimple_injective hdiag).eq_iff

end Simple

/-- Diagonal entries equal to two put a basis in the norm-two shell, so the shell spans. -/
theorem span_normTwoShell_eq_top_of_diagonal_eq_two (B : Matrix I I ℤ)
    (hdiag : ∀ i, B i i = 2) : Submodule.span ℤ B.normTwoShell = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun ℤ I).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  simpa only [Pi.basisFun_apply] using single_mem_normTwoShell (hdiag i)

/-! ### Symmetric Gram matrices -/

namespace IsSymm

/-- **The sum of two vectors of the norm-two shell lies in it exactly when they pair to `-1`.** -/
theorem add_mem_normTwoShell_iff (hB : B.IsSymm) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) : a + b ∈ B.normTwoShell ↔ a ⬝ᵥ B *ᵥ b = -1 := by
  rw [mem_normTwoShell, hB.add_dotProduct_mulVec_add, ha.out, hb.out]
  omega

/-- The difference of two vectors of the norm-two shell lies in it exactly when they pair to
`1`. -/
theorem sub_mem_normTwoShell_iff (hB : B.IsSymm) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) : a - b ∈ B.normTwoShell ↔ a ⬝ᵥ B *ᵥ b = 1 := by
  rw [mem_normTwoShell, hB.sub_dotProduct_mulVec_sub, ha.out, hb.out]
  omega

/-- The norm of the sum of three vectors of the norm-two shell, in terms of their pairings. -/
theorem dotProduct_mulVec_add_add_of_mem_normTwoShell (hB : B.IsSymm) {c : I → ℤ}
    (ha : a ∈ B.normTwoShell) (hb : b ∈ B.normTwoShell) (hc : c ∈ B.normTwoShell) :
    (a + b + c) ⬝ᵥ B *ᵥ (a + b + c) = 6 + 2 * (a ⬝ᵥ B *ᵥ b + b ⬝ᵥ B *ᵥ c + c ⬝ᵥ B *ᵥ a) := by
  rw [hB.add_dotProduct_mulVec_add, hB.add_dotProduct_mulVec_add, add_dotProduct,
    mem_normTwoShell.mp ha, mem_normTwoShell.mp hb, mem_normTwoShell.mp hc,
    hB.dotProduct_mulVec_comm (x := a) (y := c)]
  ring

/-- The reflection in a vector of the norm-two shell maps the shell to itself. -/
theorem sub_smul_mem_normTwoShell (hB : B.IsSymm) (ha : a ∈ B.normTwoShell)
    (hx : x ∈ B.normTwoShell) : x - (x ⬝ᵥ B *ᵥ a) • a ∈ B.normTwoShell := by
  have h := TauCeti.reflect_vecMul_dotProduct_self hB (u := a)
    (by rw [← dotProduct_mulVec]; exact ha) x
  simp only [← dotProduct_mulVec] at h
  rw [mem_normTwoShell, h]
  exact hx

end IsSymm

/-! ### Positive definite Gram matrices -/

namespace PosDef

/-- **For an even diagonal, every nonzero vector has norm at least two.** -/
theorem two_le_dotProduct_mulVec_self (hB : B.PosDef) (hev : ∀ i, Even (B i i)) (ha : a ≠ 0) :
    2 ≤ a ⬝ᵥ B *ᵥ a := by
  have heven : Even (a ⬝ᵥ B *ᵥ a) :=
    (hB.isHermitian.isSymm.even_sum_mul_diag_iff_even_dotProduct_mulVec a).1
      (Finset.even_sum _ fun i _ ↦ (hev i).mul_left (a i))
  have hpos : 0 < a ⬝ᵥ B *ᵥ a := by simpa using hB.dotProduct_mulVec_pos ha
  obtain ⟨k, hk⟩ := heven
  omega

/-- **Two vectors of the norm-two shell pair to `2` exactly when they are equal.** -/
theorem dotProduct_mulVec_eq_two_iff (hB : B.PosDef) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) : a ⬝ᵥ B *ᵥ b = 2 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ha⟩
  by_contra hne
  have hpos : 0 < (a - b) ⬝ᵥ B *ᵥ (a - b) := by
    simpa using hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hB.isHermitian.isSymm.sub_dotProduct_mulVec_sub, ha.out, hb.out, h] at hpos
  omega

/-- **Two vectors of the norm-two shell pair to `-2` exactly when they are opposite.** -/
theorem dotProduct_mulVec_eq_neg_two_iff (hB : B.PosDef) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) : a ⬝ᵥ B *ᵥ b = -2 ↔ a = -b := by
  have h := hB.dotProduct_mulVec_eq_two_iff ha (neg_mem_normTwoShell.mpr hb)
  rw [mulVec_neg, dotProduct_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- Two distinct vectors of the norm-two shell pair to at most `1`. -/
theorem dotProduct_mulVec_le_one (hB : B.PosDef) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) (hab : a ≠ b) : a ⬝ᵥ B *ᵥ b ≤ 1 := by
  have hpos : 0 < (a - b) ⬝ᵥ B *ᵥ (a - b) := by
    simpa using hB.dotProduct_mulVec_pos (sub_ne_zero.mpr hab)
  rw [hB.isHermitian.isSymm.sub_dotProduct_mulVec_sub, ha.out, hb.out] at hpos
  omega

/-- Two non-opposite vectors of the norm-two shell pair to at least `-1`. -/
theorem neg_one_le_dotProduct_mulVec (hB : B.PosDef)
    (ha : a ∈ B.normTwoShell) (hb : b ∈ B.normTwoShell) (hab : a ≠ -b) :
    -1 ≤ a ⬝ᵥ B *ᵥ b := by
  have h := hB.dotProduct_mulVec_le_one ha (neg_mem_normTwoShell.mpr hb) hab
  rw [mulVec_neg, dotProduct_neg] at h
  omega

/-- For positive definite `B`, two vectors of the norm-two shell, neither equal nor opposite, pair
to `-1`, `0` or `1`. -/
theorem dotProduct_mulVec_cases (hB : B.PosDef) (ha : a ∈ B.normTwoShell)
    (hb : b ∈ B.normTwoShell) (hne : a ≠ b) (hopp : a ≠ -b) :
    a ⬝ᵥ B *ᵥ b = -1 ∨ a ⬝ᵥ B *ᵥ b = 0 ∨ a ⬝ᵥ B *ᵥ b = 1 := by
  have hle := hB.dotProduct_mulVec_le_one ha hb hne
  have hge := hB.neg_one_le_dotProduct_mulVec ha hb hopp
  omega

/-- **The norm-two shell of a positive definite integer matrix is finite.** -/
theorem finite_normTwoShell (hB : B.PosDef) : B.normTwoShell.Finite :=
  (hB.finite_setOfPred_dotProduct_mulVec_le 2).subset fun _ ha ↦ ha.out.le

/-! ### Even diagonal and nonpositive off-diagonal entries -/

/-- **Every vector of the norm-two shell has coefficients of one sign**, for a positive definite
Gram matrix with even diagonal and nonpositive off-diagonal entries, such as a simply laced Cartan
matrix. -/
theorem nonneg_or_nonpos_of_mem_normTwoShell (hB : B.PosDef) (hev : ∀ i, Even (B i i))
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (ha : a ∈ B.normTwoShell) : 0 ≤ a ∨ a ≤ 0 := by
  by_contra h
  push Not at h
  have hp : a⁺ ≠ 0 := fun h' ↦ h.2 (posPart_eq_zero.mp h')
  have hn : a⁻ ≠ 0 := fun h' ↦ h.1 (negPart_eq_zero.mp h')
  have hpn := posPart_dotProduct_mulVec_negPart_nonpos hoff a
  have h2p := hB.two_le_dotProduct_mulVec_self hev hp
  have h2n := hB.two_le_dotProduct_mulVec_self hev hn
  have hnorm := ha.out
  rw [← posPart_sub_negPart a, hB.isHermitian.isSymm.sub_dotProduct_mulVec_sub] at hnorm
  omega

/-- A norm-two vector has nonzero total simple-root coordinate: its coordinates have one sign
and do not all vanish. -/
theorem sum_ne_zero_of_mem_normTwoShell (hB : B.PosDef) (hev : ∀ i, Even (B i i))
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (ha : a ∈ B.normTwoShell) :
    ∑ i, a i ≠ 0 := by
  intro hsum
  apply ne_zero_of_mem_normTwoShell ha
  rcases hB.nonneg_or_nonpos_of_mem_normTwoShell hev hoff ha with hpos | hneg
  · exact funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hpos j)).mp hsum i (Finset.mem_univ i)
  · exact funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hneg j)).mp hsum i (Finset.mem_univ i)

/-- A permutation preserving the Gram matrix fixes an integral vector pairing nontrivially with
every norm-two vector. -/
theorem exists_invariant_pairing_ne_zero (hB : B.PosDef) (hev : ∀ i, Even (B i i))
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (σ : Equiv.Perm I) (hσ : B.reindex σ σ = B) :
    ∃ h : I → ℤ, h ∘ σ.symm = h ∧
      ∀ a : B.normTwoShell, h ⬝ᵥ B *ᵥ (a : I → ℤ) ≠ 0 := by
  classical
  let h := B.cramer (fun _ ↦ 1)
  refine ⟨h, ?_, ?_⟩
  · have hc := cramer_reindex σ B (fun _ ↦ (1 : ℤ))
    rw [hσ] at hc
    simpa only [h, Function.comp_def] using hc.symm
  · intro a
    have hpair : h ⬝ᵥ B *ᵥ (a : I → ℤ) = B.det * ∑ i, (a : I → ℤ) i := by
      rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm]
      dsimp only [h]
      rw [mulVec_cramer]
      simp [dotProduct, Finset.sum_mul, mul_comm]
    rw [hpair]
    exact mul_ne_zero hB.det_pos.ne'
      (hB.sum_ne_zero_of_mem_normTwoShell hev hoff a.property)

/-! ### Positive roots and height induction, for diagonal `2` -/

/-- **A positive root that is not simple has a simple root whose subtraction leaves a positive
root.** For a positive definite Gram matrix with diagonal `2`, a nonnegative vector `a` of the
norm-two shell other than every coordinate vector pairs to `1` with some coordinate vector `αᵢ`, and
`a - αᵢ` is again a nonnegative vector of the shell. -/
theorem exists_sub_single_mem_normTwoShell [DecidableEq I] (hB : B.PosDef)
    (hdiag : ∀ i, B i i = 2) (ha : a ∈ B.normTwoShell)
    (hpos : 0 ≤ a) (hsimple : ∀ i, a ≠ Pi.single i 1) :
    ∃ i, a ⬝ᵥ B *ᵥ Pi.single i 1 = 1 ∧ a - Pi.single i 1 ∈ B.normTwoShell ∧
      0 ≤ a - Pi.single i 1 := by
  -- Some coordinate is positive and pairs positively with `a`, since `⟪a, a⟫ = 2 > 0`.
  obtain ⟨i, hai, hpair⟩ : ∃ i, 0 < a i ∧ 0 < a ⬝ᵥ B *ᵥ Pi.single i 1 := by
    by_contra hcon
    push Not at hcon
    have hnorm : a ⬝ᵥ B *ᵥ a ≤ 0 := by
      rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hi : (B *ᵥ a) i = a ⬝ᵥ B *ᵥ Pi.single i 1 := by
        rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm, single_one_dotProduct]
      rw [hi]
      rcases (hpos i).lt_or_eq with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (hpos i) (hcon i h)
      · rw [← h, Pi.zero_apply, zero_mul]
    rw [ha.out] at hnorm
    omega
  have hαi := single_mem_normTwoShell (hdiag i)
  have hone : a ⬝ᵥ B *ᵥ Pi.single i 1 = 1 :=
    le_antisymm (hB.dotProduct_mulVec_le_one ha hαi (hsimple i)) hpair
  refine ⟨i, hone, (hB.isHermitian.isSymm.sub_mem_normTwoShell_iff ha hαi).mpr hone, fun j ↦ ?_⟩
  -- Both `a i` and `1` are positive integers, and the other coordinates of `a` are nonnegative.
  rcases eq_or_ne j i with rfl | hji
  · simpa using Int.add_one_le_iff.mpr hai
  · simpa [Pi.single_apply, hji] using hpos j

/-- **Height induction on positive roots.** Let `B` be a positive definite Gram matrix with
diagonal `2`, such as the Cartan matrix of a simply laced Dynkin diagram. A property holding at
every simple root `Pi.single i 1`, and passing from a nonnegative vector `a` of the norm-two shell
to `a + Pi.single i 1` whenever the latter is again in the shell, holds at every nonnegative
vector of the shell. -/
@[elab_as_elim]
theorem normTwoShell_nonneg_induction [DecidableEq I] (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    {motive : (I → ℤ) → Prop}
    (simple : ∀ i, motive (Pi.single i 1))
    (add : ∀ a i, a ∈ B.normTwoShell → 0 ≤ a → a + Pi.single i 1 ∈ B.normTwoShell →
      motive a → motive (a + Pi.single i 1))
    (ha : a ∈ B.normTwoShell) (hpos : 0 ≤ a) : motive a := by
  -- Strong induction on the height `∑ i, a i`.
  induction h : (∑ i, a i).toNat using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hsimple : ∃ i, a = Pi.single i 1
    · obtain ⟨i, rfl⟩ := hsimple
      exact simple i
    push Not at hsimple
    obtain ⟨i, -, hsub, hsubpos⟩ :=
      hB.exists_sub_single_mem_normTwoShell hdiag ha hpos hsimple
    have hheight : ∑ j, (a - Pi.single i 1 : I → ℤ) j = ∑ j, a j - 1 := by
      simp [Finset.sum_sub_distrib]
    have hnonneg : 0 ≤ ∑ j, (a - Pi.single i 1 : I → ℤ) j :=
      Finset.sum_nonneg fun j _ ↦ hsubpos j
    have hlt : (∑ j, (a - Pi.single i 1 : I → ℤ) j).toNat < n := by
      rw [← h, hheight]
      omega
    have := add _ i hsub hsubpos (by rwa [sub_add_cancel]) (ih _ hlt hsub hsubpos rfl)
    rwa [sub_add_cancel] at this

end PosDef

/-! ### Vectors of squared length two over an ordered ring -/

/-- **Two vectors of squared length two with integral dot product, neither equal nor opposite,
have dot product `-1`, `0` or `1`.** This is the analogue of `Matrix.PosDef.dotProduct_mulVec_cases`
for the standard dot product over an ordered ring, where `(v ∓ w) ⬝ᵥ (v ∓ w) = 4 ∓ 2 (v ⬝ᵥ w)` is
positive, so the integer `v ⬝ᵥ w` lies strictly between `-2` and `2`. -/
theorem dotProduct_mem_neg_one_zero_one_of_dotProduct_self_eq_two {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {v w : I → R} (hv : v ⬝ᵥ v = 2) (hw : w ⬝ᵥ w = 2)
    (hvw : ∃ z : ℤ, v ⬝ᵥ w = z) (hne : v ≠ w) (hneg : v ≠ -w) :
    v ⬝ᵥ w ∈ ({-1, 0, 1} : Set R) := by
  obtain ⟨z, hz⟩ := hvw
  have hsub : 0 < (v - w) ⬝ᵥ (v - w) := (dotProduct_self_nonneg _).lt_of_ne'
    (dotProduct_self_eq_zero.not.mpr (sub_ne_zero.mpr hne))
  have hadd : 0 < (v + w) ⬝ᵥ (v + w) := (dotProduct_self_nonneg _).lt_of_ne'
    (dotProduct_self_eq_zero.not.mpr fun h ↦ hneg (eq_neg_of_add_eq_zero_left h))
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v, hv, hw, hz] at hsub
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v, hv, hw, hz] at hadd
  have hlt : z < 2 := by exact_mod_cast (by linarith : (z : R) < 2)
  have hgt : -2 < z := by exact_mod_cast (by linarith : (-2 : R) < z)
  rw [hz]
  obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  all_goals simp

section Reindex

variable {J : Type*} [Fintype J] (e : I ≃ J)

/-- A relabelled vector lies in the norm-two shell of the relabelled matrix exactly when the vector
lies in the norm-two shell of the matrix. -/
theorem comp_equiv_symm_mem_normTwoShell_reindex_iff :
    a ∘ e.symm ∈ (B.reindex e e).normTwoShell ↔ a ∈ B.normTwoShell := by
  rw [mem_normTwoShell, mem_normTwoShell, comp_equiv_symm_dotProduct_reindex_mulVec]

variable {e} {B' : Matrix J J ℤ}

/-- **The norm-two shell of a relabelled Gram matrix**: for a relabelling `e : I ≃ J` of the
vertices of `B` with `B.reindex e e = B'`, the bijection `a ↦ a ∘ e.symm` from the norm-two
shell of `B` to that of `B'`. -/
def normTwoShellCongr (he : B.reindex e e = B') : B.normTwoShell ≃ B'.normTwoShell :=
  (e.arrowCongr (Equiv.refl ℤ)).subtypeEquiv fun a => by
    have ha : e.arrowCongr (Equiv.refl ℤ) a = a ∘ e.symm := by
      ext j
      simp
    rw [ha, ← he, comp_equiv_symm_mem_normTwoShell_reindex_iff]

@[simp]
theorem coe_normTwoShellCongr_apply (he : B.reindex e e = B') (a : B.normTwoShell) :
    (normTwoShellCongr he a : J → ℤ) = a ∘ e.symm := by
  ext j
  simp [normTwoShellCongr]

@[simp]
theorem coe_normTwoShellCongr_symm_apply (he : B.reindex e e = B') (b : B'.normTwoShell) :
    ((normTwoShellCongr he).symm b : I → ℤ) = b ∘ e := by
  ext i
  simp [normTwoShellCongr]

end Reindex

/-- Pairing with an invariant lattice vector is constant along a root orbit. -/
theorem dotProduct_mulVec_pow_normTwoShellCongr (B : Matrix I I ℤ) (σ : Equiv.Perm I)
    (hσ : B.reindex σ σ = B) (h : I → ℤ) (hh : h ∘ σ.symm = h)
    (a : B.normTwoShell) (r : ℕ) :
    h ⬝ᵥ B *ᵥ (((normTwoShellCongr hσ ^ r) a : B.normTwoShell) : I → ℤ) =
      h ⬝ᵥ B *ᵥ (a : I → ℤ) := by
  have step (b : B.normTwoShell) :
      h ⬝ᵥ B *ᵥ ((normTwoShellCongr hσ b : B.normTwoShell) : I → ℤ) =
        h ⬝ᵥ B *ᵥ (b : I → ℤ) := by
    rw [coe_normTwoShellCongr_apply]
    simpa only [hσ, hh] using comp_equiv_symm_dotProduct_reindex_mulVec σ B h (b : I → ℤ)
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, step, ih]

section Isometry

variable {J : Type*} [Fintype J] {B' : Matrix J J ℤ}

/-- A vector lies in the norm-two shell of `B` exactly when its image under an isometry from the
Gram lattice of `B` to that of `B'` lies in the norm-two shell of `B'`. -/
theorem apply_mem_normTwoShell_iff {g : (I → ℤ) → J → ℤ}
    (hg : ∀ a b, g a ⬝ᵥ B' *ᵥ g b = a ⬝ᵥ B *ᵥ b) :
    g a ∈ B'.normTwoShell ↔ a ∈ B.normTwoShell := by
  rw [mem_normTwoShell, mem_normTwoShell, hg]

/-- **The norm-two shells of isometric Gram lattices**: a linear isometry `g` from the Gram lattice
of `B` onto that of `B'` restricts to a bijection `a ↦ g a` from the norm-two shell of `B` to that
of `B'`. -/
def normTwoShellEquivOfIsometry (g : (I → ℤ) ≃ₗ[ℤ] (J → ℤ))
    (hg : ∀ a b, g a ⬝ᵥ B' *ᵥ g b = a ⬝ᵥ B *ᵥ b) : B.normTwoShell ≃ B'.normTwoShell :=
  g.toEquiv.subtypeEquiv fun _ => (apply_mem_normTwoShell_iff hg).symm

@[simp]
theorem coe_normTwoShellEquivOfIsometry_apply (g : (I → ℤ) ≃ₗ[ℤ] (J → ℤ))
    (hg : ∀ a b, g a ⬝ᵥ B' *ᵥ g b = a ⬝ᵥ B *ᵥ b) (a : B.normTwoShell) :
    (normTwoShellEquivOfIsometry g hg a : J → ℤ) = g a :=
  (rfl)

@[simp]
theorem coe_normTwoShellEquivOfIsometry_symm_apply (g : (I → ℤ) ≃ₗ[ℤ] (J → ℤ))
    (hg : ∀ a b, g a ⬝ᵥ B' *ᵥ g b = a ⬝ᵥ B *ᵥ b) (b : B'.normTwoShell) :
    ((normTwoShellEquivOfIsometry g hg).symm b : I → ℤ) = g.symm b :=
  (rfl)

/-- The isometry `a ↦ a ∘ e.symm` induced by a relabelling `e` restricts on the norm-two shells to
the relabelling bijection `Matrix.normTwoShellCongr`. -/
theorem normTwoShellEquivOfIsometry_funCongrLeft {e : I ≃ J} (he : B.reindex e e = B')
    (hg : ∀ a b, LinearEquiv.funCongrLeft ℤ ℤ e.symm a ⬝ᵥ B' *ᵥ
      LinearEquiv.funCongrLeft ℤ ℤ e.symm b = a ⬝ᵥ B *ᵥ b) (a : B.normTwoShell) :
    normTwoShellEquivOfIsometry (LinearEquiv.funCongrLeft ℤ ℤ e.symm) hg a =
      normTwoShellCongr he a :=
  Subtype.ext (funext fun j => by simp [LinearMap.funLeft_apply])

end Isometry

end Matrix
