/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Matched.Chord
public import TauCeti.LowDimTopology.Bordered.TypeDD

/-!
# The identity type `DD` bimodule of a pointed matched circle

The identity cobordism of the surface `F(Z)` of a pointed matched circle `Z` has a type `DD`
bimodule `CFDD(𝕀_Z)` over the algebras `A(Z)` and `A(-Z)`. Lipshitz, Ozsváth and Thurston describe
it combinatorially: it has one generator for each pair of complementary idempotents, `I(s)` on the
side of `Z` and `I(sᶜ)` on the side of `-Z`, and the structure map

`δ¹ = ∑_ξ a(ξ) ⊗ a(-ξ)`,

summed over the chords `ξ` of `Z`, where `-ξ` is the same chord seen from the reversed circle. This
file defines this type `DD` structure, and proves its structure equation, for any map `M : α → β`
(`TauCeti.StrandsAlgebra.identityTypeDD`), over a ring of characteristic two. It is `CFDD(𝕀_Z)`
when `M` is the matching of a pointed matched circle `Z`, every pair in `β` being matched to exactly
two points; for other maps it is a degenerate structure of the same shape.

Here `Z` is recorded, as in `TauCeti.StrandsAlgebra.matchedSubalgebra`, by a matching `M : α → β`
of the points of a finite linear order `α` by the pairs `β`, and `A(Z)` is the algebra of the
matching. The reversed circle `-Z` is the same matching read on the order dual `αᵒᵈ`, and a chord
`ξ` from `i` up to `j` is the chord `-ξ` from `j` up to `i` of `αᵒᵈ`, the rotation `ξ.reverse`
(`TauCeti.StrandDiagram.reverse_single`). The set `β` is the set of pairs, so the generators are the
sets `s` of pairs, lying over the idempotents `I(s) ⊗ I(sᶜ)`
(`TauCeti.StrandsAlgebra.complementIdem`), and the coefficient from `s` to `t` is the corner

`(I(s) ⊗ I(sᶜ)) (∑_ξ a(ξ) ⊗ a(-ξ)) (I(t) ⊗ I(tᶜ))`

of the chord sum `TauCeti.StrandsAlgebra.chordSum`.

**The structure equation.** Each term `I(s) a(ξ) ⊗ I(sᶜ) a(-ξ)` ends at a complementary pair of
idempotents again
(`TauCeti.StrandsAlgebra.sum_complementIdem_mul_chordSum_mul_complementIdem`), so the
equation `d δ + δ * δ = 0` reduces to the vanishing of
`(I(s) ⊗ I(sᶜ)) (d Ω + Ω Ω)` for the chord sum `Ω`
(`complementIdem_mul_ungradedTensorDifferential_chordSum_add_chordSum_mul_chordSum_eq_zero`).
Its terms cancel in pairs:

* the differential of a chord `i ↦ j` resolves its crossings with the horizontal strands of the
  idempotent, which gives the products `a(w ↦ j) a(i ↦ w)` over the points `w` between `i` and `j`
  (`TauCeti.StrandsAlgebra.matchedSubalgebraIdem_mul_matchedDifferential_matchedChord`). On the
  side of `-Z` the same two chords concatenate to `-(i ↦ j)`, so each of these terms of `d Ω` is a
  term of `Ω Ω`, and likewise with the roles of `Z` and `-Z` exchanged;
* any two other chords `ξ` and `η` give the same term of `Ω Ω` in either order: after the
  complementary idempotents, both products are the diagram of the two chords with the remaining
  horizontal strands, and one order is composable on both sides exactly when the other is. On each
  side a product vanishes only for overlapping chords, `a < c < b < e`
  (`TauCeti.StrandDiagram.composable_addHorizontal_single_iff`), and the overlap of `ξ` before `η`
  on the side of `Z` is the overlap of `η` before `ξ` on the side of `-Z`.

Every term therefore appears twice, and the sum vanishes in characteristic two. That the
idempotents of a generator are complementary matters for chords whose ends are matched: the
differential of such a chord need not be a sum of products of shorter chords, but `I(s) a(ξ)` and
`I(sᶜ) a(-ξ)` are then never both nonzero.

The identity type `DD` bimodule of the torus algebra, over the summands with one strand, is
constructed directly in `TauCeti.StrandsAlgebra.torusIdentityTypeDD`.

## Main definitions

* `TauCeti.StrandsAlgebra.chordSum`: the chord sum `∑_ξ a(ξ) ⊗ a(-ξ)`.
* `TauCeti.StrandsAlgebra.complementIdem`: the idempotent `I(s) ⊗ I(sᶜ)`.
* `TauCeti.StrandsAlgebra.identityTypeDD`: the identity type `DD` bimodule.

## Main results

* `TauCeti.StrandsAlgebra.sum_complementIdem_mul_chordSum_mul_complementIdem`: the chord sum
  preserves complementary pairs of idempotents.
* `complementIdem_mul_ungradedTensorDifferential_chordSum_add_chordSum_mul_chordSum_eq_zero`:
  `(I(s) ⊗ I(sᶜ)) (d Ω + Ω Ω) = 0`.
* `TauCeti.StrandsAlgebra.identityTypeDD_coeff`: the coefficients of the identity type `DD`
  bimodule are the corners of the chord sum.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598)
  (the type `DD` bimodule of the identity cobordism, `δ¹ = ∑_ξ a(ξ) ⊗ a(-ξ)` over the
  complementary idempotents).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §3.1
  and §3.2 (the strands algebra, its differential and the algebra of a pointed matched circle).
-/

public section

noncomputable section

open Finset OrderDual

open scoped TensorProduct

namespace TauCeti

namespace StrandsAlgebra

open StrandDiagram

section Semiring

variable (R : Type*) {α β : Type*} [CommSemiring R] [LinearOrder α] [Fintype α] [DecidableEq β]
  [Fintype β] (M : α → β)

/-- The differential `d ⊗ 1 + 1 ⊗ d` of `A(Z) ⊗ A(-Z)`. -/
local notation "𝒟" => ungradedTensorDifferential (matchedDifferential R M)
  (matchedDifferential R (M ∘ ofDual))

/-- **The chord sum** `∑_ξ a(ξ) ⊗ a(-ξ)` in `A(Z) ⊗ A(-Z)`, over the chords `ξ` from `i` up to
`j`; the chord `-ξ` of the reversed circle runs from `j` up to `i` in `αᵒᵈ`. -/
def chordSum : matchedSubalgebra R M ⊗[R] matchedSubalgebra R (M ∘ ofDual) :=
  ∑ i, ∑ j, matchedChord R M i j ⊗ₜ matchedChord R (M ∘ ofDual) (toDual j) (toDual i)

/-- The idempotent `I(s) ⊗ I(sᶜ)` of a pair of complementary sets of pairs. -/
def complementIdem (s : Finset β) :
    matchedSubalgebra R M ⊗[R] matchedSubalgebra R (M ∘ ofDual) :=
  matchedSubalgebraIdem R M s ⊗ₜ matchedSubalgebraIdem R (M ∘ ofDual) sᶜ

theorem chordSum_def :
    chordSum R M =
      ∑ i, ∑ j, matchedChord R M i j ⊗ₜ matchedChord R (M ∘ ofDual) (toDual j) (toDual i) :=
  (rfl)

theorem complementIdem_def (s : Finset β) :
    complementIdem R M s =
      matchedSubalgebraIdem R M s ⊗ₜ matchedSubalgebraIdem R (M ∘ ofDual) sᶜ :=
  (rfl)

/-- The idempotents `I(s) ⊗ I(sᶜ)` are orthogonal: their product is `I(s) ⊗ I(sᶜ)` when `s = t`
and zero otherwise. -/
theorem complementIdem_mul_complementIdem (s t : Finset β) :
    complementIdem R M s * complementIdem R M t = if s = t then complementIdem R M s else 0 := by
  rw [complementIdem_def, complementIdem_def, Algebra.TensorProduct.tmul_mul_tmul,
    matchedSubalgebraIdem_mul_matchedSubalgebraIdem,
    matchedSubalgebraIdem_mul_matchedSubalgebraIdem]
  split_ifs <;> simp_all

/-- The idempotent `I(s) ⊗ I(sᶜ)` is idempotent. -/
@[simp]
theorem complementIdem_mul_self (s : Finset β) :
    complementIdem R M s * complementIdem R M s = complementIdem R M s := by
  rw [complementIdem_mul_complementIdem, ite_eq_left rfl]

/-- `I(s) ⊗ I(sᶜ)` times the term `a(i ↦ j) ⊗ a(-(i ↦ j))` of the chord sum. -/
private theorem complementIdem_mul_tmul (s : Finset β) (i j : α) :
    complementIdem R M s *
        (matchedChord R M i j ⊗ₜ matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) =
      (matchedSubalgebraIdem R M s * matchedChord R M i j) ⊗ₜ
        (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- The terms of `(I(s) ⊗ I(sᶜ)) ∑_ξ a(ξ) ⊗ a(-ξ)`. -/
theorem complementIdem_mul_chordSum (s : Finset β) :
    complementIdem R M s * chordSum R M =
      ∑ i, ∑ j, (matchedSubalgebraIdem R M s * matchedChord R M i j) ⊗ₜ
        (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  simp only [chordSum, mul_sum, complementIdem_mul_tmul]

variable {R M} in
/-- A term of `(I(s) ⊗ I(sᶜ)) ∑_ξ a(ξ) ⊗ a(-ξ)` vanishes unless the chord starts at a pair of `s`
and ends at a pair of `sᶜ`. -/
private theorem mul_tmul_mul_eq_zero {s : Finset β} {i j : α} (h : ¬(i < j ∧ M i ∈ s ∧ M j ∉ s)) :
    (matchedSubalgebraIdem R M s * matchedChord R M i j) ⊗ₜ[R]
        (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) = 0 := by
  by_cases hij : i < j
  · by_cases hi : M i ∈ s
    · have hj : M j ∈ s := by grind
      rw [matchedSubalgebraIdem_mul_matchedChord_eq_zero (M := M ∘ ofDual) (by simp [hj]),
        TensorProduct.tmul_zero]
    · rw [matchedSubalgebraIdem_mul_matchedChord_eq_zero (by simp [hi]),
        TensorProduct.zero_tmul]
  · rw [matchedChord_of_not_lt hij, mul_zero, TensorProduct.zero_tmul]

/-- **Each term of `(I(s) ⊗ I(sᶜ)) ∑_ξ a(ξ) ⊗ a(-ξ)` ends at a complementary pair of idempotents**:
those of `s` with the pair of `i` replaced by that of `j`, and of its complement. -/
private theorem sum_mul_tmul_mul_mul_complementIdem (s : Finset β) (i j : α) :
    ∑ t, (matchedSubalgebraIdem R M s * matchedChord R M i j) ⊗ₜ[R]
        (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) * complementIdem R M t =
      (matchedSubalgebraIdem R M s * matchedChord R M i j) ⊗ₜ[R]
        (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  by_cases hv : i < j ∧ M i ∈ s ∧ M j ∉ s
  swap
  · simp [mul_tmul_mul_eq_zero hv]
  set o := insert (M j) (s.erase (M i))
  have hA := matchedSubalgebraIdem_mul_matchedChord_mul_matchedSubalgebraIdem (R := R) (M := M) s
    i j
  have hB := matchedSubalgebraIdem_mul_matchedChord_mul_matchedSubalgebraIdem (R := R)
    (M := M ∘ ofDual) sᶜ (toDual j) (toDual i)
  have ho : insert ((M ∘ ofDual) (toDual i)) (sᶜ.erase ((M ∘ ofDual) (toDual j))) = oᶜ := by
    ext b
    simp only [Function.comp_apply, ofDual_toDual, mem_insert, mem_erase, mem_compl, o]
    grind
  rw [ho] at hB
  rw [← hA, ← hB]
  simp only [complementIdem, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
    matchedSubalgebraIdem_mul_matchedSubalgebraIdem, compl_inj_iff]
  rw [sum_eq_single o (fun t _ ht ↦ by simp [Ne.symm ht]) (by simp)]
  simp [o]

/-- **The chord sum preserves complementary idempotents**: after `I(s) ⊗ I(sᶜ)`, each term of
`∑_ξ a(ξ) ⊗ a(-ξ)` ends at a complementary pair `I(t) ⊗ I(tᶜ)`, the pair `t` being that of `s` with
the pair of the start of the chord replaced by that of its end. -/
theorem sum_complementIdem_mul_chordSum_mul_complementIdem (s : Finset β) :
    ∑ t, complementIdem R M s * chordSum R M * complementIdem R M t =
      complementIdem R M s * chordSum R M := by
  simp_rw [complementIdem_mul_chordSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_mul_tmul_mul_mul_complementIdem R M s i j

/-- The corner `(I(s) P) ⊗ (I(sᶜ) Q)` of an elementary tensor `P ⊗ Q`. -/
private def cornerTensor (s : Finset β) (P : matchedSubalgebra R M)
    (Q : matchedSubalgebra R (M ∘ ofDual)) :
    matchedSubalgebra R M ⊗[R] matchedSubalgebra R (M ∘ ofDual) :=
  (matchedSubalgebraIdem R M s * P) ⊗ₜ (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ * Q)

/-- The differential of `a(i ↦ j)` in the corner. -/
private theorem cornerTensor_matchedDifferential [CharP R 2] (s : Finset β) (i j : α) :
    cornerTensor R M s (matchedDifferential R M (matchedChord R M i j))
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) =
      ∑ w, cornerTensor R M s (matchedChord R M w j * matchedChord R M i w)
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  simp only [cornerTensor]
  by_cases hc : M i ∈ s ∧ M j = M i
  · have hB : matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
        matchedChord R (M ∘ ofDual) (toDual j) (toDual i) = 0 :=
      matchedSubalgebraIdem_mul_matchedChord_eq_zero (by simp [hc.2, hc.1])
    simp [hB]
  · rw [matchedSubalgebraIdem_mul_matchedDifferential_matchedChord hc, TensorProduct.sum_tmul]
    simp only [mul_assoc]

/-- The differential of `a(-(i ↦ j))` in the corner. -/
private theorem cornerTensor_matchedDifferential_dual [CharP R 2] (s : Finset β) (i j : α) :
    cornerTensor R M s (matchedChord R M i j)
        (matchedDifferential R (M ∘ ofDual) (matchedChord R (M ∘ ofDual) (toDual j) (toDual i))) =
      ∑ w, cornerTensor R M s (matchedChord R M i j)
        (matchedChord R (M ∘ ofDual) (toDual w) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual w)) := by
  simp only [cornerTensor]
  by_cases hc : M j ∉ s ∧ M i = M j
  · have hA : matchedSubalgebraIdem R M s * matchedChord R M i j = 0 :=
      matchedSubalgebraIdem_mul_matchedChord_eq_zero (by simp [hc.2, hc.1])
    simp [hA]
  · rw [matchedSubalgebraIdem_mul_matchedDifferential_matchedChord (by simpa using hc),
      ← Equiv.sum_comp toDual, TensorProduct.tmul_sum]
    simp only [mul_assoc]

/-- **Abutting chords on the side of `Z` against the differential on the side of `-Z`.** -/
private theorem cornerTensor_mul_mul (s : Finset β) (i w j : α) :
    cornerTensor R M s (matchedChord R M i w * matchedChord R M w j)
        (matchedChord R (M ∘ ofDual) (toDual w) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual w)) =
      cornerTensor R M s (matchedChord R M i j)
        (matchedChord R (M ∘ ofDual) (toDual w) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual w)) := by
  simp only [cornerTensor]
  by_cases hlt : i < w ∧ w < j
  · rw [← mul_assoc, matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord s hlt.1 hlt.2]
    split_ifs with hw
    · have hB : matchedSubalgebraIdem R (M ∘ ofDual) sᶜ *
          matchedChord R (M ∘ ofDual) (toDual w) (toDual i) = 0 :=
        matchedSubalgebraIdem_mul_matchedChord_eq_zero (by simp [mem_of_mem_erase hw])
      rw [← mul_assoc, hB, zero_mul, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    · rfl
  · simp [matchedChord_mul_matchedChord_eq_zero (M := M ∘ ofDual) (i := toDual w) (j := toDual i)
      (i' := toDual j) (j' := toDual w) (by simpa [and_comm] using hlt)]

/-- **Abutting chords on the side of `-Z` against the differential on the side of `Z`.** -/
private theorem cornerTensor_mul_mul_dual (s : Finset β) (i w j : α) :
    cornerTensor R M s (matchedChord R M w j * matchedChord R M i w)
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual w) *
          matchedChord R (M ∘ ofDual) (toDual w) (toDual i)) =
      cornerTensor R M s (matchedChord R M w j * matchedChord R M i w)
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  simp only [cornerTensor]
  by_cases hlt : i < w ∧ w < j
  · rw [← mul_assoc (matchedSubalgebraIdem R (M ∘ ofDual) sᶜ),
      matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord (M := M ∘ ofDual) sᶜ
        (toDual_lt_toDual.2 hlt.2) (toDual_lt_toDual.2 hlt.1)]
    split_ifs with hw
    · have hA : matchedSubalgebraIdem R M s * matchedChord R M w j = 0 :=
        matchedSubalgebraIdem_mul_matchedChord_eq_zero (by
          simp only [Function.comp_apply, ofDual_toDual, mem_erase, mem_compl] at hw
          simp [hw.2])
      rw [← mul_assoc, hA, zero_mul, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    · rfl
  · simp [matchedChord_mul_matchedChord_eq_zero fun h ↦ hlt ⟨h.2, h.1⟩]

omit [Fintype β] [DecidableEq β] in
/-- Two elementary tensors whose factors are given by conditional formulas agree when the
conditions agree and so do the values. -/
private theorem tmul_eq_tmul_of_coe_eq_ite {N : α → β} {x x' : matchedSubalgebra R N}
    {y y' : matchedSubalgebra R (N ∘ ofDual)} {X X' : StrandsAlgebra R α}
    {Y Y' : StrandsAlgebra R αᵒᵈ} {p q p' q' : Prop} [Decidable p] [Decidable q] [Decidable p']
    [Decidable q'] (hx : (x : StrandsAlgebra R α) = if p then X else 0)
    (hy : (y : StrandsAlgebra R αᵒᵈ) = if q then Y else 0)
    (hx' : (x' : StrandsAlgebra R α) = if p' then X' else 0)
    (hy' : (y' : StrandsAlgebra R αᵒᵈ) = if q' then Y' else 0) (hpq : p ∧ q ↔ p' ∧ q')
    (heq : p ∧ q → X = X' ∧ Y = Y') : x ⊗ₜ[R] y = x' ⊗ₜ[R] y' := by
  by_cases hc : p ∧ q
  · have hc' := hpq.1 hc
    congr 1
    · exact Subtype.ext (by rw [hx, hx', ite_eq_left hc.1, ite_eq_left hc'.1, (heq hc).1])
    · exact Subtype.ext (by rw [hy, hy', ite_eq_left hc.2, ite_eq_left hc'.2, (heq hc).2])
  · have hc' : ¬(p' ∧ q') := fun h ↦ hc (hpq.2 h)
    have zero {z : matchedSubalgebra R N} {w : matchedSubalgebra R (N ∘ ofDual)} {P Q : Prop}
        [Decidable P] [Decidable Q] {Z : StrandsAlgebra R α} {W : StrandsAlgebra R αᵒᵈ}
        (hz : (z : StrandsAlgebra R α) = if P then Z else 0)
        (hw : (w : StrandsAlgebra R αᵒᵈ) = if Q then W else 0) (h : ¬(P ∧ Q)) :
        z ⊗ₜ[R] w = 0 := by
      rcases not_and_or.1 h with h | h
      · rw [show z = 0 from Subtype.ext (by rw [hz, ite_eq_right h, ZeroMemClass.coe_zero]),
          TensorProduct.zero_tmul]
      · rw [show w = 0 from Subtype.ext (by rw [hw, ite_eq_right h, ZeroMemClass.coe_zero]),
          TensorProduct.tmul_zero]
    rw [zero hx hy hc, zero hx' hy' hc']

/-- Two chords with four distinct ends give the same term in either order: the conditions for
the two products are symmetric, and so are the diagrams of the two chords. -/
private theorem cornerTensor_mul_comm_of_ne (s : Finset β) {i j i' j' : α} (h : i < j)
    (h' : i' < j') (hii : i ≠ i') (hjj : j ≠ j') (hji : j ≠ i') (hij : j' ≠ i) :
    cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) =
      cornerTensor R M s (matchedChord R M i' j' * matchedChord R M i j)
        (matchedChord R (M ∘ ofDual) (toDual j') (toDual i') *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  simp only [cornerTensor, ← mul_assoc]
  have hne : toDual i ≠ toDual i' ∧ toDual j ≠ toDual j' ∧ toDual j ≠ toDual i' ∧
      toDual i ≠ toDual j' := by simp [hii, hjj, hji, Ne.symm hij]
  refine tmul_eq_tmul_of_coe_eq_ite R
    (coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_of_ne s h h' hji)
    (coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_of_ne (α := αᵒᵈ)
      (M := M ∘ ofDual) sᶜ (toDual_lt_toDual.2 h) (toDual_lt_toDual.2 h') hne.2.2.2)
    (coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_of_ne s h' h hij)
    (coe_matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_of_ne (α := αᵒᵈ)
      (M := M ∘ ofDual) sᶜ (toDual_lt_toDual.2 h') (toDual_lt_toDual.2 h) hne.2.2.1.symm) ?_
    fun _ ↦ ⟨?_, ?_⟩
  · simp only [composable_addHorizontal_single_iff h h' hii hji hjj,
      composable_addHorizontal_single_iff h' h (Ne.symm hii) hij (Ne.symm hjj),
      composable_addHorizontal_single_iff (α := αᵒᵈ) (toDual_lt_toDual.2 h)
        (toDual_lt_toDual.2 h') hne.2.1 hne.2.2.2 hne.1,
      composable_addHorizontal_single_iff (α := αᵒᵈ) (toDual_lt_toDual.2 h')
        (toDual_lt_toDual.2 h) hne.2.1.symm hne.2.2.1.symm hne.1.symm,
      Function.comp_apply, ofDual_toDual, toDual_lt_toDual, mem_erase, mem_insert, mem_compl]
    grind
  · rw [addHorizontal_single_trans_comm hii hji (Ne.symm hij) hjj, erase_right_comm]
  · rw [addHorizontal_single_trans_comm (α := αᵒᵈ) hne.2.1 hne.2.2.2 hne.2.2.1 hne.1,
      erase_right_comm]

/-- **Chords which neither abut nor follow each other commute in the corner.** -/
private theorem cornerTensor_mul_comm (s : Finset β) {i j i' j' : α} (hji : j ≠ i')
    (hij : j' ≠ i) :
    cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) =
      cornerTensor R M s (matchedChord R M i' j' * matchedChord R M i j)
        (matchedChord R (M ∘ ofDual) (toDual j') (toDual i') *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) := by
  by_cases hlt : i < j ∧ i' < j'
  swap
  · simp [cornerTensor, matchedChord_mul_matchedChord_eq_zero hlt,
      matchedChord_mul_matchedChord_eq_zero fun h ↦ hlt ⟨h.2, h.1⟩]
  obtain ⟨h, h'⟩ := hlt
  by_cases hii : i = i'
  · -- Two chords starting at the same point: the second cannot start after the first.
    subst hii
    simp only [cornerTensor, ← mul_assoc,
      matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_eq_zero, TensorProduct.zero_tmul]
  by_cases hjj : j = j'
  · -- Two chords ending at the same point: on the side of `-Z` they start at the same point.
    subst hjj
    simp only [cornerTensor, ← mul_assoc,
      matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_eq_zero, TensorProduct.tmul_zero]
  exact cornerTensor_mul_comm_of_ne R M s h h' hii hjj hji hij

/-- A chord followed by a chord in the opposite direction vanishes. -/
private theorem cornerTensor_mul_mul_swap (s : Finset β) (i j : α) :
    cornerTensor R M s (matchedChord R M i j * matchedChord R M j i)
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual i) (toDual j)) = 0 := by
  by_cases h : i < j
  · simp [cornerTensor, matchedChord_of_not_lt (lt_asymm h)]
  · simp [cornerTensor, matchedChord_of_not_lt h]

/-- A chord cannot follow itself. -/
private theorem cornerTensor_mul_self (s : Finset β) (i j : α) :
    cornerTensor R M s (matchedChord R M i j * matchedChord R M i j)
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j) (toDual i)) = 0 := by
  rw [cornerTensor, ← mul_assoc, matchedSubalgebraIdem_mul_matchedChord_mul_matchedChord_eq_zero,
    TensorProduct.zero_tmul]

private theorem complementIdem_mul_tmul_eq_cornerTensor (s : Finset β) (P : matchedSubalgebra R M)
    (Q : matchedSubalgebra R (M ∘ ofDual)) :
    complementIdem R M s * (P ⊗ₜ Q) = cornerTensor R M s P Q :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-- **The pairs of chords which neither abut nor follow each other cancel in pairs.** -/
private theorem sum_cornerTensor_of_ne [CharP R 2] (s : Finset β) :
    ∑ i, ∑ j, ∑ i', ∑ j', (if j ≠ i' ∧ j' ≠ i then
      cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) else 0) = 0 := by
  simp only [← Fintype.sum_prod_type']
  refine sum_involution
    (fun q _ ↦ (q.snd.snd.fst, q.snd.snd.snd, q.fst, q.snd.fst)) ?_ ?_
    (fun _ _ ↦ mem_univ _) fun _ _ ↦ rfl
  · rintro ⟨i, j, i', j'⟩ -
    dsimp only
    by_cases hc : j ≠ i' ∧ j' ≠ i
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.2, hc.1⟩, cornerTensor_mul_comm R M s hc.1 hc.2]
      exact add_self_eq_zero_of_charTwo R _
    · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc ⟨h.2, h.1⟩, add_zero]
  · rintro ⟨i, j, i', j'⟩ - hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, -⟩ := heq
    exact hne (by split_ifs <;> simp [cornerTensor_mul_self])

/-- A product of two chords in the corner splits according to whether the second chord starts
where the first ends, the first starts where the second ends, or neither; the first two cases
cannot both happen for nonzero chords. -/
private theorem cornerTensor_mul_eq (s : Finset β) (i j i' j' : α) :
    cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) =
      (if i' = j then cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) else 0) +
      (if j' = i then cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
        (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
          matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) else 0) +
      (if j ≠ i' ∧ j' ≠ i then
        cornerTensor R M s (matchedChord R M i j * matchedChord R M i' j')
          (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
            matchedChord R (M ∘ ofDual) (toDual j') (toDual i')) else 0) := by
  by_cases h₁ : i' = j
  · by_cases h₂ : j' = i
    · subst h₁ h₂
      simp [cornerTensor_mul_mul_swap]
    · simp [h₁, h₂]
  · by_cases h₂ : j' = i
    · simp [h₁, h₂]
    · simp [h₁, h₂, Ne.symm h₁]

/-- **The chord sum squares to its differential at complementary idempotents.** For the chord sum
`Ω = ∑_ξ a(ξ) ⊗ a(-ξ)`, the element `(I(s) ⊗ I(sᶜ)) (d Ω + Ω Ω)` vanishes: the differential of a
chord on one side is the concatenation of two abutting chords on the other, and any two other
chords give the same term of `Ω Ω` in either order. -/
theorem complementIdem_mul_ungradedTensorDifferential_chordSum_add_chordSum_mul_chordSum_eq_zero
    [CharP R 2] (s : Finset β) :
    complementIdem R M s * (𝒟 (chordSum R M) + chordSum R M * chordSum R M) =
      0 := by
  set S₁ := ∑ i, ∑ j, ∑ w, cornerTensor R M s (matchedChord R M w j * matchedChord R M i w)
    (matchedChord R (M ∘ ofDual) (toDual j) (toDual i))
  set S₂ := ∑ i, ∑ j, ∑ w, cornerTensor R M s (matchedChord R M i j)
    (matchedChord R (M ∘ ofDual) (toDual w) (toDual i) *
      matchedChord R (M ∘ ofDual) (toDual j) (toDual w))
  have hD : complementIdem R M s * 𝒟 (chordSum R M) = S₁ + S₂ := by
    simp only [chordSum, map_sum, ungradedTensorDifferential_tmul, mul_sum, mul_add,
      complementIdem_mul_tmul_eq_cornerTensor, cornerTensor_matchedDifferential,
      cornerTensor_matchedDifferential_dual, sum_add_distrib, S₁, S₂]
  have hΩ : complementIdem R M s * (chordSum R M * chordSum R M) = S₂ + S₁ := by
    simp only [chordSum, sum_mul]
    simp only [mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      complementIdem_mul_tmul_eq_cornerTensor]
    rw [sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun i' _ ↦
      sum_congr rfl fun j' _ ↦ cornerTensor_mul_eq R M s i j i' j']
    simp only [sum_add_distrib, sum_cornerTensor_of_ne, add_zero]
    congr 1
    · -- The second chord starts where the first ends: the differential on the side of `-Z`.
      refine sum_congr rfl fun i _ ↦ ?_
      calc _ = ∑ j, ∑ j', cornerTensor R M s (matchedChord R M i j')
              (matchedChord R (M ∘ ofDual) (toDual j) (toDual i) *
                matchedChord R (M ∘ ofDual) (toDual j') (toDual j)) :=
            sum_congr rfl fun j _ ↦ by
              rw [sum_comm]
              simp only [sum_ite_eq', mem_univ, ite_true, cornerTensor_mul_mul]
        _ = _ := sum_comm
    · -- The first chord starts where the second ends: the differential on the side of `Z`.
      simp only [sum_ite_eq', mem_univ, ite_true, cornerTensor_mul_mul_dual]
      rw [sum_comm]
      refine (sum_congr rfl fun j _ ↦ sum_comm).trans ?_
      exact sum_comm
  rw [mul_add, hD, hΩ, add_comm S₂ S₁]
  exact add_self_eq_zero_of_charTwo R _

/-- The idempotents `I(s) ⊗ I(sᶜ)` are cycles. -/
@[simp]
theorem ungradedTensorDifferential_complementIdem (s : Finset β) :
    𝒟 (complementIdem R M s) = 0 :=
  ungradedTensorDifferential_tmul_eq_zero (matchedDifferential_matchedSubalgebraIdem (M := M) s)
    (matchedDifferential_matchedSubalgebraIdem (M := M ∘ ofDual) sᶜ)

end Semiring

section Ring

variable (R : Type*) {α β : Type*} [CommRing R] [LinearOrder α] [Fintype α] [DecidableEq β]
  [Fintype β] (M : α → β)

/-- The differential `d ⊗ 1 + 1 ⊗ d` of `A(Z) ⊗ A(-Z)`. -/
local notation "𝒟" => ungradedTensorDifferential (matchedDifferential R M)
  (matchedDifferential R (M ∘ ofDual))

/-- The structure equation of the identity type `DD` bimodule. -/
private theorem identity_structure [CharP R 2] :
    (Matrix.of fun s t ↦ complementIdem R M s * chordSum R M * complementIdem R M t).map 𝒟 +
      (Matrix.of fun s t ↦ complementIdem R M s * chordSum R M * complementIdem R M t) *
        (Matrix.of fun s t ↦ complementIdem R M s * chordSum R M * complementIdem R M t) =
      0 := by
  have hD := ungradedTensorDifferential_mul
    (isUngradedDGAlgebra_matchedDifferential (R := R) (M := M)).map_mul
    (isUngradedDGAlgebra_matchedDifferential (R := R) (M := M ∘ ofDual)).map_mul
  ext s u
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.zero_apply,
    Matrix.of_apply]
  have hsum : ∑ t, complementIdem R M s * chordSum R M * complementIdem R M t *
      (complementIdem R M t * chordSum R M * complementIdem R M u) =
      complementIdem R M s * chordSum R M * chordSum R M * complementIdem R M u := by
    simp_rw [← mul_assoc, mul_assoc _ (complementIdem R M _) (complementIdem R M _),
      complementIdem_mul_self, ← sum_mul,
      sum_complementIdem_mul_chordSum_mul_complementIdem]
  rw [hsum, hD, hD, ungradedTensorDifferential_complementIdem,
    ungradedTensorDifferential_complementIdem, zero_mul, zero_add, mul_zero, add_zero,
    mul_assoc (complementIdem R M s) (chordSum R M) (chordSum R M), ← add_mul,
    ← mul_add,
    complementIdem_mul_ungradedTensorDifferential_chordSum_add_chordSum_mul_chordSum_eq_zero,
    zero_mul]

/-- **The identity type `DD` bimodule** of `M`, over `A(Z)` and `A(-Z)`: it is `CFDD(𝕀_Z)` when `M`
is the matching of a pointed matched circle `Z`, each pair in `β` matched to exactly two points.
Its generators are the sets `s` of pairs, lying over the idempotents `I(s) ⊗ I(sᶜ)`, and its
coefficient from `s` to `t` is the corner `(I(s) ⊗ I(sᶜ)) (∑_ξ a(ξ) ⊗ a(-ξ)) (I(t) ⊗ I(tᶜ))` of
the chord sum. -/
def identityTypeDD [CharP R 2] :
    TypeDDStructure (matchedDifferential R M) (matchedDifferential R (M ∘ ofDual))
      (matchedSubalgebraIdem R M) (matchedSubalgebraIdem R (M ∘ ofDual)) (Finset β) where
  idem s := (s, sᶜ)
  coeff := Matrix.of fun s t ↦ complementIdem R M s * chordSum R M * complementIdem R M t
  idem_mul_coeff s t := by
    rw [Matrix.of_apply, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _ * _) (complementIdem_mul_self R M s)
  coeff_mul_idem s t := by
    rw [Matrix.of_apply, mul_assoc]
    exact congrArg (_ * ·) (complementIdem_mul_self R M t)
  map_coeff_add_coeff_mul_coeff := identity_structure R M

/-- The generator `s` of the identity type `DD` bimodule lies over `I(s) ⊗ I(sᶜ)`. -/
@[simp]
theorem identityTypeDD_idem [CharP R 2] (s : Finset β) : (identityTypeDD R M).idem s = (s, sᶜ) :=
  (rfl)

/-- **The coefficients of the identity type `DD` bimodule** are the corners
`(I(s) ⊗ I(sᶜ)) (∑_ξ a(ξ) ⊗ a(-ξ)) (I(t) ⊗ I(tᶜ))` of the chord sum. -/
@[simp]
theorem identityTypeDD_coeff [CharP R 2] (s t : Finset β) :
    (identityTypeDD R M).coeff s t =
      complementIdem R M s * chordSum R M * complementIdem R M t :=
  (rfl)

end Ring

end StrandsAlgebra

end TauCeti
