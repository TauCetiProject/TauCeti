/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.GradedCoalgHom

/-!
# Coderivations along coalgebra morphisms with prescribed Taylor components

Let `P, Q : Tᶜ(M) ⟶ Tᶜ(N)` be coalgebra morphisms of reduced tensor coalgebras.  A
*coderivation along* `P` and `Q` is a linear map `D : Tᶜ(M) ⟶ Tᶜ(N)` with
`Δ ∘ D = (D ⊗ Q) ∘ Δ + (P ⊗ D) ∘ Δ`.  Such a map is determined by its letter component, in the
graded form `TauCeti.ReducedTensorWords.IsGradedCoderivationAlong.eq_of_letter_comp_eq` of this
rule, of which the untwisted one is the case of an even twist parameter.  This file proves
the converse: *every* linear map `h : Tᶜ(M) ⟶ N` is the letter component of a coderivation along
`P` and `Q`, namely its Taylor expansion `TauCeti.ReducedTensorWords.coderivAlong P Q h`.  It
sends a word to the sum, over all ways of cutting it into consecutive nonempty blocks, of the words
in which one block `B` is replaced by the letter `h(B)`, the blocks before it by the letters of
`P`, and the blocks after it by the letters of `Q`.  It is built recursively by splitting off the
first block, which is either collapsed by `h`, and then followed by the value of `Q` on the rest, or
collapsed by the letter component of `P`, and then followed by the expansion of the rest:

`D (x₁ ⋯ xₙ) = h(x₁ ⋯ xₙ) + ∑_{0 < d < n} (h(x₁ ⋯ x_d) · Q(x_{d+1} ⋯ xₙ)
  + π P(x₁ ⋯ x_d) · D(x_{d+1} ⋯ xₙ))`,

where `π` is the projection onto single letters and `·` prepends a letter to a word.  The
co-Leibniz rule is an induction on the length of the word, as for the Taylor expansion `coalgHom`
of a coalgebra morphism.

For graded modules, the twisted co-Leibniz rule
`TauCeti.ReducedTensorWords.IsGradedCoderivationAlong` with twist parameter `q` is the untwisted
one for the pair `P = F ∘ τ`, `Q = F'`, where `τ` is the letterwise Koszul twist; the
corresponding expansion is `TauCeti.ReducedTensorWords.gradedCoderivAlong`.  It has degree `p`
when the letter component has degree `p` and the two coalgebra morphisms have degree zero.
Together with the uniqueness statement this identifies the coderivations along `F` and `F'` with
their letter components.  For the bar maps of two `A∞` morphisms, these coderivations are the
homotopies and transformations between them, which can therefore be built from their Taylor
components.

## Main definitions

* `TauCeti.ReducedTensorWords.coderivAlong`: the coderivation along two coalgebra morphisms with
  prescribed letter component.
* `TauCeti.ReducedTensorWords.gradedCoderivAlong`: the graded coderivation along two coalgebra
  morphisms with prescribed letter component, for a twist parameter.

## Main results

* `TauCeti.ReducedTensorWords.coderivAlong_subword`: the recursive evaluation rule.
* `TauCeti.ReducedTensorWords.letter_comp_coderivAlong` and
  `TauCeti.ReducedTensorWords.deconcatenation_comp_coderivAlong`: `coderivAlong P Q h` has letter
  component `h` and is a coderivation along `P` and `Q`.
* `TauCeti.ReducedTensorWords.coderivAlong_id`: along the identity it is the coderivation
  `TauCeti.ReducedTensorWords.coderiv`.
* `TauCeti.ReducedTensorWords.isHomogeneous_coderivAlong`: it has the degree of `h` when `P` and
  `Q` have degree zero.
* `TauCeti.ReducedTensorWords.isGradedCoderivationAlong_gradedCoderivAlong`,
  `TauCeti.ReducedTensorWords.letter_comp_gradedCoderivAlong` and
  `TauCeti.ReducedTensorWords.IsGradedCoderivationAlong.eq_gradedCoderivAlong`: graded
  coderivations along two coalgebra morphisms are exactly the expansions of their letter
  components.

## References

* V. Lyubashenko, *Category of A-infinity-categories*, Homology, Homotopy and Applications 5
  (2003), Section 1, for coderivations along a pair of coalgebra morphisms and their components.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.7.
-/

public section

open scoped BigOperators DirectSum TensorProduct

universe uR uM uN

namespace TauCeti

namespace ReducedTensorWords

section Ungraded

variable (R : Type uR) {M : Type uM} {N : Type uN} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The length-`n` component of `coderivAlong P Q h`: either the whole word is collapsed to the
letter `h(x₁ ⋯ xₙ)`, or a nonempty first block of `d` letters is split off and either collapsed by
`h` and followed by `Q` of the rest, or collapsed by the letter component of `P` and followed by
the expansion of the rest. -/
private noncomputable def coderivAlongComponent
    (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    (n : ℕ) → TensorPower R n M →ₗ[R] ReducedTensorWords R N
  | n =>
    (if hn : 0 < n then ofLetter R N ∘ₗ h ∘ₗ of R M ⟨n, hn⟩ else 0) +
      ∑ d : Fin n, if hd : 0 < d.val then
        (TensorProduct.lift ((prepend R N).compl₁₂ (h ∘ₗ of R M ⟨d.val, hd⟩)
            (Q ∘ₗ of R M ⟨n - d.val, Nat.sub_pos_of_lt d.isLt⟩)) +
          TensorProduct.lift ((prepend R N).compl₁₂ (letter R N ∘ₗ P ∘ₗ of R M ⟨d.val, hd⟩)
            (coderivAlongComponent P Q h (n - d.val)))) ∘ₗ
          TensorPower.splitAt R M n d.val d.isLt.le
        else 0
termination_by n => n
decreasing_by have := d.isLt; omega

/-- The coderivation along `P` and `Q` with letter component `h`: it sends a word to the sum, over
all ways of cutting it into consecutive nonempty blocks, of the words in which one block `B` is
replaced by the letter `h(B)`, the blocks before it by the letters of `P`, and the blocks after it
by the letters of `Q`.  For coalgebra morphisms `P` and `Q` it is a coderivation along them
(`TauCeti.ReducedTensorWords.deconcatenation_comp_coderivAlong`). -/
noncomputable def coderivAlong (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N :=
  DirectSum.toModule R {n : ℕ // 0 < n} _ fun n ↦ coderivAlongComponent R P Q h n.val

variable {R}

/-- The recursive evaluation rule of `coderivAlong P Q h` on a pure tensor word. -/
private theorem coderivAlong_of_tprod (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    coderivAlong R P Q h (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)) =
      ofLetter R N (h (subword R x 0 n)) +
        ∑ d ∈ Finset.range n,
          (prepend R N (h (subword R x 0 d)) (Q (subword R x d (n - d))) +
            prepend R N (letter R N (P (subword R x 0 d)))
              (coderivAlong R P Q h (subword R x d (n - d)))) := by
  rw [coderivAlong, toModule_of, coderivAlongComponent]
  dsimp only
  rw [dite_eq_left hn, ← of_tprod_eq_subword R hn x]
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply]
  congr 1
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d.val with hd | hd
  · rw [dite_eq_right (by omega), hd]
    simp only [subword_length_zero, map_zero, LinearMap.zero_apply, add_zero]
  · have _ := d.isLt
    rw [dite_eq_left hd, subword_eq_of_tprod R x hd (by omega),
      subword_eq_of_tprod R x (a := d.val) (b := n - d.val) (by omega) (by omega), toModule_of]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      TensorPower.splitAt_tprod, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
    have hl : (PiTensorProduct.tprod R fun i : Fin d.val ↦ x (Fin.castLE d.isLt.le i)) =
        PiTensorProduct.tprod R fun j : Fin d.val ↦ x ⟨0 + j.val, by omega⟩ :=
      congrArg _ (funext fun j ↦ congrArg x (Fin.ext (by simp)))
    rw [hl]

/-- The recursive evaluation rule of `coderivAlong P Q h` on a block of a tensor word: either the
whole block is collapsed to the letter `h(B)`, or a nonempty first block of `d` letters is split
off, and either collapsed by `h` and followed by `Q` of the rest, or collapsed by the letter
component of `P` and followed by the expansion of the rest.  The summand `d = 0` vanishes. -/
theorem coderivAlong_subword (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    coderivAlong R P Q h (subword R x a b) =
      ofLetter R N (h (subword R x a b)) +
        ∑ d ∈ Finset.range b,
          (prepend R N (h (subword R x a d)) (Q (subword R x (a + d) (b - d))) +
            prepend R N (letter R N (P (subword R x a d)))
              (coderivAlong R P Q h (subword R x (a + d) (b - d)))) := by
  by_cases hab : 0 < b ∧ a + b ≤ n
  · obtain ⟨hb, hab⟩ := hab
    have hy : ∀ c d : ℕ, c + d ≤ b → subword R (fun j : Fin b ↦ x ⟨a + j.val, by omega⟩) c d =
        subword R x (a + c) d := fun c d hcd ↦
      subword_congr R _ x hcd (by omega) fun j hj ↦ congrArg x (Fin.ext (by simp only; omega))
    have hx := congrArg (coderivAlong R P Q h) (subword_eq_of_tprod R x hb hab)
    rw [hx, coderivAlong_of_tprod P Q h hb, hy 0 b (by omega), Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rw [hy 0 d (by omega), hy d (b - d) (by omega), Nat.add_zero]
  · have hzero : subword R x a b = 0 := by
      rcases not_and_or.1 hab with hb | hab
      · rw [show b = 0 by omega, subword_length_zero]
      · exact subword_eq_zero_of_lt_add R x (by omega)
    rw [hzero, map_zero, map_zero, map_zero, zero_add]
    refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    rw [Finset.mem_range] at hd
    rcases not_and_or.1 hab with hb | hab
    · omega
    · rw [subword_eq_zero_of_lt_add R x (a := a + d) (by omega), map_zero, map_zero, map_zero,
        map_zero, zero_add]

/-- The letter component of `coderivAlong P Q h` is `h`: every other word it produces has length
at least two. -/
@[simp]
theorem letter_comp_coderivAlong (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) : letter R N ∘ₗ coderivAlong R P Q h = h := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, of_tprod_eq_subword R n.property, coderivAlong_subword, map_add,
    map_sum, letter_ofLetter]
  simp only [map_add, letter_prepend, add_zero, Finset.sum_const_zero]

/-- On a single letter, `coderivAlong P Q h` is the letter given by `h`. -/
@[simp]
theorem coderivAlong_ofLetter (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (a : M) :
    coderivAlong R P Q h (ofLetter R M a) = ofLetter R N (h (ofLetter R M a)) := by
  have e := coderivAlong_subword P Q h (fun _ : Fin 1 ↦ a) 0 1
  simp only [subword_one R M _ Nat.one_pos, Finset.sum_range_one, subword_length_zero, map_zero,
    LinearMap.zero_apply, add_zero] at e
  exact e

/-- Cutting the image of the rest of a block, after its first `d` letters, under two maps, and
prefixing a letter depending on `d`: summed over `d`, and reindexed by the end `e` of the left half
of the cut. -/
private theorem sum_rTensor_prepend_map_deconcatenation_subword (u : ℕ → N)
    (F₁ F₂ : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) {n : ℕ} (x : Fin n → M)
    (a b : ℕ) :
    ∑ d ∈ Finset.range b, LinearMap.rTensor (ReducedTensorWords R N) (prepend R N (u d))
        (TensorProduct.map F₁ F₂ (deconcatenation R M (subword R x (a + d) (b - d)))) =
      ∑ e ∈ Finset.range b, ∑ d ∈ Finset.range e,
        prepend R N (u d) (F₁ (subword R x (a + d) (e - d))) ⊗ₜ[R]
          F₂ (subword R x (a + e) (b - e)) := by
  simp only [map_deconcatenation_subword, map_sum, LinearMap.rTensor_tmul]
  rw [← Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.mem_range] at he
  -- The summand `d = e` cuts off an empty block, and vanishes.
  rw [Finset.sum_range_succ, Nat.sub_self, subword_length_zero, map_zero, map_zero,
    TensorProduct.zero_tmul, add_zero]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  rw [show a + d + (e - d) = a + e by omega, show b - d - (e - d) = b - e by omega]

/-- The cuts of a block with the left half expanded by `coderivAlong P Q h` and the right half
mapped by `Q`, grouped by the block collapsed by `h` and the cut position. -/
private theorem map_coderivAlong_deconcatenation_subword
    (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) {n : ℕ} (x : Fin n → M) (a b : ℕ) :
    TensorProduct.map (coderivAlong R P Q h) Q (deconcatenation R M (subword R x a b)) =
      ∑ e ∈ Finset.range b,
          ofLetter R N (h (subword R x a e)) ⊗ₜ[R] Q (subword R x (a + e) (b - e)) +
        (∑ e ∈ Finset.range b, ∑ d ∈ Finset.range e,
            prepend R N (h (subword R x a d)) (Q (subword R x (a + d) (e - d))) ⊗ₜ[R]
              Q (subword R x (a + e) (b - e)) +
          ∑ e ∈ Finset.range b, ∑ d ∈ Finset.range e,
            prepend R N (letter R N (P (subword R x a d)))
                (coderivAlong R P Q h (subword R x (a + d) (e - d))) ⊗ₜ[R]
              Q (subword R x (a + e) (b - e))) := by
  rw [map_deconcatenation_subword, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coderivAlong_subword, TensorProduct.add_tmul, TensorProduct.sum_tmul]
  simp only [TensorProduct.add_tmul, Finset.sum_add_distrib]

/-- The cuts of a block with the left half mapped by a coalgebra morphism `P`, grouped by the
first block of the Taylor expansion of `P` and the cut position. -/
private theorem IsCoalgHom.map_deconcatenation_subword
    {P : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N} (hP : IsCoalgHom R P)
    (V : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) {n : ℕ} (x : Fin n → M)
    (a b : ℕ) :
    TensorProduct.map P V (deconcatenation R M (subword R x a b)) =
      ∑ e ∈ Finset.range b,
          ofLetter R N (letter R N (P (subword R x a e))) ⊗ₜ[R] V (subword R x (a + e) (b - e)) +
        ∑ e ∈ Finset.range b, ∑ d ∈ Finset.range e,
          prepend R N (letter R N (P (subword R x a d))) (P (subword R x (a + d) (e - d)))
            ⊗ₜ[R] V (subword R x (a + e) (b - e)) := by
  rw [ReducedTensorWords.map_deconcatenation_subword, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  -- Expand `P` on the left half only, by the recursion of its Taylor expansion.
  have e' := coalgHom_subword (letter R N ∘ₗ P) x a e
  rw [← hP.eq_coalgHom] at e'
  conv_lhs => rw [e']
  simp only [LinearMap.comp_apply, TensorProduct.add_tmul, TensorProduct.sum_tmul]

/-- **The Taylor expansion along two coalgebra morphisms is a coderivation along them**:
`Δ ∘ D = (D ⊗ Q) ∘ Δ + (P ⊗ D) ∘ Δ` for `D = coderivAlong P Q h`. -/
theorem deconcatenation_comp_coderivAlong
    {P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N} (hP : IsCoalgHom R P)
    (hQ : IsCoalgHom R Q) (h : ReducedTensorWords R M →ₗ[R] N) :
    deconcatenation R N ∘ₗ coderivAlong R P Q h =
      TensorProduct.map (coderivAlong R P Q h) Q ∘ₗ deconcatenation R M +
        TensorProduct.map P (coderivAlong R P Q h) ∘ₗ deconcatenation R M := by
  set D := coderivAlong R P Q h with hD
  -- By induction on the length `b` of a block.  Cutting a word of `D (B)` either separates its
  -- first letter, or cuts the value of `Q` or of `D` on the rest of the block; the latter is
  -- handled by the induction hypothesis.  Both sides are then the same five sums, indexed by the
  -- first block and the end of the left half of the cut.
  have key : ∀ {n : ℕ} (x : Fin n → M) (b a : ℕ),
      deconcatenation R N (D (subword R x a b)) =
        TensorProduct.map D Q (deconcatenation R M (subword R x a b)) +
          TensorProduct.map P D (deconcatenation R M (subword R x a b)) := by
    intro n x b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a
      have hDd : ∀ d ∈ Finset.range b,
          LinearMap.rTensor (ReducedTensorWords R N)
              (prepend R N (letter R N (P (subword R x a d))))
              (deconcatenation R N (D (subword R x (a + d) (b - d)))) =
            LinearMap.rTensor (ReducedTensorWords R N)
              (prepend R N (letter R N (P (subword R x a d))))
              (TensorProduct.map D Q (deconcatenation R M (subword R x (a + d) (b - d))) +
                TensorProduct.map P D (deconcatenation R M (subword R x (a + d) (b - d)))) := by
        intro d hd
        rw [Finset.mem_range] at hd
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · simp only [subword_length_zero, map_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
        · rw [ih (b - d) (by omega)]
      rw [hD, map_coderivAlong_deconcatenation_subword, hP.map_deconcatenation_subword,
        coderivAlong_subword, map_add, deconcatenation_ofLetter, zero_add, map_sum, ← hD]
      simp only [map_add, deconcatenation_prepend, Finset.sum_add_distrib,
        hQ.deconcatenation_apply]
      rw [Finset.sum_congr rfl hDd]
      simp only [map_add, Finset.sum_add_distrib, sum_rTensor_prepend_map_deconcatenation_subword]
      abel
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    of_tprod_eq_subword R n.property]
  exact key x n.val 0

/-- Along the identity on both sides, the Taylor expansion is the coderivation `coderiv`. -/
theorem coderivAlong_id (h : ReducedTensorWords R M →ₗ[R] M) :
    coderivAlong R LinearMap.id LinearMap.id h = coderiv R h := by
  refine eq_of_letter_comp_eq (deconcatenation_comp_coderivAlong (isCoalgHom_id M)
    (isCoalgHom_id M) h) ?_ (by rw [letter_comp_coderivAlong, letter_comp_coderiv])
  rw [← LinearMap.add_comp]
  exact isCoderivation_iff.1 (isCoderivation_coderiv R h)

end Ungraded

section Graded

variable {R : Type uR} {M : Type uM} {N : Type uN} [CommRing R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}

/-- **The Taylor expansion along two coalgebra morphisms has the degree of its letter
component**, when the two morphisms have degree zero: each of its words collapses one block by
`h` and the other blocks by components of degree zero. -/
theorem isHomogeneous_coderivAlong {P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hP : LinearMap.IsHomogeneous P (gradedPiece G) (gradedPiece H) 0)
    (hQ : LinearMap.IsHomogeneous Q (gradedPiece G) (gradedPiece H) 0)
    {h : ReducedTensorWords R M →ₗ[R] N} {p : ℤ}
    (hh : LinearMap.IsHomogeneous h (gradedPiece G) H.piece p) :
    LinearMap.IsHomogeneous (coderivAlong R P Q h) (gradedPiece G) (gradedPiece H) p := by
  have hp : LinearMap.IsHomogeneous (letter R N ∘ₗ P) (gradedPiece G) H.piece 0 := by
    simpa only [add_zero] using (isHomogeneous_letter H).comp hP
  rw [LinearMap.isHomogeneous_def]
  intro D z hz
  refine gradedPiece_induction
    (motive := fun w ↦ coderivAlong R P Q h w ∈ gradedPiece H (D + p)) hz ?_ ?_ ?_
  · intro n hn 𝒟 x hx hD
    -- Extend the degrees to absolute positions, and induct on the length of a block.
    set g : ℕ → ℤ := fun k ↦ if hk : k < n then 𝒟 ⟨k, hk⟩ else 0 with hg
    have hxg : ∀ i : Fin n, x i ∈ G.piece (g i) := fun i ↦ by simpa [hg] using hx i
    have key : ∀ b a : ℕ, a + b ≤ n →
        coderivAlong R P Q h (subword R x a b) ∈
          gradedPiece H ((∑ j ∈ Finset.range b, g (a + j)) + p) := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro a hab
        rw [coderivAlong_subword]
        refine add_mem (ofLetter_mem_gradedPiece H
          (hh.map_mem (subword_mem_gradedPiece x g hxg a b))) (Submodule.sum_mem _ fun d hd ↦ ?_)
        rw [Finset.mem_range] at hd
        have hsum : (∑ j ∈ Finset.range b, g (a + j)) + p =
            (∑ j ∈ Finset.range d, g (a + j)) +
              ((∑ j ∈ Finset.range (b - d), g (a + d + j)) + p) := by
          rw [← Nat.add_sub_cancel' hd.le, Finset.sum_range_add, Nat.add_sub_cancel_left]
          simp only [Nat.add_assoc]
          ring
        refine add_mem ?_ ?_
        · have hmem := prepend_mem_gradedPiece
            (hh.map_mem (subword_mem_gradedPiece x g hxg a d))
            (hQ.map_mem (subword_mem_gradedPiece x g hxg (a + d) (b - d)))
          rw [hsum, ← add_assoc]
          rwa [add_zero, add_right_comm] at hmem
        · rcases Nat.eq_zero_or_pos d with rfl | hd0
          · rw [subword_length_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply]
            exact zero_mem _
          · have hmem := prepend_mem_gradedPiece
              (hp.map_mem (subword_mem_gradedPiece x g hxg a d))
              (ih (b - d) (by omega) (a + d) (by omega))
            rw [hsum]
            rwa [add_zero] at hmem
    have hsum : ∑ j ∈ Finset.range n, g (0 + j) = D := by
      rw [← hD, ← Fin.sum_univ_eq_sum_range (fun j ↦ g (0 + j)) n]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hg]
    rw [of_tprod_eq_subword R hn, ← hsum]
    exact key n 0 (by omega)
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

variable (G) in
/-- The graded coderivation along `F` and `F'` with twist parameter `q` and letter component `h`:
the Taylor expansion of `h` along `F ∘ τ` and `F'`, for `τ` the letterwise Koszul twist of
parameter `q` of `Tᶜ(M)`.  For coalgebra morphisms `F` and `F'` it satisfies the co-Leibniz rule
`TauCeti.ReducedTensorWords.IsGradedCoderivationAlong G q F F'`, and every map satisfying it is of
this form. -/
noncomputable def gradedCoderivAlong (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N :=
  coderivAlong R (F ∘ₗ ReducedTensorWords.map (R := R) (G.koszulTwist q)) F' h

theorem gradedCoderivAlong_def (q : ℤ) (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    gradedCoderivAlong G q F F' h =
      coderivAlong R (F ∘ₗ ReducedTensorWords.map (R := R) (G.koszulTwist q)) F' h :=
  (rfl)

/-- **Coderivations along two coalgebra morphisms with prescribed letter component**: for coalgebra
morphisms `F` and `F'`, the expansion `gradedCoderivAlong G q F F' h` is a graded coderivation
along `F` and `F'` with twist parameter `q`. -/
theorem isGradedCoderivationAlong_gradedCoderivAlong {q : ℤ}
    {F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N} (hF : IsCoalgHom R F)
    (hF' : IsCoalgHom R F') (h : ReducedTensorWords R M →ₗ[R] N) :
    IsGradedCoderivationAlong G q F F' (gradedCoderivAlong G q F F' h) := by
  rw [isGradedCoderivationAlong_iff, gradedCoderivAlong_def,
    deconcatenation_comp_coderivAlong (hF.comp (isCoalgHom_map _)) hF', ← LinearMap.comp_assoc,
    LinearMap.map_comp_rTensor]

/-- The letter component of `gradedCoderivAlong G q F F' h` is `h`. -/
@[simp]
theorem letter_comp_gradedCoderivAlong (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    letter R N ∘ₗ gradedCoderivAlong G q F F' h = h :=
  letter_comp_coderivAlong _ _ h

/-- On a single letter, `gradedCoderivAlong G q F F' h` is the letter given by `h`. -/
@[simp]
theorem gradedCoderivAlong_ofLetter (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (a : M) :
    gradedCoderivAlong G q F F' h (ofLetter R M a) = ofLetter R N (h (ofLetter R M a)) :=
  coderivAlong_ofLetter _ _ h a

/-- **A coderivation along two coalgebra morphisms is the expansion of its letter component.** -/
theorem IsGradedCoderivationAlong.eq_gradedCoderivAlong {q : ℤ}
    {F F' D : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hD : IsGradedCoderivationAlong G q F F' D) (hF : IsCoalgHom R F) (hF' : IsCoalgHom R F') :
    D = gradedCoderivAlong G q F F' (letter R N ∘ₗ D) :=
  hD.eq_of_letter_comp_eq (isGradedCoderivationAlong_gradedCoderivAlong hF hF' _)
    (letter_comp_gradedCoderivAlong q F F' _).symm

/-- The graded coderivation along two coalgebra morphisms of degree zero with letter component of
degree `p` has degree `p`. -/
theorem isHomogeneous_gradedCoderivAlong {q p : ℤ}
    {F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hF : LinearMap.IsHomogeneous F (gradedPiece G) (gradedPiece H) 0)
    (hF' : LinearMap.IsHomogeneous F' (gradedPiece G) (gradedPiece H) 0)
    {h : ReducedTensorWords R M →ₗ[R] N}
    (hh : LinearMap.IsHomogeneous h (gradedPiece G) H.piece p) :
    LinearMap.IsHomogeneous (gradedCoderivAlong G q F F' h) (gradedPiece G) (gradedPiece H) p := by
  refine isHomogeneous_coderivAlong ?_ hF' hh
  simpa only [add_zero] using hF.comp (isHomogeneous_map G G (G.isHomogeneous_koszulTwist q))

end Graded

end ReducedTensorWords

end TauCeti
