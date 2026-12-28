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
`P` and `Q`, namely its Taylor expansion `TauCeti.ReducedTensorWords.coderivAlong P Q h`.  It is
defined for arbitrary linear maps `P` and `Q`, recursively by splitting off the first block, which
is either collapsed by `h`, and then followed by the value of `Q` on the rest, or collapsed by the
letter component of `P`, and then followed by the expansion of the rest:

`D (x₁ ⋯ xₙ) = h(x₁ ⋯ xₙ) + ∑_{0 < d < n} (h(x₁ ⋯ x_d) · Q(x_{d+1} ⋯ xₙ)
  + π P(x₁ ⋯ x_d) · D(x_{d+1} ⋯ xₙ))`,

where `π` is the projection onto single letters and `·` prepends a letter to a word.  When `Q` is
a coalgebra morphism, expanding `Q` by its own Taylor components shows that this sends a word to
the sum, over all ways of cutting it into consecutive nonempty blocks, of the words in which one
block `B` is replaced by the letter `h(B)`, the blocks before it by the letters of `P`, and the
blocks after it by the letters of `Q`.  For coalgebra morphisms `P` and `Q`, the co-Leibniz rule
is an induction on the length of the word, as for the Taylor expansion `coalgHom` of a coalgebra
morphism.

For graded modules, the twisted co-Leibniz rule
`TauCeti.ReducedTensorWords.IsGradedCoderivationAlong` with twist parameter `q` is the untwisted
one for the pair `P = F ∘ τ`, `Q = F'`, where `τ` is the letterwise Koszul twist; the
corresponding expansion is `TauCeti.ReducedTensorWords.gradedCoderivAlong`.  It has degree `p`
when the letter component has degree `p` and the two coalgebra morphisms have degree zero.
Together with the uniqueness statement this identifies the coderivations along `F` and `F'` with
their letter components.  For the bar maps of two `A∞` morphisms, the reduced transformations
between them are exactly these coderivations, so they can be built from arbitrary Taylor
components; the homotopies between them are the coderivations of degree `-1` whose Taylor
components moreover satisfy the suspended component equation of a homotopy.

## Main definitions

* `TauCeti.ReducedTensorWords.coderivAlong`: the coderivation along two coalgebra morphisms with
  prescribed letter component.
* `TauCeti.ReducedTensorWords.gradedCoderivAlong`: the graded coderivation along two coalgebra
  morphisms with prescribed letter component, for a twist parameter.

## Main results

* `TauCeti.ReducedTensorWords.coderivAlong_subword`: the recursive evaluation rule.
* `TauCeti.ReducedTensorWords.letter_comp_coderivAlong` and
  `TauCeti.ReducedTensorWords.deconcatenation_comp_coderivAlong`: `coderivAlong P Q h` has letter
  component `h` and, for coalgebra morphisms `P` and `Q`, is a coderivation along them.
* `TauCeti.ReducedTensorWords.coderivAlong_add` and `TauCeti.ReducedTensorWords.coderivAlong_smul`:
  it is linear in `h`, for arbitrary linear maps `P` and `Q`.
* `TauCeti.ReducedTensorWords.coderivAlong_id`: along the identity it is the coderivation
  `TauCeti.ReducedTensorWords.coderiv`.
* `TauCeti.ReducedTensorWords.isHomogeneous_coderivAlong`: it has the degree of `h` when `P` and
  `Q` have degree zero.
* `TauCeti.ReducedTensorWords.isGradedCoderivationAlong_gradedCoderivAlong`,
  `TauCeti.ReducedTensorWords.letter_comp_gradedCoderivAlong` and
  `TauCeti.ReducedTensorWords.IsGradedCoderivationAlong.eq_gradedCoderivAlong`: graded
  coderivations along two coalgebra morphisms are exactly the expansions of their letter
  components.
* `TauCeti.ReducedTensorWords.gradedCoderivAlong_id`: along the identity it is the graded
  coderivation `TauCeti.ReducedTensorWords.gradedCoderiv`.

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

/-- The Taylor expansion of `h` along `P` and `Q`, defined for arbitrary linear maps by the
recursion `TauCeti.ReducedTensorWords.coderivAlong_subword`: a word is either collapsed to the
letter `h(B)`, or its nonempty first block is collapsed by `h` and followed by `Q` of the rest, or
collapsed by the letter component of `P` and followed by the expansion of the rest.  When `Q` is a
coalgebra morphism, this sends a word to the sum, over all ways of cutting it into consecutive
nonempty blocks, of the words in which one block `B` is replaced by the letter `h(B)`, the blocks
before it by the letters of `P`, and the blocks after it by the letters of `Q`.  For coalgebra
morphisms `P` and `Q` it is the coderivation along them with letter component `h`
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
    congr 1
    · congr 3
      exact of_tprod_congr R M hd rfl fun j ↦ congrArg x (Fin.ext (by simp))
    · congr 4
      exact of_tprod_congr R M hd rfl fun j ↦ congrArg x (Fin.ext (by simp))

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
  have e := map_subword_eq_of_map_subword_zero R (coderivAlong R P Q h) (fun b S ↦
      ofLetter R N (h (S 0 b)) +
        ∑ d ∈ Finset.range b, (prepend R N (h (S 0 d)) (Q (S d (b - d))) +
          prepend R N (letter R N (P (S 0 d))) (coderivAlong R P Q h (S d (b - d)))))
    (fun b S S' hS ↦ ?_) (fun b S hS ↦ ?_) (fun x hn ↦ ?_) x a b
  · simpa only [Nat.add_zero] using e
  · rw [hS 0 b (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rw [hS 0 d (by omega), hS d (b - d) (by omega)]
  · rw [show S 0 b = 0 from b.sub_zero ▸ hS 0 b.zero_le, map_zero, map_zero, zero_add]
    exact Finset.sum_eq_zero fun d hd ↦ by
      rw [hS d (Finset.mem_range.1 hd).le, map_zero, map_zero, map_zero, map_zero, zero_add]
  · rw [← coderivAlong_of_tprod P Q h hn, of_tprod_eq_subword R hn]

/-- The letter component of `coderivAlong P Q h` is `h`: every other word it produces has length
at least two. -/
@[simp]
theorem letter_comp_coderivAlong (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) : letter R N ∘ₗ coderivAlong R P Q h = h := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [LinearMap.comp_apply, of_tprod_eq_subword R n.property, coderivAlong_subword, map_add,
    map_sum, letter_ofLetter]
  simp only [map_add, letter_prepend, add_zero, Finset.sum_const_zero]

/-- The single-letter component of `coderivAlong P Q h y` is `h y`. -/
@[simp]
theorem letter_coderivAlong_apply (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (y : ReducedTensorWords R M) :
    letter R N (coderivAlong R P Q h y) = h y :=
  LinearMap.congr_fun (letter_comp_coderivAlong P Q h) y

/-- On a single letter, `coderivAlong P Q h` is the letter given by `h`. -/
@[simp]
theorem coderivAlong_ofLetter (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (a : M) :
    coderivAlong R P Q h (ofLetter R M a) = ofLetter R N (h (ofLetter R M a)) := by
  have e := coderivAlong_subword P Q h (fun _ : Fin 1 ↦ a) 0 1
  simp only [subword_one R M _ Nat.one_pos, Finset.sum_range_one, subword_length_zero, map_zero,
    LinearMap.zero_apply, add_zero] at e
  exact e

/-- A linear map satisfying the recursion `TauCeti.ReducedTensorWords.coderivAlong_subword` of
`coderivAlong P Q h` is `coderivAlong P Q h`. -/
private theorem eq_coderivAlong_of_subword
    {P Q D : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    {h : ReducedTensorWords R M →ₗ[R] N}
    (hD : ∀ {n : ℕ} (x : Fin n → M) (a b : ℕ), D (subword R x a b) =
      ofLetter R N (h (subword R x a b)) +
        ∑ d ∈ Finset.range b,
          (prepend R N (h (subword R x a d)) (Q (subword R x (a + d) (b - d))) +
            prepend R N (letter R N (P (subword R x a d))) (D (subword R x (a + d) (b - d))))) :
    D = coderivAlong R P Q h := by
  refine linearMap_ext R M fun n x ↦ ?_
  rw [of_tprod_eq_subword R n.property]
  -- By induction on the length of a block.
  suffices key : ∀ b a, D (subword R x a b) = coderivAlong R P Q h (subword R x a b) from key _ 0
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a
    rw [hD, coderivAlong_subword]
    refine congrArg _ (Finset.sum_congr rfl fun d hd ↦ ?_)
    rw [Finset.mem_range] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp only [subword_length_zero, map_zero, LinearMap.zero_apply]
    · rw [ih (b - d) (by omega)]

/-- The Taylor expansion along `P` and `Q` is additive in the letter component. -/
@[simp]
theorem coderivAlong_add (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h₁ h₂ : ReducedTensorWords R M →ₗ[R] N) :
    coderivAlong R P Q (h₁ + h₂) = coderivAlong R P Q h₁ + coderivAlong R P Q h₂ :=
  (eq_coderivAlong_of_subword fun x a b ↦ by
    rw [LinearMap.add_apply, coderivAlong_subword P Q h₁, coderivAlong_subword P Q h₂]
    simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
    abel).symm

/-- The Taylor expansion along `P` and `Q` is `R`-linear in the letter component. -/
@[simp]
theorem coderivAlong_smul (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) (c : R)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    coderivAlong R P Q (c • h) = c • coderivAlong R P Q h :=
  (eq_coderivAlong_of_subword fun x a b ↦ by
    rw [LinearMap.smul_apply, coderivAlong_subword P Q h]
    simp only [LinearMap.smul_apply, map_smul, smul_add, Finset.smul_sum]).symm

/-- The Taylor expansion along `P` and `Q` of the zero letter component is zero. -/
@[simp]
theorem coderivAlong_zero (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) :
    coderivAlong R P Q (0 : ReducedTensorWords R M →ₗ[R] N) = 0 := by
  simpa using coderivAlong_smul P Q (0 : R) 0

/-- The Taylor expansion along `P` and `Q` of a finite sum of letter components is the sum of
their Taylor expansions. -/
@[simp]
theorem coderivAlong_sum (P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    {ι : Type*} (s : Finset ι) (h : ι → ReducedTensorWords R M →ₗ[R] N) :
    coderivAlong R P Q (∑ i ∈ s, h i) = ∑ i ∈ s, coderivAlong R P Q (h i) :=
  map_sum (⟨⟨coderivAlong R P Q, coderivAlong_zero P Q⟩, coderivAlong_add P Q⟩ :
    (ReducedTensorWords R M →ₗ[R] N) →+ _) h s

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

/-- **The Taylor expansion along two linear maps of degree zero has the degree of its letter
component**: by the recursion `TauCeti.ReducedTensorWords.coderivAlong_subword`, each of its words
is `h(B)` followed by `Q` of the rest, or `π P(B)` followed by the expansion of the rest, where
`π P` and `Q` have degree zero. -/
theorem isHomogeneous_coderivAlong {P Q : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hP : LinearMap.IsHomogeneous P (gradedPiece G) (gradedPiece H) 0)
    (hQ : LinearMap.IsHomogeneous Q (gradedPiece G) (gradedPiece H) 0)
    {h : ReducedTensorWords R M →ₗ[R] N} {p : ℤ}
    (hh : LinearMap.IsHomogeneous h (gradedPiece G) H.piece p) :
    LinearMap.IsHomogeneous (coderivAlong R P Q h) (gradedPiece G) (gradedPiece H) p := by
  have hp : LinearMap.IsHomogeneous (letter R N ∘ₗ P) (gradedPiece G) H.piece 0 := by
    simpa only [add_zero] using (isHomogeneous_letter H).comp hP
  refine isHomogeneous_of_subword_mem fun {n} x g hxg b ↦ ?_
  -- By induction on the length of a block.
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

/-- The single-letter component of `gradedCoderivAlong G q F F' h y` is `h y`. -/
@[simp]
theorem letter_gradedCoderivAlong_apply (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (y : ReducedTensorWords R M) :
    letter R N (gradedCoderivAlong G q F F' h y) = h y :=
  letter_coderivAlong_apply _ _ h y

/-- On a single letter, `gradedCoderivAlong G q F F' h` is the letter given by `h`. -/
@[simp]
theorem gradedCoderivAlong_ofLetter (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h : ReducedTensorWords R M →ₗ[R] N) (a : M) :
    gradedCoderivAlong G q F F' h (ofLetter R M a) = ofLetter R N (h (ofLetter R M a)) :=
  coderivAlong_ofLetter _ _ h a

/-- The graded coderivation along `F` and `F'` is additive in the letter component. -/
@[simp]
theorem gradedCoderivAlong_add (q : ℤ) (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N)
    (h₁ h₂ : ReducedTensorWords R M →ₗ[R] N) :
    gradedCoderivAlong G q F F' (h₁ + h₂) =
      gradedCoderivAlong G q F F' h₁ + gradedCoderivAlong G q F F' h₂ :=
  coderivAlong_add _ _ h₁ h₂

/-- The graded coderivation along `F` and `F'` is `R`-linear in the letter component. -/
@[simp]
theorem gradedCoderivAlong_smul (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) (c : R)
    (h : ReducedTensorWords R M →ₗ[R] N) :
    gradedCoderivAlong G q F F' (c • h) = c • gradedCoderivAlong G q F F' h :=
  coderivAlong_smul _ _ c h

/-- The graded coderivation along `F` and `F'` with the zero letter component is zero. -/
@[simp]
theorem gradedCoderivAlong_zero (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) :
    gradedCoderivAlong G q F F' (0 : ReducedTensorWords R M →ₗ[R] N) = 0 :=
  coderivAlong_zero _ _

/-- The graded coderivation along `F` and `F'` with a finite sum of letter components is the sum
of the graded coderivations. -/
@[simp]
theorem gradedCoderivAlong_sum (q : ℤ)
    (F F' : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N) {ι : Type*} (s : Finset ι)
    (h : ι → ReducedTensorWords R M →ₗ[R] N) :
    gradedCoderivAlong G q F F' (∑ i ∈ s, h i) = ∑ i ∈ s, gradedCoderivAlong G q F F' (h i) :=
  coderivAlong_sum _ _ s h

/-- **A coderivation along two coalgebra morphisms is the expansion of its letter component.** -/
theorem IsGradedCoderivationAlong.eq_gradedCoderivAlong {q : ℤ}
    {F F' D : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N}
    (hD : IsGradedCoderivationAlong G q F F' D) (hF : IsCoalgHom R F) (hF' : IsCoalgHom R F') :
    D = gradedCoderivAlong G q F F' (letter R N ∘ₗ D) :=
  hD.eq_of_letter_comp_eq (isGradedCoderivationAlong_gradedCoderivAlong hF hF' _)
    (letter_comp_gradedCoderivAlong q F F' _).symm

/-- Along the identity on both sides, the graded Taylor expansion is the graded coderivation
`gradedCoderiv`. -/
theorem gradedCoderivAlong_id (q : ℤ) (h : ReducedTensorWords R M →ₗ[R] M) :
    gradedCoderivAlong G q LinearMap.id LinearMap.id h = gradedCoderiv G h q :=
  (isGradedCoderivationAlong_gradedCoderivAlong (isCoalgHom_id M) (isCoalgHom_id M) h)
    |>.eq_of_letter_comp_eq
      (isGradedCoderivationAlong_id_id_iff.2 (isGradedCoderivation_gradedCoderiv G h q))
      (by rw [letter_comp_gradedCoderivAlong, letter_comp_gradedCoderiv])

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
