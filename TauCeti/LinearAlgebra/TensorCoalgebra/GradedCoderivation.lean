/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Graded coderivations of the reduced tensor coalgebra

Let `M` carry an internal integer grading `G`, and let `T = ⨁_{n ≥ 1} M^{⊗ n}` be the reduced
tensor coalgebra of `TauCeti.ReducedTensorWords`.  The ungraded correspondence of
`TauCeti.ReducedTensorWords.coderivEquivTaylor` matches coderivations with their Taylor components,
but an operation of degree `q` assembles into a *`q`-twisted* coderivation: it satisfies the
co-Leibniz rule with a Koszul sign, cutting its value giving the cut halves with `b` applied to
one half, scaled by the sign `(-1)^(q * |w₁|)` when `b` is applied to the right half `w₂`.  This
file packages that signed correspondence. Homogeneity of degree `q` is separate, and is recorded
by `isHomogeneous_gradedCoderiv`.

The sign is not carried by hand.  The Koszul twist `TauCeti.InternalGrading.koszulTwist G q`
scales each homogeneous element of degree `e` by `(-1)^(q * e)`, and the letterwise extension
`ReducedTensorWords.map` lifts it to words.  Precomposing each Taylor summand with the twist of the
letters preceding its collapsed block produces exactly the signs
`(-1)^(q * (|x₀| + ⋯ + |x_{p - 1}|))` of the classical suspended formula (0-based positions; `p` is
the number of letters preceding the collapsed block), and the twisted co-Leibniz identity takes
the sign-free shape

`Δ ∘ b = (b ⊗ 1) ∘ Δ + (1 ⊗ b) ∘ (τ ⊗ 1) ∘ Δ`

in which `τ = ReducedTensorWords.map (InternalGrading.koszulTwist G q)` acts on the left half of
every cut.  For
`q = 0` this reduces term by term to the ungraded theory: the twist of parameter zero is the
identity, so a `0`-twisted graded coderivation is exactly an ungraded coderivation.  The predicate
`IsGradedCoderivation G q` is this `q`-twisted co-Leibniz condition; it does not include
homogeneity of `b`, and it depends only on the parity of `q`.  Homogeneity is recorded separately
by `isHomogeneous_gradedCoderiv` and `IsGradedCoderivation.isHomogeneous`.

## Main definitions

* `TauCeti.ReducedTensorWords.gradedCoderiv`: the graded Taylor expansion of a linear map `F` from
  words to letters, at twist parameter `q`.
* `TauCeti.ReducedTensorWords.IsGradedCoderivation`: the `q`-twisted co-Leibniz identity of an
  endomorphism of words.
* `TauCeti.ReducedTensorWords.gradedPiece`: the words whose letters have total degree `D`.
* `TauCeti.ReducedTensorWords.gradedCoderivations`: the submodule of `q`-twisted coderivations.

## Main results

* `TauCeti.ReducedTensorWords.isGradedCoderivation_gradedCoderiv`,
  `TauCeti.ReducedTensorWords.letter_comp_gradedCoderiv`: `gradedCoderiv G F q` is a `q`-twisted
  coderivation with letter component `F`.
* `TauCeti.ReducedTensorWords.IsGradedCoderivation.eq_of_letter_comp_eq`: a graded coderivation is
  determined by its letter component.
* `TauCeti.ReducedTensorWords.gradedCoderiv_comp_letter_of_tprod`: the coderivation extending a
  map of letters applies it to one letter at a time, twisting the letters before it.
* `TauCeti.ReducedTensorWords.iSup_gradedPiece_eq_top`: the total-degree pieces span the reduced
  tensor coalgebra.
* `TauCeti.ReducedTensorWords.prepend_mem_gradedPiece`,
  `TauCeti.ReducedTensorWords.subword_mem_gradedPiece`: prepending a homogeneous letter and taking
  a block of homogeneous letters have the expected total degrees.
* `TauCeti.ReducedTensorWords.isHomogeneous_map`: applying a degree-zero homogeneous map to every
  letter preserves the total degree of a word.
* `TauCeti.ReducedTensorWords.map_koszulTwist_apply_of_mem`: the letterwise twist has the expected
  scalar action on each total-degree piece.
* `LinearMap.IsHomogeneous.map_koszulTwist_comp`: a homogeneous linear map of reduced
  tensor words commutes with the letterwise twist up to the sign given by its degree.
* `TauCeti.ReducedTensorWords.IsGradedCoderivation.isCoderivation_comp_self`: a graded coderivation
  anticommuting with its letterwise Koszul twist has an ordinary coderivation as its square.
* `TauCeti.ReducedTensorWords.IsGradedCoderivation.comp_sub_smul_comp`: the graded commutator of
  homogeneous graded coderivations is a graded coderivation.
* `TauCeti.ReducedTensorWords.isHomogeneous_gradedCoderiv`: if `F` raises degrees by `r` then so
  does `gradedCoderiv G F q`, independently of the twist parameter.
* `TauCeti.ReducedTensorWords.gradedCoderivEquivTaylor`: the `q`-twisted coderivations form a
  submodule identified, through the letter components, with the maps from tensor words to letters.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.1 and 3.6.
-/
public section

open scoped BigOperators DirectSum TensorProduct

universe uR uM uN

namespace TauCeti



section GradedCoderiv

open ReducedTensorWords InternalGrading

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The endomorphism of length-`n` tensor words twisting the first `p` letters: precomposing the
ungraded Taylor summand at position `p` with it produces the graded, Koszul-signed summand. -/
private noncomputable def ReducedTensorWords.gradedTwistFirst (G : InternalGrading R M ℤ) (q : ℤ)
    (n p : ℕ) :
    TensorPower R n M →ₗ[R] TensorPower R n M :=
  PiTensorProduct.map (s := fun _ : Fin n => M) (t := fun _ : Fin n => M)
    fun i => if i.val < p then koszulTwist G q else LinearMap.id

/-- The `(p, d)` summand of the graded Taylor expansion of `F` at twist parameter `q`: the ungraded
summand, precomposed with the twist of the letters preceding the collapsed block. -/
private noncomputable def ReducedTensorWords.gradedCoderivSummand (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) (n p d : ℕ) :
    TensorPower R n M →ₗ[R] ReducedTensorWords R M :=
  coderivSummand R F n p d ∘ₗ gradedTwistFirst G q n p

/-- On a pure tensor word, the graded Taylor summand splices the value of `F` on the collapsed
block into the tuple whose first `p` letters carry the Koszul twist. -/
private theorem ReducedTensorWords.gradedCoderivSummand_tprod (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n p d : ℕ}
    (x : Fin n → M) :
    gradedCoderivSummand G F q n p d (PiTensorProduct.tprod R x)
      = splice R (twistedTuple G q x 0 p) 0 n p d (F (subword R x p d)) := by
  by_cases h : 0 < d ∧ p + d ≤ n
  swap
  · rw [gradedCoderivSummand, coderivSummand_eq_zero R F h, LinearMap.zero_comp,
      LinearMap.zero_apply]
    exact (splice_eq_zero R (twistedTuple G q x 0 p) _ (by tauto)).symm
  obtain ⟨_, hpd⟩ := h
  have hsub : subword R
      (fun i => (if i.val < p then koszulTwist G q else LinearMap.id) (x i)) p d =
      subword R x p d :=
    subword_congr R _ _ (by omega) (by omega) fun j hj ↦ by
      simp [show ¬(p + j < p) from by omega]
  rw [gradedCoderivSummand, LinearMap.coe_comp, Function.comp_apply, gradedTwistFirst,
    PiTensorProduct.map_tprod, coderivSummand_tprod R F, hsub]
  refine splice_congr R _ _ _ (by omega) (by omega) fun j hj ↦ ?_
  simp only [twistedTuple_apply, Nat.zero_le, true_and]
  by_cases hj' : j < p <;> simp [hj']

/-- The graded Taylor expansion of a map `F` from words to single letters, at twist parameter `q`:
on a tensor word it collapses each block to the letter that `F` produces from it, composed with the
twist of the letters preceding the block.

If the inputs are homogeneous of degrees `𝒟 i`, the collapse at position `p` thus carries the
Koszul sign `(-1)^(q * (𝒟 0 + ⋯ + 𝒟 (p - 1)))`, because the Koszul twist scales each of those
letters by its own sign factor; see `gradedCoderiv_of_tprod_of_homogeneous`. -/
noncomputable def ReducedTensorWords.gradedCoderiv (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M :=
  DirectSum.toModule R {n : ℕ // 0 < n} _ fun n =>
    ∑ p ∈ Finset.range n.val, ∑ d ∈ Finset.range (n.val + 1), gradedCoderivSummand G F q n.val p d

private theorem gradedCoderiv_of (G : InternalGrading R M ℤ) (F : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ) (n : {n : ℕ // 0 < n}) (z : TensorPower R n.val M) :
    gradedCoderiv G F q (of R M n z)
      = ∑ p ∈ Finset.range n.val, ∑ d ∈ Finset.range (n.val + 1),
          gradedCoderivSummand G F q n.val p d z := by
  rw [gradedCoderiv, toModule_of]
  simp only [LinearMap.sum_apply]

/-- Evaluation of the graded Taylor expansion on a pure tensor word: every summand collapses one
block and twists the letters preceding it. -/
theorem ReducedTensorWords.gradedCoderiv_of_tprod (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    gradedCoderiv G F q (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x))
      = ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
          splice R (twistedTuple G q x 0 p) 0 n p d (F (subword R x p d)) := by
  rw [gradedCoderiv_of]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact gradedCoderivSummand_tprod G F q x

/-- Splicing a Koszul-twisted prefix of a homogeneous tuple produces the Koszul sign of that
prefix times the untwisted splice. -/
theorem ReducedTensorWords.splice_twistedTuple_smul (G : InternalGrading R M ℤ) (q : ℤ)
    {n : ℕ} (x : Fin n → M) (𝒟 : Fin n → ℤ) (hx : ∀ i, x i ∈ G.piece (𝒟 i))
    (p d : ℕ) (e : M) :
    splice R (twistedTuple G q x 0 p) 0 n p d e =
      (((q * ∑ j ∈ Finset.range p, if h : j < n then 𝒟 ⟨j, h⟩ else 0).negOnePow : ℤ) : R) •
        splice R x 0 n p d e := by
  by_cases hfit : 0 < d ∧ p + d ≤ n
  · rw [splice_eq_of_tprod R (twistedTuple G q x 0 p) e hfit.1 hfit.2 (by omega),
      splice_eq_of_tprod R x e hfit.1 hfit.2 (by omega)]
    let deg : ℕ → ℤ := fun j => if h : j < n then 𝒟 ⟨j, h⟩ else 0
    let c : Fin (n + 1 - d) → R := fun j =>
      if j.val < p then (((q * deg j.val).negOnePow : ℤ) : R) else 1
    have hletters :
        (fun j : Fin (n + 1 - d) =>
          if _ : j.val < p then twistedTuple G q x 0 p ⟨0 + j.val, by omega⟩
          else if _ : j.val = p then e
          else twistedTuple G q x 0 p ⟨0 + (j.val + d - 1), by omega⟩) =
          fun j => c j •
            (if _ : j.val < p then x ⟨0 + j.val, by omega⟩
            else if _ : j.val = p then e
            else x ⟨0 + (j.val + d - 1), by omega⟩) := by
      funext j
      by_cases hjp : j.val < p
      · rw [dite_eq_left hjp, dite_eq_left hjp]
        simp only [c, hjp, ite_true, twistedTuple_apply, Nat.zero_add, and_true]
        rw [ite_eq_left (Nat.zero_le j.val),
          koszulTwist_apply_of_mem G (hx ⟨j.val, by omega⟩) q]
        simp [deg, show j.val < n from by omega]
      · rw [dite_eq_right hjp, dite_eq_right hjp]
        simp only [c, hjp, ite_false, one_smul, twistedTuple_apply, Nat.zero_add]
        by_cases hje : j.val = p
        · simp [hje]
        · rw [dite_eq_right hje, dite_eq_right hje,
            ite_eq_right (show ¬(0 ≤ j.val + d - 1 ∧ j.val + d - 1 < p) from by omega)]
    rw [hletters, (PiTensorProduct.tprod R).map_smul_univ, map_smul]
    congr 1
    have hprod : ∏ j : Fin (n + 1 - d), c j =
        (((q * ∑ j ∈ Finset.range p, deg j).negOnePow : ℤ) : R) := by
      rw [Fin.prod_univ_eq_prod_range (f := fun k : ℕ =>
          if k < p then (((q * deg k).negOnePow : ℤ) : R) else 1),
        show n + 1 - d = p + (1 + (n - p - d)) from by omega,
        Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_one]
      have s1 : ∏ x ∈ Finset.range p,
          (if x < p then (((q * deg x).negOnePow : ℤ) : R) else 1) =
          ∏ x ∈ Finset.range p, (((q * deg x).negOnePow : ℤ) : R) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
      have s2 : ∏ x ∈ Finset.range (n - p - d),
          (if p + (1 + x) < p then (((q * deg (p + (1 + x))).negOnePow : ℤ) : R) else 1) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp
      have s3 : (if p + 0 < p then (((q * deg (p + 0)).negOnePow : ℤ) : R) else 1) = 1 := by simp
      rw [s1, s2, s3, mul_one, mul_one]
      simp only [← negOnePowCast_eq_intCast, Finset.mul_sum, negOnePowCast_sum]
    simpa [deg] using hprod
  · rw [splice_eq_zero R _ e (by tauto), splice_eq_zero R x e (by tauto), smul_zero]

/-- Evaluation of the graded Taylor expansion on a pure tensor of homogeneous letters: each
summand is the corresponding untwisted splice, scaled by the Koszul sign
`(-1)^(q * (𝒟 0 + ⋯ + 𝒟 (p - 1)))` of the letters preceding the collapsed block. -/
theorem ReducedTensorWords.gradedCoderiv_of_tprod_of_homogeneous (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (hn : 0 < n) (x : Fin n → M)
    (𝒟 : Fin n → ℤ) (hx : ∀ i, x i ∈ G.piece (𝒟 i)) :
    gradedCoderiv G F q (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)) =
      ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
        (((q * ∑ j ∈ Finset.range p, if h : j < n then 𝒟 ⟨j, h⟩ else 0).negOnePow : ℤ) : R) •
          splice R x 0 n p d (F (subword R x p d)) := by
  rw [gradedCoderiv_of_tprod]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦
    splice_twistedTuple_smul G q x 𝒟 hx p d _

/-- Evaluation of the graded Taylor expansion on the first `n` letters of a natural-indexed family
of homogeneous letters: each summand is the corresponding untwisted splice, scaled by the Koszul
sign `(-1)^(q * (𝒟 0 + ⋯ + 𝒟 (p - 1)))` of the letters preceding the collapsed block. -/
theorem ReducedTensorWords.gradedCoderiv_of_tprod_of_homogeneous_nat (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (hn : 0 < n) (x : ℕ → M) (𝒟 : ℕ → ℤ)
    (hx : ∀ i < n, x i ∈ G.piece (𝒟 i)) :
    gradedCoderiv G F q (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R fun j : Fin n ↦ x j)) =
      ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
        negOnePowCast R (q * ∑ j ∈ Finset.range p, 𝒟 j) •
          splice R (fun j : Fin n ↦ x j) 0 n p d (F (subword R (fun j : Fin n ↦ x j) p d)) := by
  rw [gradedCoderiv_of_tprod_of_homogeneous G F q hn _ (fun j ↦ 𝒟 j) fun j ↦ hx j j.isLt]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← negOnePowCast_eq_intCast,
    Finset.sum_congr rfl fun j hj ↦ dite_eq_left (by rw [Finset.mem_range] at hp hj; omega)]

/-- Evaluation of the graded Taylor expansion of a map acting on single letters only: it applies
`f` to one letter at a time and twists the letters preceding it.  On homogeneous letters the twist
is the Koszul sign of moving an operation of degree `q` past those letters. -/
theorem ReducedTensorWords.gradedCoderiv_comp_letter_of_tprod (G : InternalGrading R M ℤ)
    (f : M →ₗ[R] M) (q : ℤ) {n : ℕ} (hn : 0 < n) (x : Fin n → M) :
    gradedCoderiv G (f ∘ₗ letter R M) q (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)) =
      ∑ p ∈ Finset.range n, of R M ⟨n, hn⟩ (PiTensorProduct.tprod R fun i ↦
        if i.val < p then koszulTwist G q (x i) else if i.val = p then f (x i) else x i) := by
  rw [gradedCoderiv_of_tprod]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_range] at hp
  rw [Finset.sum_eq_single 1 (fun d _ hd ↦ by
      rw [LinearMap.comp_apply, letter_subword_of_ne_one R M x p hd, map_zero, splice_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    LinearMap.comp_apply, subword_one R M x hp, letter_ofLetter,
    splice_eq_of_tprod R _ _ Nat.one_pos (by omega) (by omega)]
  refine of_tprod_congr R M _ (by omega) fun j ↦ ?_
  simp only [twistedTuple_apply, Fin.val_cast, Nat.zero_le, true_and, Nat.zero_add]
  split_ifs <;> first | omega | rfl | (congr 2; ext; simp; omega)

/-- Evaluation of a Taylor summand on a block read out of a longer tuple: the same transport as
for the ungraded summands, with the twisted tuple carried along. -/
private theorem ReducedTensorWords.gradedCoderivSummand_tprod_of_eq (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n b : ℕ} (x : Fin n → M) (y : Fin b → M)
    {a : ℕ} (hab : a + b ≤ n)
    (hy : ∀ j : Fin b, y j = x ⟨a + j.val, by omega⟩)
    (p d : ℕ) :
    gradedCoderivSummand G F q b p d (PiTensorProduct.tprod R y)
      = splice R (twistedTuple G q x a p) a b p d (F (subword R x (a + p) d)) := by
  by_cases h : 0 < d ∧ p + d ≤ b
  · have hy' : ∀ (j : ℕ) (hj : j < b),
        (if (⟨j, hj⟩ : Fin b).val < p then koszulTwist G q else LinearMap.id) (y ⟨j, hj⟩) =
          twistedTuple G q x a p ⟨a + j, by omega⟩ := by
      intro j hj
      have hyj := hy ⟨j, hj⟩
      by_cases hj' : j < p
      · simp [hj', hyj, show a ≤ a + j from by omega,
          show a + j < a + p from by omega]
      · simp [hj', hyj, show ¬(a + j < a + p) from by omega]
    have hsub : subword R (twistedTuple G q x a p) (a + p) d = subword R x (a + p) d :=
      subword_congr R _ _ (by omega) (by omega) fun j hj ↦ by
        simp
    rw [gradedCoderivSummand, LinearMap.coe_comp, Function.comp_apply, gradedTwistFirst,
      PiTensorProduct.map_tprod,
      coderivSummand_tprod_of_eq R F (twistedTuple G q x a p) _ hab hy' p d, hsub]
  · rw [gradedCoderivSummand, coderivSummand_eq_zero R F (by tauto), LinearMap.zero_comp,
      LinearMap.zero_apply, splice_eq_zero_of_not_fits R _ _ (by tauto)]

/-- Evaluation of the graded Taylor expansion on a block of a pure tensor word: the same sums as
for the ungraded `coderiv_subword`, with each spliced tuple twisted before the block that
collapses.  The two ranges may be taken as large as convenient, since a summand whose collapsed
block does not fit vanishes. -/
theorem ReducedTensorWords.gradedCoderiv_subword (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (x : Fin n → M) {a b K : ℕ}
    (hK : b ≤ K) :
    gradedCoderiv G F q (subword R x a b)
      = ∑ p ∈ Finset.range K, ∑ d ∈ Finset.range (K + 1),
          splice R (twistedTuple G q x a p) a b p d (F (subword R x (a + p) d)) := by
  by_cases hab : a + b ≤ n
  · have hvanish : ∀ p d : ℕ, b ≤ p ∨ b < d →
        splice R (twistedTuple G q x a p) a b p d (F (subword R x (a + p) d)) = 0 :=
      fun p d h ↦ splice_eq_zero_of_not_fits R (twistedTuple G q x a p) _ (by omega)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [subword_length_zero, map_zero]
      exact (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun d _ ↦
        hvanish p d (Or.inl (Nat.zero_le p))).symm
    rw [subword_eq_of_tprod R x hb hab, gradedCoderiv_of,
      ← sum_sum_range_eq_of_eq_zero_right hK _ hvanish]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦
      gradedCoderivSummand_tprod_of_eq G F q x (fun j : Fin b => x ⟨a + j, by omega⟩) hab
        (fun j ↦ rfl) p d
  · rw [subword_eq_zero_of_lt_add R x (by omega), map_zero]
    symm
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun d _ ↦
      splice_eq_zero_of_length_lt_add R (twistedTuple G q x a p)
        (F (subword R x (a + p) d)) (by omega)


/-! ### The grading by total letter degree -/

/-- The words of total degree `D`: the span of the pure tensor words whose letters lie in
homogeneous pieces the degrees of which add up to `D`. -/
noncomputable def ReducedTensorWords.gradedPiece (G : InternalGrading R M ℤ) (D : ℤ) :
    Submodule R (ReducedTensorWords R M) :=
  Submodule.span R {z | ∃ (n : ℕ) (_hn : 0 < n) (𝒟 : Fin n → ℤ) (x : Fin n → M),
    (∀ i, x i ∈ G.piece (𝒟 i)) ∧ (∑ i, 𝒟 i) = D ∧
      z = of R M ⟨n, _hn⟩ (PiTensorProduct.tprod R x)}

/-- Induction on membership in `gradedPiece`: a consumer may apply this in place of
`Submodule.span_induction`, whose span is sealed behind the definition. -/
theorem ReducedTensorWords.gradedPiece_induction {G : InternalGrading R M ℤ} {D : ℤ}
    {motive : ReducedTensorWords R M → Prop} {z : ReducedTensorWords R M}
    (hz : z ∈ gradedPiece G D)
    (mem : ∀ (n : ℕ) (hn : 0 < n) (𝒟 : Fin n → ℤ) (x : Fin n → M),
      (∀ i, x i ∈ G.piece (𝒟 i)) → (∑ i, 𝒟 i) = D →
        motive (of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x)))
    (add : ∀ u v, u ∈ gradedPiece G D → v ∈ gradedPiece G D → motive u → motive v →
      motive (u + v))
    (smul : ∀ (a : R) u, u ∈ gradedPiece G D → motive u → motive (a • u)) :
    motive z := by
  induction hz using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨n, hn, 𝒟, x, hx, hD, rfl⟩ := hw
    exact mem n hn 𝒟 x hx hD
  | zero =>
    have h := mem 1 one_pos (fun _ ↦ D) (fun _ ↦ 0) (fun _ ↦ zero_mem _) (by simp)
    -- the singleton word on the letter `0` is the zero tensor, since `tprod` is multilinear
    have htprod : PiTensorProduct.tprod R (fun _ : Fin 1 ↦ (0 : M)) = 0 :=
      MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl
    rwa [htprod, map_zero] at h
  | add u v hu hv ihu ihv => exact add u v hu hv ihu ihv
  | smul a u hu ih => exact smul a u hu ih

/-- A pure tensor word of homogeneous letters of degrees `𝒟 i` lies in the graded piece of total
degree `∑ i, 𝒟 i`. -/
theorem ReducedTensorWords.mem_gradedPiece_of_tprod (G : InternalGrading R M ℤ) {n : ℕ} (hn : 0 < n)
    (x : Fin n → M) (𝒟 : Fin n → ℤ) (h𝒟 : ∀ i, x i ∈ G.piece (𝒟 i)) :
    of R M ⟨n, hn⟩ (PiTensorProduct.tprod R x) ∈ gradedPiece G (∑ i, 𝒟 i) :=
  Submodule.subset_span ⟨n, hn, 𝒟, x, h𝒟, rfl, rfl⟩

/-- A single homogeneous letter is a word of the same total degree. -/
theorem ReducedTensorWords.ofLetter_mem_gradedPiece (G : InternalGrading R M ℤ) {p : ℤ} {x : M}
    (hx : x ∈ G.piece p) : ofLetter R M x ∈ gradedPiece G p := by
  have h := mem_gradedPiece_of_tprod G Nat.one_pos (fun _ : Fin 1 ↦ x) (fun _ ↦ p) fun _ ↦ hx
  rwa [of_tprod_eq_subword R Nat.one_pos, subword_one R M _ Nat.one_pos,
    Fin.sum_univ_one] at h

/-- Prepending a letter of degree `p` to a word of total degree `D` gives a word of total degree
`p + D`. -/
theorem ReducedTensorWords.prepend_mem_gradedPiece {N : Type uN} [AddCommMonoid N] [Module R N]
    {H : InternalGrading R N ℤ} {p D : ℤ} {a : N} (ha : a ∈ H.piece p)
    {w : ReducedTensorWords R N} (hw : w ∈ gradedPiece H D) :
    prepend R N a w ∈ gradedPiece H (p + D) := by
  refine gradedPiece_induction (motive := fun w ↦ prepend R N a w ∈ gradedPiece H (p + D)) hw
    ?_ ?_ ?_
  · intro k hk 𝒟 y hy hD
    rw [prepend_of_tprod, ← hD, ← Fin.sum_cons p 𝒟]
    refine mem_gradedPiece_of_tprod H _ _ _ fun i ↦ ?_
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ha
    | succ j => simpa only [Fin.cons_succ] using hy j
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- A block of a pure tensor word of homogeneous letters lies in the graded piece of the sum of
the degrees of its letters. The degree family is indexed by absolute positions. -/
theorem ReducedTensorWords.subword_mem_gradedPiece {G : InternalGrading R M ℤ} {n : ℕ}
    (x : Fin n → M) (𝒟 : ℕ → ℤ) (h𝒟 : ∀ i : Fin n, x i ∈ G.piece (𝒟 i))
    (a b : ℕ) :
    subword R x a b ∈ gradedPiece G (∑ j ∈ Finset.range b, 𝒟 (a + j)) := by
  rcases lt_or_ge n (a + b) with hab | hab
  · rw [subword_eq_zero_of_lt_add R x hab]
    exact zero_mem _
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [subword_length_zero]
    exact zero_mem _
  · rw [subword_eq_of_tprod R x hb hab, ← Fin.sum_univ_eq_sum_range (fun j ↦ 𝒟 (a + j)) b]
    exact mem_gradedPiece_of_tprod G hb _ _ fun j ↦ h𝒟 ⟨a + j.val, by have := j.isLt; omega⟩

/-- Projecting a word onto its length-one component preserves the total degree. -/
theorem ReducedTensorWords.isHomogeneous_letter (G : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous (letter R M) (gradedPiece G) G.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro D z hz
  rw [add_zero]
  refine gradedPiece_induction (motive := fun w ↦ letter R M w ∈ G.piece D) hz ?_ ?_ ?_
  · intro n hn 𝒟 x hx hD
    by_cases h1 : n = 1
    · subst h1
      rw [of_tprod_eq_subword R hn, subword_one R M x hn, letter_ofLetter]
      rw [← hD, Fin.sum_univ_one]
      exact hx 0
    · have hne : (⟨n, hn⟩ : {n : ℕ // 0 < n}) ≠ 1 := fun h ↦ h1 (congrArg Subtype.val h)
      rw [letter_apply, component_of_of_ne R M hne, map_zero]
      exact zero_mem _
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro a u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- Applying a degree-zero homogeneous map to every letter preserves the total degree of a word:
the letterwise extension `ReducedTensorWords.map f` is homogeneous of degree zero for the total
degree gradings. -/
theorem ReducedTensorWords.isHomogeneous_map {N : Type uN} [AddCommMonoid N] [Module R N]
    (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ) {f : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) :
    LinearMap.IsHomogeneous (ReducedTensorWords.map (R := R) f) (gradedPiece G)
      (gradedPiece H) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro D z hz
  refine gradedPiece_induction
    (motive := fun w ↦ ReducedTensorWords.map (R := R) f w ∈ gradedPiece H (D + 0)) hz ?_ ?_ ?_
  · intro n hn 𝒟 x hx hD
    rw [map_of_tprod]
    simpa only [hD, add_zero] using mem_gradedPiece_of_tprod H hn (fun i ↦ f (x i)) 𝒟
      fun i ↦ by simpa only [add_zero] using hf.map_mem (hx i)
  · intro u v _ _ hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- Splicing one homogeneous letter into a word of homogeneous letters stays inside the graded
piece: the total degree is that of the untouched prefix and suffix plus the degree of the new
letter.  The degree family is indexed by absolute positions, since splicing shifts them. -/
theorem ReducedTensorWords.splice_mem_gradedPiece (G : InternalGrading R M ℤ) {n : ℕ}
    (x : Fin n → M) (𝒟 : ℕ → ℤ) (h𝒟 : ∀ i : Fin n, x i ∈ G.piece (𝒟 i))
    (p d : ℕ) {E : ℤ} {e : M} (he : e ∈ G.piece E) :
    splice R x 0 n p d e ∈ gradedPiece G
      ((∑ j ∈ Finset.range p, 𝒟 j) + E +
        ∑ j ∈ Finset.range (n - p - d), 𝒟 (p + d + j)) := by
  rcases lt_or_ge n (p + d) with hpd | hpd
  · rw [splice_eq_zero_of_block_lt_add R x e hpd]
    exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [splice_zero_length]
    exact Submodule.zero_mem _
  · have hidx : ∑ i : Fin (n + 1 - d),
        (fun j : Fin (n + 1 - d) =>
          if j.val < p then 𝒟 j.val else if j.val = p then E else 𝒟 (j.val + d - 1)) i =
        (∑ j ∈ Finset.range p, 𝒟 j) + E +
          ∑ j ∈ Finset.range (n - p - d), 𝒟 (p + d + j) := by
      rw [Fin.sum_univ_eq_sum_range
        (f := fun k : ℕ => if k < p then 𝒟 k else if k = p then E else 𝒟 (k + d - 1)),
        show n + 1 - d = p + (1 + (n - p - d)) from by omega, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_one]
      have s1 : ∑ x ∈ Finset.range p,
          (if x < p then 𝒟 x else if x = p then E else 𝒟 (x + d - 1))
          = ∑ x ∈ Finset.range p, 𝒟 x :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
      have s2 : ∑ x ∈ Finset.range (n - p - d),
          (if p + (1 + x) < p then 𝒟 (p + (1 + x))
            else if p + (1 + x) = p then E else 𝒟 (p + (1 + x) + d - 1))
          = ∑ x ∈ Finset.range (n - p - d), 𝒟 (p + d + x) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp [show p + (1 + j) + d - 1 = p + d + j from by omega]
      rw [s1, s2,
        show (if p + 0 < p then 𝒟 (p + 0)
            else if p + 0 = p then E else 𝒟 (p + 0 + d - 1)) = E from by simp]
      abel
    rw [splice_eq_of_tprod R x e hd hpd (by omega)]
    have step := mem_gradedPiece_of_tprod G (by omega)
      (fun j : Fin (n + 1 - d) =>
        dite (j.val < p) (fun _ => x ⟨(0 : ℕ) + j.val, by have := j.isLt; omega⟩)
          (fun _ =>
            dite (j.val = p) (fun _ => e)
              (fun _ => x ⟨(0 : ℕ) + (j.val + d - 1), by have := j.isLt; have := hpd; omega⟩)))
      (fun j : Fin (n + 1 - d) =>
        if j.val < p then 𝒟 j.val else if j.val = p then E else 𝒟 (j.val + d - 1))
      (by
        intro j
        split_ifs with h₁ h₂
        · have h := h𝒟 ⟨j.val, by have := j.isLt; omega⟩
          simpa using h
        · exact he
        · have h := h𝒟 ⟨j.val + d - 1, by have := j.isLt; have := hpd; omega⟩
          simpa using h)
    rw [hidx] at step
    exact step

/-- The total-degree pieces span the reduced tensor coalgebra. In particular, an equality of
linear maps out of reduced tensor words may be checked separately on these pieces. -/
theorem ReducedTensorWords.iSup_gradedPiece_eq_top (G : InternalGrading R M ℤ) :
    ⨆ D : ℤ, gradedPiece G D = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← iSup_range_of R M]
  refine iSup_le fun n ↦ ?_
  rintro z ⟨z, rfl⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
      rw [map_smul]
      apply Submodule.smul_mem
      let support : Fin n.val → Finset ℤ := fun i ↦ (DirectSum.decompose G.piece (x i)).support
      let component : (i : Fin n.val) → ℤ → M :=
        fun i p ↦ DirectSum.decompose G.piece (x i) p
      have hx (i : Fin n.val) : ∑ p ∈ support i, component i p = x i := by
        exact DirectSum.sum_support_decompose G.piece (x i)
      have htuple :
          PiTensorProduct.tprod R x =
            ∑ degree ∈ Fintype.piFinset support,
              PiTensorProduct.tprod R (fun i ↦ component i (degree i)) := by
        rw [← (PiTensorProduct.tprod R).map_sum_finset]
        congr 1
        funext i
        exact (hx i).symm
      rw [htuple, map_sum]
      refine Submodule.sum_mem _ fun degree _hdegree ↦ ?_
      refine Submodule.mem_iSup_of_mem (∑ i, degree i) ?_
      apply mem_gradedPiece_of_tprod G n.property
      intro i
      exact (DirectSum.decompose G.piece (x i) (degree i)).property
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- On the total-degree-`D` piece of reduced tensor words, applying the Koszul twist to every
letter is scalar multiplication by `(-1)^(q * D)`. -/
theorem ReducedTensorWords.map_koszulTwist_apply_of_mem (G : InternalGrading R M ℤ) {D : ℤ}
    {z : ReducedTensorWords R M} (hz : z ∈ gradedPiece G D) (q : ℤ) :
    ReducedTensorWords.map (R := R) (G.koszulTwist q) z =
      (((q * D).negOnePow : ℤ) : R) • z := by
  refine gradedPiece_induction
    (motive := fun z ↦ ReducedTensorWords.map (R := R) (G.koszulTwist q) z =
      (((q * D).negOnePow : ℤ) : R) • z) hz ?_ ?_ ?_
  · intro n hn degree x hx hD
    rw [map_of_tprod]
    have htuple : (fun i ↦ G.koszulTwist q (x i)) =
        fun i ↦ ((((q * degree i).negOnePow : ℤ) : R) • x i) := by
      funext i
      exact G.koszulTwist_apply_of_mem (hx i) q
    have hsign :
        (((q * ∑ i, degree i).negOnePow : ℤ) : R) =
          ∏ i, (((q * degree i).negOnePow : ℤ) : R) := by
      simp only [← negOnePowCast_eq_intCast, Finset.mul_sum, negOnePowCast_sum]
    rw [htuple, (PiTensorProduct.tprod R).map_smul_univ]
    simp only [RingHom.id_apply]
    rw [map_smul, ← hD, ← hsign]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv, smul_add]
  · intro a u _ hu
    rw [map_smul, hu, smul_smul, smul_smul, mul_comm a]

/-- A homogeneous linear map of reduced tensor words commutes with the letterwise Koszul twists
up to the sign contributed by its degree. -/
theorem _root_.LinearMap.IsHomogeneous.map_koszulTwist_comp
    {N : Type uN} [AddCommMonoid N] [Module R N]
    {G : InternalGrading R M ℤ} {H : InternalGrading R N ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R N} {r : ℤ}
    (hb : LinearMap.IsHomogeneous b (gradedPiece G) (gradedPiece H) r) (q : ℤ) :
    ReducedTensorWords.map (R := R) (H.koszulTwist q) ∘ₗ b =
      ((((q * r).negOnePow : ℤ) : R) •
        (b ∘ₗ ReducedTensorWords.map (R := R) (G.koszulTwist q))) := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ (⊤ : Submodule R (ReducedTensorWords R M)) := Submodule.mem_top
  rw [← ReducedTensorWords.iSup_gradedPiece_eq_top G] at hz
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  refine Submodule.iSup_induction (fun D : ℤ ↦ gradedPiece G D)
    (motive := fun z ↦
      ReducedTensorWords.map (R := R) (H.koszulTwist q) (b z) =
        (((q * r).negOnePow : ℤ) : R) •
          b (ReducedTensorWords.map (R := R) (G.koszulTwist q) z)) hz ?_ (by simp) ?_
  · intro D x hx
    rw [ReducedTensorWords.map_koszulTwist_apply_of_mem H (hb.map_mem hx) q,
      ReducedTensorWords.map_koszulTwist_apply_of_mem G hx q, map_smul, smul_smul]
    congr 1
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    ring_nf
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add]

/-- If `F` raises total degrees by `r`, so does its graded Taylor expansion, independently of
the twist parameter `q`: for every `D`, the map `gradedCoderiv G F q` sends `gradedPiece G D`
into `gradedPiece G (D + r)`. The twist preserves each homogeneous piece. -/
theorem ReducedTensorWords.isHomogeneous_gradedCoderiv (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q r : ℤ)
    (hF : LinearMap.IsHomogeneous F (gradedPiece G) (fun e => G.piece e) r) :
    LinearMap.IsHomogeneous (gradedCoderiv G F q) (gradedPiece G) (gradedPiece G) r := by
  rw [LinearMap.isHomogeneous_def]
  intro D z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, hn, 𝒟, x, hx, hD, rfl⟩ := hw
    rw [← hD, gradedCoderiv_of_tprod G F q hn x]
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun d _ => ?_
    by_cases hfit : 0 < d ∧ p + d ≤ n
    · -- extend the degree family to all absolute positions, so that splicing can shift it
      set g : ℕ → ℤ := fun k => if h : k < n then 𝒟 ⟨k, h⟩ else 0 with hgdef
      have hg : ∀ i : Fin n, g i.val = 𝒟 i := fun i => by simp [hgdef]
      -- the twist keeps every letter inside its original piece
      have ht : ∀ i : Fin n, twistedTuple G q x 0 p i ∈ G.piece (g i.val) := fun i => by
        rw [hg i]
        simp only [twistedTuple_apply, Nat.zero_le, true_and, Nat.zero_add]
        by_cases hi : i.val < p
        · simp only [hi, ite_true]
          exact koszulTwist_mem_piece G (hx i) q
        · simp only [hi, ite_false]
          exact hx i
      -- the collapsed block is a word of total degree ∑_{j < d} g (p + j)
      have hsub : subword R x p d ∈ gradedPiece G (∑ j ∈ Finset.range d, g (p + j)) := by
        have h := mem_gradedPiece_of_tprod G hfit.1
          (fun j : Fin d => x ⟨p + j.val, by omega⟩)
          (fun j : Fin d => g (p + j.val))
          (fun j => by rw [hg ⟨p + j.val, by omega⟩]; exact hx _)
        rw [subword_eq_of_tprod R x hfit.1 hfit.2]
        rw [Fin.sum_univ_eq_sum_range (f := fun k : ℕ => g (p + k))] at h
        exact h
      have hFe : F (subword R x p d) ∈ G.piece ((∑ j ∈ Finset.range d, g (p + j)) + r) :=
        hF.map_mem hsub
      have idx : (∑ j ∈ Finset.range p, g j) +
          ((∑ j ∈ Finset.range d, g (p + j)) + r) +
          ∑ j ∈ Finset.range (n - p - d), g (p + d + j) = (∑ i, 𝒟 i) + r := by
        have hgsum : (∑ i, 𝒟 i) = ∑ j ∈ Finset.range n, g j := by
          rw [← Fin.sum_univ_eq_sum_range (f := g)]
          exact Finset.sum_congr rfl fun i _ => (hg i).symm
        rw [hgsum, sum_range_add_add g hfit.2]
        abel
      have step := splice_mem_gradedPiece G (twistedTuple G q x 0 p) g ht p d hFe
      rwa [idx] at step
    · rw [splice_eq_zero R (twistedTuple G q x 0 p) _ (by tauto)]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ ihu ihv => rw [map_add]; exact Submodule.add_mem _ ihu ihv
  | smul a u _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-! ### Graded coderivations -/

section Predicate

open ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommMonoid M] [Module R M]

/-- A *graded coderivation* of twist parameter `q` of the reduced tensor coalgebra: an
endomorphism `b` satisfying the co-Leibniz rule with the Koszul sign of the left cut half,

`Δ ∘ b = (b ⊗ 1) ∘ Δ + (1 ⊗ b) ∘ (τ ⊗ 1) ∘ Δ`,

in which `τ = ReducedTensorWords.map (InternalGrading.koszulTwist G q)` is the letterwise
extension of the Koszul twist and acts on the left half of every cut.  This is only the twisted
co-Leibniz condition, not a homogeneity requirement on `b`; it depends only on the parity of `q`.
On a word `z` of homogeneous letters, summing over cuts `w₁ ⊗ w₂` of `z`,

`Δ (b z) = ∑ (b w₁ ⊗ w₂ + (-1)^(q * |w₁|) • (w₁ ⊗ b w₂))`,

the classical signed co-Leibniz rule.  For `q = 0` the twist is the identity and this is plain
`IsCoderivation`. Homogeneity of degree `r` is recorded by
`IsGradedCoderivation.isHomogeneous`. -/
def ReducedTensorWords.IsGradedCoderivation (G : InternalGrading R M ℤ) (q : ℤ)
    (b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) : Prop :=
  deconcatenation R M ∘ₗ b =
    LinearMap.rTensor (ReducedTensorWords R M) b ∘ₗ deconcatenation R M +
      (LinearMap.lTensor (ReducedTensorWords R M) b ∘ₗ
          LinearMap.rTensor (ReducedTensorWords R M)
            (ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q))) ∘ₗ
        deconcatenation R M

variable {G}

/-- The co-Leibniz identity of a graded coderivation, applied to an element. -/
theorem ReducedTensorWords.IsGradedCoderivation.deconcatenation_apply {q : ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsGradedCoderivation G q b) (z : ReducedTensorWords R M) :
    deconcatenation R M (b z) =
      LinearMap.rTensor (ReducedTensorWords R M) b (deconcatenation R M z) +
        LinearMap.lTensor (ReducedTensorWords R M) b
          (LinearMap.rTensor (ReducedTensorWords R M)
            (ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q))
            (deconcatenation R M z)) := by
  have h := congrArg (fun f : _ →ₗ[_] _ => f z) hb
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply] using h

/-- The co-Leibniz identity of a graded coderivation, as a reusable `Iff`: this exposes the body
of the predicate to consumers in other modules, for which the definition's body is not exposed. -/
theorem ReducedTensorWords.isGradedCoderivation_iff {q : ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M} :
    IsGradedCoderivation G q b ↔
      (deconcatenation R M ∘ₗ b =
        LinearMap.rTensor (ReducedTensorWords R M) b ∘ₗ deconcatenation R M +
          (LinearMap.lTensor (ReducedTensorWords R M) b ∘ₗ
              LinearMap.rTensor (ReducedTensorWords R M)
                (ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q))) ∘ₗ
            deconcatenation R M) :=
  Iff.rfl

/-- On a block of a pure tensor word, twisting letterwise is the twisted tuple read in place. -/
private theorem map_twist_subword (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) {a b : ℕ} (hab : a + b ≤ n) :
    ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q) (subword R x a b) =
      subword R (twistedTuple G q x a b) a b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [subword_length_zero, map_zero, subword_length_zero]
  · rw [subword_eq_of_tprod R x hb hab, map_of_tprod,
      subword_eq_of_tprod R (twistedTuple G q x a b) hb hab]
    refine of_tprod_congr R M _ rfl fun j => ?_
    have hj := j.isLt
    simp only [twistedTuple_apply, Fin.val_cast]
    rw [ite_eq_left (show a ≤ a + j.val ∧ a + j.val < a + b from by omega)]

/-- A `q`-twisted graded coderivation of the reduced tensor coalgebra is determined by its letter
component, that is by its composite with the projection onto single letters: two such coderivations
whose letter components agree are equal.  This is the signed analogue of
`TauCeti.ReducedTensorWords.IsCoderivation.eq_of_letter_comp_eq`. -/
theorem ReducedTensorWords.IsGradedCoderivation.eq_of_letter_comp_eq {q : ℤ}
    {b₁ b₂ : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (h₁ : IsGradedCoderivation G q b₁) (h₂ : IsGradedCoderivation G q b₂)
    (hl : letter R M ∘ₗ b₁ = letter R M ∘ₗ b₂) : b₁ = b₂ :=
  eq_of_letter_comp_eq_of_twist h₁ h₂ hl

end Predicate


/-- The words `twistedTuple G q x 0 m` and `twistedTuple G q x 0 c` agree on their first `c`
letters whenever `c ≤ m ≤ n`, since twisting only affects positions below the twist length. -/
private theorem subword_twistedTuple_congr (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) {m c : ℕ} (hcm : c ≤ m) (hm : m ≤ n) :
    subword R (twistedTuple G q x 0 m) 0 c = subword R (twistedTuple G q x 0 c) 0 c := by
  refine subword_congr R (twistedTuple G q x 0 m) (twistedTuple G q x 0 c)
    (by omega) (by omega) fun j hj ↦ ?_
  simp only [twistedTuple_apply, Nat.zero_le, true_and, Nat.zero_add]
  rw [ite_eq_left (show j < m from by omega), ite_eq_left hj]

/-- The tuples `twistedTuple G q x 0 (c + p)` and `twistedTuple G q x c p` agree on every letter
from position `c` onward, so splices acting on the letters at and after position `c` coincide. -/
private theorem splice_twistedTuple_congr (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ}
    (x : Fin n → M) {b c p d : ℕ} (hab : c + b ≤ n) (e : M) :
    splice R (twistedTuple G q x 0 (c + p)) c b p d e =
      splice R (twistedTuple G q x c p) c b p d e := by
  refine splice_congr R _ _ _ hab hab fun j hj ↦ ?_
  simp only [twistedTuple_apply, Nat.zero_le, true_and, Nat.zero_add]
  by_cases hj' : j < p
  · have e2 : c ≤ c + j ∧ c + j < c + p := by omega
    rw [ite_eq_left (show c + j < c + p from by omega), ite_eq_left e2]
  · have e2 : ¬(c ≤ c + j ∧ c + j < c + p) := by omega
    rw [ite_eq_right (show ¬(c + j < c + p) from by omega), ite_eq_right e2]

/-- The coproduct of a graded Taylor coderivation applied to a whole word is a sum of two triple
sums over a cut, a collapsed-block start, and a block length: the first collapses a block in the
right half of the cut, the second in the left half. -/
private theorem deconcatenation_gradedCoderiv_subword_eq (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (x : Fin n → M) :
    deconcatenation R M (gradedCoderiv G F q (subword R x 0 n)) =
      (∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (p + 1),
          subword R (twistedTuple G q x 0 p) 0 c ⊗ₜ[R]
            splice R (twistedTuple G q x 0 p) c (n - c) (p - c) d (F (subword R x p d))) +
        ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1), ∑ c ∈ Finset.range n,
          splice R (twistedTuple G q x 0 p) 0 c p d (F (subword R x p d)) ⊗ₜ[R]
            subword R (twistedTuple G q x 0 p) c (n - c) := by
  rw [gradedCoderiv_subword G F q x (K := n) (le_refl n), map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [deconcatenation_splice R (twistedTuple G q x 0 p)]
  simp only [Nat.zero_add]

/-- The right-hand side of the twisted co-Leibniz identity for the graded Taylor expansion, on a
whole word, as a triple sum over a cut, a collapsed-block start, and a block length. -/
private theorem coLeibniz_gradedCoderiv_subword_eq (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (x : Fin n → M) :
    LinearMap.rTensor (ReducedTensorWords R M) (gradedCoderiv G F q)
        (deconcatenation R M (subword R x 0 n)) +
      LinearMap.lTensor (ReducedTensorWords R M) (gradedCoderiv G F q)
        (LinearMap.rTensor (ReducedTensorWords R M)
          (ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q))
          (deconcatenation R M (subword R x 0 n))) =
      (∑ c ∈ Finset.range n, ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
          splice R (twistedTuple G q x 0 p) 0 c p d (F (subword R x p d)) ⊗ₜ[R]
            subword R x c (n - c)) +
        ∑ c ∈ Finset.range n, ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
          subword R (twistedTuple G q x 0 c) 0 c ⊗ₜ[R]
            splice R (twistedTuple G q x c p) c (n - c) p d
              (F (subword R x (c + p) d)) := by
  have hdelta : deconcatenation R M (subword R x 0 n) =
      ∑ c ∈ Finset.range n, subword R x 0 c ⊗ₜ[R] subword R x c (n - c) := by
    rw [deconcatenation_subword R x (a := 0) (b := n)]
    simp only [Nat.zero_add]
    exact sum_Ioo_eq_sum_range n _ (by rw [subword_length_zero, TensorProduct.zero_tmul])
  rw [hdelta, map_sum, map_sum, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun c hc ↦ ?_ <;>
    simp only [Finset.mem_range] at hc
  · rw [LinearMap.rTensor_tmul,
      gradedCoderiv_subword G F q x (a := 0) (b := c) (K := n) (by omega),
      TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [TensorProduct.sum_tmul]
      simp only [Nat.zero_add]
  · rw [LinearMap.rTensor_tmul, map_twist_subword G q x (hab := by omega),
      LinearMap.lTensor_tmul,
      gradedCoderiv_subword G F q x (a := c) (b := n - c) (K := n) (by omega)]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [TensorProduct.tmul_sum]

/-- Blocks collapsed in the left half match the plain co-Leibniz term. -/
private theorem sum_splice_tmul_subword_twistedTuple_eq (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (x : Fin n → M) :
    ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1), ∑ c ∈ Finset.range n,
      splice R (twistedTuple G q x 0 p) 0 c p d (F (subword R x p d)) ⊗ₜ[R]
        subword R (twistedTuple G q x 0 p) c (n - c) =
    ∑ c ∈ Finset.range n, ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
      splice R (twistedTuple G q x 0 p) 0 c p d (F (subword R x p d)) ⊗ₜ[R]
        subword R x c (n - c) := by
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm) ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.mem_range] at hc
  by_cases hpc : p + d ≤ c
  · have hrw : subword R (twistedTuple G q x 0 p) c (n - c) = subword R x c (n - c) :=
      subword_congr R _ _ (by omega) (by omega) fun j hj ↦ by
        have h2 : ¬((0:ℕ) ≤ c + j ∧ c + j < 0 + p) := by omega
        simp only [twistedTuple_apply, h2, ite_false]
    simp only [hrw]
  · rw [splice_eq_zero_of_block_lt_add R (twistedTuple G q x 0 p)
      (F (subword R x p d)) (by omega), TensorProduct.zero_tmul,
      TensorProduct.zero_tmul]

/-- Blocks collapsed in the right half match the twisted co-Leibniz term, after reindexing the
absolute block position through the triangle identity. -/
private theorem sum_subword_twistedTuple_tmul_splice_eq (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) {n : ℕ} (x : Fin n → M) :
    ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
      ∑ c ∈ Finset.range (p + 1),
        subword R (twistedTuple G q x 0 p) 0 c ⊗ₜ[R]
          splice R (twistedTuple G q x 0 p) c (n - c) (p - c) d (F (subword R x p d)) =
    ∑ c ∈ Finset.range n, ∑ p ∈ Finset.range n, ∑ d ∈ Finset.range (n + 1),
      subword R (twistedTuple G q x 0 c) 0 c ⊗ₜ[R]
        splice R (twistedTuple G q x c p) c (n - c) p d
          (F (subword R x (c + p) d)) := by
  have hg : ∀ c p : ℕ, n ≤ c + p →
      (∑ d ∈ Finset.range (n + 1),
          subword R (twistedTuple G q x 0 c) 0 c ⊗ₜ[R]
            splice R (twistedTuple G q x c p) c (n - c) p d
              (F (subword R x (c + p) d))) = 0 :=
    fun c p hp ↦ sum_tmul_splice_eq_zero R (twistedTuple G q x c p)
      (subword R (twistedTuple G q x 0 c) 0 c) (fun d => F (subword R x (c + p) d)) hp
  rw [(sum_range_triangle n _ hg).symm]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ Finset.range n) ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP ↦ Finset.sum_congr rfl fun c hc ↦
    Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Finset.mem_range] at hP hc
  have hcp : c + (P - c) = P := by omega
  have hl := subword_twistedTuple_congr (G := G) (q := q) (x := x) (m := P) (c := c)
    (by omega) (by omega)
  have hbF : subword R x (c + (P - c)) d = subword R x P d := by
    rw [hcp]
  have hr := splice_twistedTuple_congr (G := G) (q := q) (x := x) (b := n - c) (c := c)
    (p := P - c) (d := d) (hab := by omega)
  rw [hcp] at hr
  rw [← hbF, hl, hr]

/-- The graded Taylor expansion of any linear map `F` from tensor words to letters is a
`q`-twisted coderivation: the signed analogue of `isCoderivation_coderiv`.  The twist of the
letters preceding each collapsed block produces exactly the Koszul sign `(-1)^(q * |left half|)`
of the co-Leibniz rule, so the identity holds for an arbitrary `F`, homogeneous or not. -/
@[simp]
theorem ReducedTensorWords.isGradedCoderivation_gradedCoderiv (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    IsGradedCoderivation G q (gradedCoderiv G F q) := by
  refine linearMap_ext R M fun n x ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply]
  rw [of_tprod_eq_subword R n.property x, deconcatenation_gradedCoderiv_subword_eq,
    coLeibniz_gradedCoderiv_subword_eq, add_comm, sum_splice_tmul_subword_twistedTuple_eq,
    sum_subword_twistedTuple_tmul_splice_eq]


/-! ### Determinedness and the correspondence -/

section Letter

open ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The Taylor components of the graded Taylor expansion are the given map: the only summand
leaving a single letter is the one collapsing the whole word, whose preceding twist is empty. -/
@[simp]
theorem ReducedTensorWords.letter_comp_gradedCoderiv (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    letter R M ∘ₗ gradedCoderiv G F q = F := by
  refine linearMap_ext R M fun n x ↦ ?_
  have hn : 0 < n.val := n.property
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [of_tprod_eq_subword R hn x,
    gradedCoderiv_subword G F q x (K := n.val) (le_refl n.val)]
  simp only [map_sum]
  refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
  · intro p _ hp
    refine Finset.sum_eq_zero fun d _ ↦
      letter_splice_eq_zero R (twistedTuple G q x 0 p) _ (by omega)
  · intro hp
    exact absurd hp (by simp [hn])
  · refine (Finset.sum_eq_single n.val ?_ ?_).trans ?_
    · intro d _ hd'
      exact letter_splice_eq_zero R (twistedTuple G q x 0 0) _ (by omega)
    · intro hcon
      exact absurd hcon (by simp)
    · exact letter_splice_self R (twistedTuple G q x 0 0)
        (F (subword R x 0 n)) hn (by omega)

/-- The arity-`n` component of a graded Taylor expansion is the restriction of its defining
Taylor map to words of length `n`. -/
@[simp]
theorem ReducedTensorWords.taylorComponent_gradedCoderiv (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) (n : {n : ℕ // 0 < n}) :
    (gradedCoderiv G F q).taylorComponent n = F ∘ₗ of R M n := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.taylorComponent_apply, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (letter R M), letter_comp_gradedCoderiv]

/-- A graded coderivation whose letter component raises degrees by `r` raises degrees by `r`:
being determined by its letter component, it inherits homogeneity from it. The twist parameter
`q` of the co-Leibniz identity is independent of this shift. -/
theorem ReducedTensorWords.IsGradedCoderivation.isHomogeneous {G : InternalGrading R M ℤ}
    {q r : ℤ} {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsGradedCoderivation G q b)
    (hhom : LinearMap.IsHomogeneous (letter R M ∘ₗ b) (gradedPiece G) (fun e => G.piece e) r) :
    LinearMap.IsHomogeneous b (gradedPiece G) (gradedPiece G) r := by
  rw [IsGradedCoderivation.eq_of_letter_comp_eq hb (isGradedCoderivation_gradedCoderiv G
    (letter R M ∘ₗ b) q) (letter_comp_gradedCoderiv G (letter R M ∘ₗ b) q).symm]
  exact isHomogeneous_gradedCoderiv G (letter R M ∘ₗ b) q r hhom

end Letter

/-! ### Squares of anticommuting graded coderivations -/

/-- The square of a graded coderivation anticommuting with the letterwise Koszul twist is an
ordinary coderivation.  The anticommutation relation expresses oddness when `q` is odd.  For even
`q`, the twist is the identity and the hypothesis instead reduces to `b + b = 0`. -/
theorem ReducedTensorWords.IsGradedCoderivation.isCoderivation_comp_self
    {G : InternalGrading R M ℤ} {q : ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsGradedCoderivation G q b)
    (hodd : b ∘ₗ ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q) +
        ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q) ∘ₗ b = 0) :
    IsCoderivation R (b ∘ₗ b) := by
  rw [isCoderivation_iff]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [hb.deconcatenation_apply (b z), hb.deconcatenation_apply z]
  have hτ : ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q) ∘ₗ
      ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q) = LinearMap.id := by
    rw [← ReducedTensorWords.map_comp, InternalGrading.koszulTwist_comp_self,
      ReducedTensorWords.map_id]
  have h := LinearMap.congr_fun
    (LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self_of_comp_self_eq_id b
      (ReducedTensorWords.map (R := R) (InternalGrading.koszulTwist G q)) b hτ hodd)
    (deconcatenation R M z)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add] at h ⊢
  rw [← h]
  abel

/-! ### Twist parameter zero -/

/-- A `0`-twisted graded coderivation is a coderivation: the twist of parameter zero is the
identity, so the Koszul sign drops out of the co-Leibniz rule. -/
theorem ReducedTensorWords.IsGradedCoderivation.isCoderivation {G : InternalGrading R M ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsGradedCoderivation G 0 b) : IsCoderivation R b := by
  rw [isCoderivation_iff]
  have heq := hb
  simp only [IsGradedCoderivation] at heq
  rw [InternalGrading.koszulTwist_zero, ReducedTensorWords.map_id, LinearMap.rTensor_id,
    LinearMap.comp_id, ← LinearMap.add_comp] at heq
  exact heq

/-- A coderivation is a graded coderivation of every even twist parameter, since the Koszul twist
of an even parameter is the identity. -/
theorem ReducedTensorWords.IsCoderivation.isGradedCoderivation_two_mul (G : InternalGrading R M ℤ)
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsCoderivation R b) (q : ℤ) : IsGradedCoderivation G (2 * q) b := by
  rw [isCoderivation_iff] at hb
  simp only [IsGradedCoderivation]
  rw [hb, InternalGrading.koszulTwist_two_mul, ReducedTensorWords.map_id, LinearMap.rTensor_id,
    LinearMap.comp_id, ← LinearMap.add_comp]

/-- A coderivation is a `0`-twisted graded coderivation. -/
theorem ReducedTensorWords.IsCoderivation.isGradedCoderivation (G : InternalGrading R M ℤ)
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsCoderivation R b) : IsGradedCoderivation G 0 b := by
  simpa using hb.isGradedCoderivation_two_mul G 0

/-- At twist parameter zero the graded Taylor expansion is the ungraded one. -/
@[simp]
theorem ReducedTensorWords.gradedCoderiv_zero (G : InternalGrading R M ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) :
    gradedCoderiv G F 0 = coderiv R F :=
  IsCoderivation.eq_of_letter_comp_eq
    (isGradedCoderivation_gradedCoderiv G F 0).isCoderivation
    (isCoderivation_coderiv R F)
    (by rw [letter_comp_gradedCoderiv, letter_comp_coderiv])



/-! ### The submodule of graded coderivations -/

/-- The `q`-twisted coderivations of the reduced tensor coalgebra form an `R`-submodule of its
endomorphisms: both sides of the twisted co-Leibniz identity depend linearly on the
endomorphism `b`. Membership is the co-Leibniz condition only; it does not include homogeneity,
and it depends only on the parity of `q`. See `isHomogeneous_gradedCoderiv` and
`IsGradedCoderivation.isHomogeneous` for the degree statement. -/
noncomputable def ReducedTensorWords.gradedCoderivations (G : InternalGrading R M ℤ) (q : ℤ) :
    Submodule R (ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) where
  carrier := {b | IsGradedCoderivation G q b}
  add_mem' {b₁ b₂} hb₁ hb₂ := by
    -- membership in the carrier unfolds to the predicate, which the iff then exposes
    change IsGradedCoderivation G q (b₁ + b₂)
    rw [isGradedCoderivation_iff]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply]
    rw [map_add, hb₁.deconcatenation_apply, hb₂.deconcatenation_apply,
      LinearMap.rTensor_add, LinearMap.lTensor_add]
    simp only [LinearMap.add_apply]
    abel
  zero_mem' := by
    -- membership in the carrier unfolds to the predicate, which the iff then exposes
    change IsGradedCoderivation G q 0
    rw [isGradedCoderivation_iff]
    simp [LinearMap.zero_comp]
  smul_mem' r x hx := by
    -- membership in the carrier unfolds to the predicate, which the iff then exposes
    change IsGradedCoderivation G q (r • x)
    rw [isGradedCoderivation_iff]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply]
    rw [map_smul, hx.deconcatenation_apply, smul_add]

/-- Membership in `gradedCoderivations` is, by definition, being a graded coderivation. -/
@[simp]
theorem ReducedTensorWords.mem_gradedCoderivations (G : InternalGrading R M ℤ) {q : ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M} :
    b ∈ gradedCoderivations G q ↔ IsGradedCoderivation G q b :=
  Iff.rfl

/-- The graded coderivation/Taylor correspondence: a `q`-twisted coderivation (the co-Leibniz
condition, not a homogeneity hypothesis) is determined by its letter component, and every linear
map from tensor words to letters is the letter component of exactly one such coderivation, namely
its graded Taylor expansion `gradedCoderiv G F q`. The carrier depends only on the parity of `q`.
This is the signed analogue of `ReducedTensorWords.coderivEquivTaylor`. -/
noncomputable def ReducedTensorWords.gradedCoderivEquivTaylor (G : InternalGrading R M ℤ) (q : ℤ) :
    gradedCoderivations G q ≃ₗ[R] (ReducedTensorWords R M →ₗ[R] M) where
  toFun b := letter R M ∘ₗ (b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M)
  invFun F := ⟨gradedCoderiv G F q, (mem_gradedCoderivations G).2
    (isGradedCoderivation_gradedCoderiv G F q)⟩
  left_inv b := by
    have hb : IsGradedCoderivation G q
        (b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) :=
      (mem_gradedCoderivations G).1 b.property
    have key : (gradedCoderiv G (letter R M ∘ₗ (b : _)) q :
        ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) =
          (b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) :=
      IsGradedCoderivation.eq_of_letter_comp_eq
        (isGradedCoderivation_gradedCoderiv G (letter R M ∘ₗ (b : _)) q) hb
        (by rw [letter_comp_gradedCoderiv])
    exact Subtype.ext key
  right_inv F := letter_comp_gradedCoderiv G F q
  map_add' b₁ b₂ := LinearMap.comp_add _ _ _
  map_smul' r b := LinearMap.comp_smul _ _ _

/-- The graded coderivation/Taylor equivalence sends a coderivation to its letter component. -/
@[simp]
theorem ReducedTensorWords.gradedCoderivEquivTaylor_apply (G : InternalGrading R M ℤ) (q : ℤ)
    (b : gradedCoderivations G q) :
    gradedCoderivEquivTaylor G q b =
      letter R M ∘ₗ (b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) :=
  by rfl

/-- The inverse of the graded coderivation/Taylor equivalence is the graded Taylor expansion. -/
@[simp]
theorem ReducedTensorWords.gradedCoderivEquivTaylor_symm_apply (G : InternalGrading R M ℤ) (q : ℤ)
    (F : ReducedTensorWords R M →ₗ[R] M) :
    (gradedCoderivEquivTaylor G q).symm F =
      ⟨gradedCoderiv G F q, (mem_gradedCoderivations G).2
        (isGradedCoderivation_gradedCoderiv G F q)⟩ :=
  by rfl

/-- The graded Taylor expansion is additive in the Taylor map. -/
@[simp]
theorem ReducedTensorWords.gradedCoderiv_add (G : InternalGrading R M ℤ)
    (F₁ F₂ : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    gradedCoderiv G (F₁ + F₂) q = gradedCoderiv G F₁ q + gradedCoderiv G F₂ q :=
  congrArg Subtype.val (map_add (gradedCoderivEquivTaylor G q).symm F₁ F₂)

/-- The graded Taylor expansion is `R`-linear in the Taylor map. -/
@[simp]
theorem ReducedTensorWords.gradedCoderiv_smul (G : InternalGrading R M ℤ) (c : R)
    (F : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    gradedCoderiv G (c • F) q = c • gradedCoderiv G F q :=
  congrArg Subtype.val (map_smul (gradedCoderivEquivTaylor G q).symm c F)

/-- The graded Taylor expansion of the zero Taylor map is zero. -/
@[simp]
theorem ReducedTensorWords.gradedCoderiv_zero_left (G : InternalGrading R M ℤ) (q : ℤ) :
    gradedCoderiv G (0 : ReducedTensorWords R M →ₗ[R] M) q = 0 :=
  congrArg Subtype.val (map_zero (gradedCoderivEquivTaylor G q).symm)

/-- The graded Taylor expansion of a finite sum of Taylor maps is the sum of their expansions. -/
@[simp]
theorem ReducedTensorWords.gradedCoderiv_sum {ι : Type*} (G : InternalGrading R M ℤ) (s : Finset ι)
    (F : ι → ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    gradedCoderiv G (∑ i ∈ s, F i) q = ∑ i ∈ s, gradedCoderiv G (F i) q :=
  congrArg Subtype.val (map_sum (gradedCoderivEquivTaylor G q).symm F s) |>.trans
    (Submodule.coe_sum _ _ _)

end GradedCoderiv

/-! ### Graded commutators of graded coderivations -/

section Commutator

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  {G : InternalGrading R M ℤ}

/-- The co-Leibniz identity of a graded coderivation, with both terms written through
`TensorProduct.map`. -/
theorem ReducedTensorWords.IsGradedCoderivation.deconcatenation_comp_eq {q : ℤ}
    {b : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb : IsGradedCoderivation G q b) :
    deconcatenation R M ∘ₗ b =
      (TensorProduct.map b LinearMap.id +
        TensorProduct.map (ReducedTensorWords.map (R := R) (G.koszulTwist q)) b) ∘ₗ
          deconcatenation R M := by
  rw [isGradedCoderivation_iff.mp hb, LinearMap.add_comp, LinearMap.rTensor_def,
    LinearMap.lTensor_comp_rTensor]

/-- Deconcatenation after a composite of two graded coderivations: the four terms of the
expansion of the product of the two co-Leibniz rules. -/
private theorem ReducedTensorWords.IsGradedCoderivation.deconcatenation_comp_comp_eq {p q : ℤ}
    {b₁ b₂ : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb₁ : IsGradedCoderivation G p b₁) (hb₂ : IsGradedCoderivation G q b₂) :
    deconcatenation R M ∘ₗ b₁ ∘ₗ b₂ =
      (TensorProduct.map (b₁ ∘ₗ b₂) LinearMap.id +
        TensorProduct.map (b₁ ∘ₗ ReducedTensorWords.map (R := R) (G.koszulTwist q)) b₂ +
        TensorProduct.map (ReducedTensorWords.map (R := R) (G.koszulTwist p) ∘ₗ b₂) b₁ +
        TensorProduct.map (ReducedTensorWords.map (R := R) (G.koszulTwist (p + q)))
          (b₁ ∘ₗ b₂)) ∘ₗ deconcatenation R M := by
  rw [← LinearMap.comp_assoc, hb₁.deconcatenation_comp_eq, LinearMap.comp_assoc,
    hb₂.deconcatenation_comp_eq, ← LinearMap.comp_assoc, ← G.koszulTwist_comp,
    ReducedTensorWords.map_comp]
  congr 1
  simp only [LinearMap.add_comp, LinearMap.comp_add, ← TensorProduct.map_comp, LinearMap.id_comp,
    LinearMap.comp_id]
  abel

/-- **The graded commutator of graded coderivations is a graded coderivation.**  If `b₁` and `b₂`
are graded coderivations of twist parameters `p` and `q`, homogeneous of the degrees `p` and `q`,
then `b₁ ∘ b₂ - (-1)^(p * q) • b₂ ∘ b₁` is a graded coderivation of twist parameter `p + q`. -/
theorem ReducedTensorWords.IsGradedCoderivation.comp_sub_smul_comp {p q : ℤ}
    {b₁ b₂ : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M}
    (hb₁ : IsGradedCoderivation G p b₁)
    (hh₁ : LinearMap.IsHomogeneous b₁ (gradedPiece G) (gradedPiece G) p)
    (hb₂ : IsGradedCoderivation G q b₂)
    (hh₂ : LinearMap.IsHomogeneous b₂ (gradedPiece G) (gradedPiece G) q) :
    IsGradedCoderivation G (p + q) (b₁ ∘ₗ b₂ - negOnePowCast R (p * q) • (b₂ ∘ₗ b₁)) := by
  -- Cache the additive group instances of `T` and `T ⊗ T`: without them, instance synthesis fails
  -- to find the additive group structure on linear maps into `T ⊗ T`.
  let : AddCommGroup (ReducedTensorWords R M) := inferInstance
  let : AddCommGroup (ReducedTensorWords R M ⊗[R] ReducedTensorWords R M) := inferInstance
  rw [isGradedCoderivation_iff, LinearMap.comp_sub, LinearMap.comp_smul,
    hb₁.deconcatenation_comp_comp_eq hb₂, hb₂.deconcatenation_comp_comp_eq hb₁, add_comm q p,
    hh₂.map_koszulTwist_comp p, hh₁.map_koszulTwist_comp q, ← negOnePowCast_eq_intCast,
    ← negOnePowCast_eq_intCast, mul_comm q p, LinearMap.rTensor_def,
    LinearMap.lTensor_comp_rTensor]
  let B := TensorProduct.mapBilinear (RingHom.id R) (ReducedTensorWords R M)
    (ReducedTensorWords R M) (ReducedTensorWords R M) (ReducedTensorWords R M)
  have hl (f g h : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) :
      TensorProduct.map (f - g) h = TensorProduct.map f h - TensorProduct.map g h :=
    B.map_sub₂ f g h
  have hr (f g h : ReducedTensorWords R M →ₗ[R] ReducedTensorWords R M) :
      TensorProduct.map h (f - g) = TensorProduct.map h f - TensorProduct.map h g :=
    (B h).map_sub f g
  simp only [hl, hr, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    LinearMap.sub_comp, LinearMap.add_comp, LinearMap.smul_comp, smul_add, smul_smul,
    ← negOnePowCast_add, ← two_mul, negOnePowCast_two_mul, one_smul]
  abel

end Commutator

end TauCeti
