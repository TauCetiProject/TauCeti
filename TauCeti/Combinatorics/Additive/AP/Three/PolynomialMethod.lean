/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Basic
import TauCeti.Combinatorics.Additive.Polynomial.CrootLevPach
import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Bounds
import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Finrank
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# The polynomial method for three-term progressions and cap sets

This file proves the Ellenberg–Gijswijt theorem for finite vector spaces `V` over arbitrary finite
fields `F` of cardinality `q = Nat.card F`, the resulting bound for `ThreeAPFree` subsets `A ⊆ V`,
the exponential Ellenberg–Gijswijt bound over `F`, and its specialization to cap sets in finite
`ZMod 3`-vector spaces, with the explicit base `2.756`.

## Main results

* `Finset.card_le_three_mul_monomialCount`: the Ellenberg–Gijswijt theorem.
* `Finset.card_le_three_mul_monomialCount_of_threeAPFree`: the monomial-count bound for subsets of
  a finite `F`-vector space `V` free of nontrivial three-term progressions.
* `Finset.card_le_three_mul_sum_pow_pow_div`: the exponential Ellenberg–Gijswijt bound over `F`.
* `Finset.card_le_three_mul_one_add_add_sq_pow_div_of_threeAPFree`: the exponential cap set bound
  for subsets of a finite `ZMod 3`-vector space `V` free of nontrivial three-term progressions.
* `Finset.card_le_three_mul_pow_of_threeAPFree_of_one_add_add_sq_pow_le`: such a subset has at
  most `3 * c ^ d` elements, where `d` is the dimension of `V`, whenever
  `(1 + x + x ^ 2) ^ 3 ≤ c ^ 3 * x ^ 2` (that is, `1 + x + x ^ 2 ≤ c * x ^ (2 / 3)`) for some
  `x > 0`.
* `Finset.card_le_three_mul_two_point_seven_five_six_pow_of_threeAPFree`: such a subset has at most
  `3 * 2.756 ^ d` elements, where `d` is the dimension of `V`.

## References

* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343; arXiv:1605.09223v1, Theorem 4 and Corollary 5.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023 (author's June 18, 2024 version), Lemma 6.5.7 and Remark 6.5.8.
-/

noncomputable section

public section

open Finset TauCeti.Combinatorics.Additive.Polynomial

namespace TauCeti

/-! ### The Ellenberg–Gijswijt theorem -/

section EllenbergGijswijt

private lemma exists_poly_vanish_outside_image {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {n : ℕ} (A : Finset (Fin n → F)) {γ : F} (hγ : γ ≠ 0) (d : ℕ) :
    ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
      (∀ x ∉ A.image (fun a => -γ • a), MvPolynomial.eval x P = 0) ∧
      monomialCount (Nat.card F) n d - (Nat.card F ^ n - #A) ≤
        #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} := by
  have hq : 0 < Nat.card F := Nat.card_pos
  let W := MvPolynomial.restrictDegree (Fin n) F (Nat.card F - 1) ⊓
    MvPolynomial.restrictTotalDegree (Fin n) F d
  let S : Finset (Fin n → F) := A.image (-γ • ·)
  obtain ⟨P, hPW, hvan, hcard⟩ :=
    W.exists_mem_forall_notMem_eval_eq_zero_and_finrank_sub_le_card_filter_ne_zero inf_le_left S
  have hS : Nat.card F ^ Nat.card (Fin n) - #S = Nat.card F ^ n - #A := by
    rw [Nat.card_fin,
      card_image_of_injective A (smul_right_injective (Fin n → F) (neg_ne_zero.mpr hγ))]
  have hdim : Module.finrank F W = monomialCount (Nat.card F) n d := by
    simpa [Nat.card_fin] using
      finrank_restrictDegree_inf_restrictTotalDegree_eq_monomialCount (Fin n) F hq d
  have hcard_image : #{x ∈ S | MvPolynomial.eval x P ≠ 0} ≤
      #{a ∈ A | MvPolynomial.eval (-γ • a) P ≠ 0} := by
    simpa only [S, filter_image] using card_image_le
  refine ⟨P, (MvPolynomial.mem_restrictTotalDegree (σ := Fin n) (m := d) P).mp hPW.2, hvan, ?_⟩
  rw [hdim, hS] at hcard
  exact hcard.trans hcard_image

private lemma eq_of_threeAPFree_of_add_add_neg_two_smul_eq_zero {F M : Type*} [Ring F]
    [AddCommGroup M] [Module F M] {A : Set M} (hA : ThreeAPFree A)
    {a₁ a₂ a₃ : M} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (h0 : (1 : F) • a₁ + (1 : F) • a₂ + (-2 : F) • a₃ = 0) : a₁ = a₂ ∧ a₂ = a₃ := by
  have h12 : a₁ + a₂ = a₃ + a₃ := by
    simp only [one_smul, neg_smul, two_smul F a₃, ← sub_eq_add_neg] at h0
    exact eq_of_sub_eq_zero h0
  have h13 : a₁ = a₃ := hA ha₁ ha₃ ha₂ h12
  have h23 : a₂ = a₃ := (hA.eq_right ha₁ ha₃ ha₂ h12).symm
  exact ⟨h13.trans h23.symm, h23⟩

private lemma card_le_three_mul_monomialCount_fun {F : Type*} [Field F] [Finite F] {n : ℕ}
    (A : Finset (Fin n → F)) {α β γ : F} (hsum : α + β + γ = 0)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, α • a₁ + β • a₂ + γ • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃) :
    #A ≤ 3 * monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
  classical
  have hq : 0 < Nat.card F := Nat.card_pos
  have hq_real : (1 : ℝ) ≤ Nat.card F := by exact_mod_cast hq
  by_cases hγ : γ = 0
  · have hsub : (A : Set (Fin n → F)).Subsingleton := fun a ha b hb => by
      have hαβ : α + β = 0 := by linear_combination hsum - hγ
      have h0 : α • b + β • b + γ • a = 0 := by
        simp [← add_smul, hαβ, hγ]
      exact (hA b hb b hb a ha h0).2.symm
    have hA1 : #A ≤ 1 := Finset.card_le_one.mpr hsub
    have hm1 : 1 ≤ monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) :=
      (monomialCount_eq_one_of_lt_one hq le_rfl one_pos).symm.trans_le
        (monomialCount_mono _ _ (by positivity))
    omega
  · let D : ℝ := 2 * ((Nat.card F : ℝ) - 1) * n / 3
    let d : ℕ := Nat.floor D
    have hD0 : 0 ≤ D := by dsimp only [D]; positivity
    obtain ⟨P, hPdeg, hvan_out, hlow⟩ := exists_poly_vanish_outside_image A hγ d
    have hvan : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → MvPolynomial.eval (α • a + β • b) P = 0 := by
      intro a ha b hb hab
      refine hvan_out _ ?_
      rw [mem_image]
      rintro ⟨c, hc, hceq⟩
      exact hab (hA a ha b hb c hc (by rw [← hceq, neg_smul, neg_add_cancel])).1
    have hhigh := A.card_filter_eval_ne_zero_le_two_mul_monomialCount hsum P hvan
    rw [Nat.card_fin] at hhigh
    have hAq : #A ≤ Nat.card F ^ n :=
      A.card_le_natCard.trans_eq (by rw [Nat.card_fun, Nat.card_fin])
    have hm1 : monomialCount (Nat.card F) n ((P.totalDegree : ℝ) / 2) ≤
        monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) :=
      monomialCount_mono _ _ (by
        have hP' : (P.totalDegree : ℝ) ≤ d := by exact_mod_cast hPdeg
        have := Nat.floor_le hD0; dsimp only [D] at this; linarith)
    have hm2 : Nat.card F ^ n - monomialCount (Nat.card F) n d ≤
        monomialCount (Nat.card F) n (((Nat.card F : ℝ) - 1) * n / 3) := by
      rw [monomialCount_natFloor hD0]
      exact (pow_sub_monomialCount_le _ n D).trans
        (monomialCount_mono _ _ (by dsimp only [D]; linarith))
    omega

/-- The Ellenberg–Gijswijt theorem: over a finite field `F` of cardinality `q = Nat.card F`, let
`V` be a finite `F`-vector space, let `A ⊆ V`, and let `α + β + γ = 0`. If the only solutions of
`α • a₁ + β • a₂ + γ • a₃ = 0` in `A³` have `a₁ = a₂ = a₃`, then
`#A ≤ 3 * monomialCount q (Module.finrank F V) (((q : ℝ) - 1) * Module.finrank F V / 3)`. -/
theorem _root_.Finset.card_le_three_mul_monomialCount {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] (A : Finset V) {α β γ : F} (hsum : α + β + γ = 0)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, α • a₁ + β • a₂ + γ • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃) :
    #A ≤ 3 * monomialCount (Nat.card F) (Module.finrank F V)
      (((Nat.card F : ℝ) - 1) * Module.finrank F V / 3) := by
  have : Module.Finite F V := Module.finite_iff_finite.mpr inferInstance
  let e : V ≃ₗ[F] Fin (Module.finrank F V) → F := (Module.finBasis F V).equivFun
  let B : Finset (Fin (Module.finrank F V) → F) := A.map e.toEquiv.toEmbedding
  have hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
      α • b₁ + β • b₂ + γ • b₃ = 0 → b₁ = b₂ ∧ b₂ = b₃ := by
    intro b₁ hb₁ b₂ hb₂ b₃ hb₃ h0
    obtain ⟨a₁, ha₁, rfl⟩ := mem_map.mp hb₁
    obtain ⟨a₂, ha₂, rfl⟩ := mem_map.mp hb₂
    obtain ⟨a₃, ha₃, rfl⟩ := mem_map.mp hb₃
    have h0' : α • a₁ + β • a₂ + γ • a₃ = 0 := e.injective (by simpa using h0)
    obtain ⟨h12, h23⟩ := hA a₁ ha₁ a₂ ha₂ a₃ ha₃ h0'
    exact ⟨congrArg e h12, congrArg e h23⟩
  simpa only [B, card_map] using card_le_three_mul_monomialCount_fun B hsum hB

/-- The bound for subsets `A ⊆ V` of a finite `F`-vector space free of nontrivial three-term
progressions over a finite field `F` of cardinality `q = Nat.card F`, the case `α = β = 1`,
`γ = -2` of `Finset.card_le_three_mul_monomialCount`:
`#A ≤ 3 * monomialCount q (Module.finrank F V) (((q : ℝ) - 1) * Module.finrank F V / 3)`. -/
theorem _root_.Finset.card_le_three_mul_monomialCount_of_threeAPFree {F V : Type*} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [Finite V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) :
    #A ≤ 3 * monomialCount (Nat.card F) (Module.finrank F V)
      (((Nat.card F : ℝ) - 1) * Module.finrank F V / 3) :=
  A.card_le_three_mul_monomialCount (α := 1) (β := 1) (γ := -2) (by ring)
    fun _ ha₁ _ ha₂ _ ha₃ => eq_of_threeAPFree_of_add_add_neg_two_smul_eq_zero hA ha₁ ha₂ ha₃

end EllenbergGijswijt

/-! ### Exponential cap set bounds -/

/-- Exponential Ellenberg–Gijswijt bound over a finite field `F` of cardinality `q = Nat.card F`:
for a finite `F`-vector space `V`, `A ⊆ V`, and scalars with `α + β + γ = 0`, if the only solutions
of `α • a₁ + β • a₂ + γ • a₃ = 0` in `A³` have `a₁ = a₂ = a₃`, then for every `x > 0`,
`#A ≤ 3 * (∑ j : Fin q, x ^ (j : ℕ)) ^ d / x ^ (((q : ℝ) - 1) * d / 3)` where
`d = Module.finrank F V`. -/
theorem _root_.Finset.card_le_three_mul_sum_pow_pow_div {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] (A : Finset V) {α β γ : F} (hsum : α + β + γ = 0)
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, α • a₁ + β • a₂ + γ • a₃ = 0 → a₁ = a₂ ∧ a₂ = a₃)
    {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (∑ j : Fin (Nat.card F), x ^ (j : ℕ)) ^ Module.finrank F V /
      x ^ (((Nat.card F : ℝ) - 1) * Module.finrank F V / 3) := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (Nat.card_pos (α := F)))
  have hpos : 0 < x ^ (((q : ℝ) - 1) * n / 3) := Real.rpow_pos_of_pos hx _
  rw [le_div_iff₀ hpos]
  have hEG : (#A : ℝ) ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) := by
    exact_mod_cast A.card_le_three_mul_monomialCount hsum hA
  calc (#A : ℝ) * x ^ (((q : ℝ) - 1) * n / 3)
      ≤ 3 * (monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
          x ^ (((q : ℝ) - 1) * n / 3) := mul_le_mul_of_nonneg_right hEG hpos.le
    _ = 3 * ((monomialCount q n (((q : ℝ) - 1) * n / 3) : ℝ) *
          x ^ (((q : ℝ) - 1) * n / 3)) := by ring
    _ ≤ 3 * (∑ j : Fin q, x ^ (j : ℕ)) ^ n :=
        mul_le_mul_of_nonneg_left (monomialCount_mul_rpow_le_of_le_sub_one_mul_div_two q n
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith) hx.le) (by norm_num)

/-- The exponential cap set bound in a finite `ZMod 3`-vector space `V`: for every `x > 0`, a
subset `A ⊆ V` free of nontrivial three-term progressions satisfies
`#A ≤ 3 * (1 + x + x ^ 2) ^ d / x ^ ((2 * d : ℝ) / 3)` where `d = Module.finrank (ZMod 3) V`. -/
theorem _root_.Finset.card_le_three_mul_one_add_add_sq_pow_div_of_threeAPFree {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [Finite V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) {x : ℝ} (hx : 0 < x) :
    (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ Module.finrank (ZMod 3) V /
      x ^ ((2 * Module.finrank (ZMod 3) V : ℝ) / 3) := by
  have h := A.card_le_three_mul_sum_pow_pow_div (α := (1 : ZMod 3)) (β := 1) (γ := -2) (by ring)
    (fun _ ha₁ _ ha₂ _ ha₃ => eq_of_threeAPFree_of_add_add_neg_two_smul_eq_zero hA ha₁ ha₂ ha₃) hx
  have hexp : ((3 : ℝ) - 1) * Module.finrank (ZMod 3) V / 3 =
      (2 * Module.finrank (ZMod 3) V : ℝ) / 3 := by ring
  rw [Nat.card_zmod] at h
  simpa [Fin.sum_univ_three, hexp] using h

/-- The cap set bound with an explicit base `c`: if `x > 0` and
`(1 + x + x ^ 2) ^ 3 ≤ c ^ 3 * x ^ 2` (the cube of `1 + x + x ^ 2 ≤ c * x ^ (2 / 3)`), then a
subset `A ⊆ V` of a finite `ZMod 3`-vector space `V` free of nontrivial three-term progressions
satisfies `#A ≤ 3 * c ^ d` where `d = Module.finrank (ZMod 3) V`. -/
theorem _root_.Finset.card_le_three_mul_pow_of_threeAPFree_of_one_add_add_sq_pow_le {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [Finite V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) {x c : ℝ} (hx : 0 < x)
    (hc : (1 + x + x ^ 2) ^ 3 ≤ c ^ 3 * x ^ 2) :
    (#A : ℝ) ≤ 3 * c ^ Module.finrank (ZMod 3) V := by
  set n := Module.finrank (ZMod 3) V
  set y := x ^ ((2 : ℝ) / 3) with hy
  have hy0 : 0 < y := by positivity
  have hy3 : y ^ 3 = x ^ 2 := by
    rw [hy, ← Real.rpow_mul_natCast hx.le]
    norm_num
  have hc0 : 0 < c := by
    refine (Odd.pow_pos_iff (by decide : Odd 3)).mp (pos_of_mul_pos_left ?_ (sq_nonneg x))
    exact lt_of_lt_of_le (by positivity) hc
  have hcy : 1 + x + x ^ 2 ≤ c * y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) three_ne_zero).mp
      (by rwa [mul_pow, hy3])
  have hpow : x ^ ((2 * n : ℝ) / 3) = y ^ n := by
    rw [hy, ← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  calc (#A : ℝ) ≤ 3 * (1 + x + x ^ 2) ^ n / x ^ ((2 * n : ℝ) / 3) :=
        A.card_le_three_mul_one_add_add_sq_pow_div_of_threeAPFree hA hx
    _ = 3 * ((1 + x + x ^ 2) / y) ^ n := by rw [hpow, mul_div_assoc, ← div_pow]
    _ ≤ 3 * c ^ n := by
        gcongr
        exact (div_le_iff₀ hy0).mpr hcy

/-- The numerical cap set bound in a finite `ZMod 3`-vector space `V`: a subset `A ⊆ V` free of
nontrivial three-term progressions satisfies `#A ≤ 3 * 2.756 ^ d` where
`d = Module.finrank (ZMod 3) V`. -/
theorem _root_.Finset.card_le_three_mul_two_point_seven_five_six_pow_of_threeAPFree {V : Type*}
    [AddCommGroup V] [Module (ZMod 3) V] [Finite V] (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) :
    (#A : ℝ) ≤ 3 * 2.756 ^ Module.finrank (ZMod 3) V := by
  -- At `x = 3 / 5` the base `(1 + x + x ^ 2) / x ^ (2 / 3)` is `2.7552…`, just below `2.756`.
  exact A.card_le_three_mul_pow_of_threeAPFree_of_one_add_add_sq_pow_le hA (x := 3 / 5)
    (by norm_num) (by norm_num)

end TauCeti
