/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
import Mathlib.Algebra.Order.Star.Unitization
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.Module.Self
import TauCeti.Analysis.CStarAlgebra.State.Separation

/-!
# Tomiyama's theorem

Let `A` be a C⋆-algebra, `S` a star subalgebra and `P : A → A` a bounded linear map with range in
`S` that fixes every element of `S`. If `‖P‖ ≤ 1`, then `P` is positive, `P (a x b) = a (P x) b` for
`a, b ∈ S`, and `P` is completely positive (`TauCeti.tomiyama`). Neither `A` nor `S` is assumed to
have a unit, and `S` is automatically norm closed
(`TauCeti.isClosed_of_forall_mem_of_forall_mem_eq`).

As for `TauCeti.CStarConditionalExpectation`, the results are proved for a contractive linear map
`P : A → B` that retracts a star homomorphism `ι : B → A` of C⋆-algebras, `P (ι b) = b`:

* `LinearMap.map_mul_left_of_norm_map_le_of_leftInverse`,
  `LinearMap.map_mul_right_of_norm_map_le_of_leftInverse`: `P` is a `B`-bimodule map;
* `LinearMap.map_nonneg_of_norm_map_le_of_leftInverse`: `P` is positive;
* `CompletelyPositiveMap.ofLeftInverse`: `P` as a completely positive map;
* `TauCeti.CStarConditionalExpectation.ofLeftInverse`: if `A`, `B` and `ι` are unital, then `P` is a
  C⋆-conditional expectation. Conversely conditional expectations are contractive
  (`TauCeti.CStarConditionalExpectation.exists_coe_eq_iff`).

## The proof

The usual proof passes to the second dual, where `S` has many projections. We work in `B` with the
continuous functional calculus instead. The main step is that `c * P u = 0` when `ι c * u = 0`. For
`0 ≤ g ≤ 1` with `ι g * u = 0` and `y = P u`, the vector `z = u + t ι(g y)` satisfies
`‖z‖² ≤ ‖u‖² + t² ‖g y‖²` by orthogonality, while `P z = y + t g y` has norm at least
`(1 + t) ‖g² y‖`. The set of these `g` is closed under square roots, so letting `t → ∞` gives
`g y = 0`.

An element `0 ≤ b ≤ 1` of `B` is the average of `n` elements `e₀, …, eₙ₋₁` with
`eₖ₊₁ eₖ = eₖ₊₁`. By the main step the defects `P (ι eₖ * x) - eₖ * P x` with `k` of a given parity
have orthogonal ranges, so the defect of `b` is `O(n^(-1/2))` for every `n`, hence zero.

## References

* J. Tomiyama, *On the projection of norm one in W⋆-algebras*, Proc. Japan Acad. 33 (1957),
  Theorem 1, pp. 608–609, for positivity and the bimodule property in the unital case.
* F. Hiai, *Concise lectures on selected topics of von Neumann algebras*, arXiv:2004.02383,
  Theorems 6.4 and 6.5.
* J. Peterson, *Notes on von Neumann algebras* (2013), Theorem 6.2.1.
-/

public noncomputable section

open scoped CStarAlgebra ComplexOrder

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

section Orthogonal

/-- Elements with `star x * y = 0` satisfy the Pythagorean inequality. -/
private theorem norm_add_sq_le_of_star_mul_eq_zero {x y : A} (h : star x * y = 0) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  exact CStarModule.norm_add_sq_le_of_inner_eq_zero (A := Aᵐᵒᵖ)
    (by rw [CStarModule.inner_mulOpposite, h, MulOpposite.op_zero])

/-- If the elements `d k` have norm at most `C` and `star (d j) * d k = 0` for `j < k`, then
`‖∑ k < n, d k‖² ≤ n C²`. -/
private theorem norm_sum_range_sq_le {d : ℕ → A} {C : ℝ} (hC : ∀ k, ‖d k‖ ≤ C)
    (hd : ∀ j k, j < k → star (d j) * d k = 0) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, d k‖ ^ 2 ≤ n * C ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (norm_add_sq_le_of_star_mul_eq_zero ?_).trans ?_
    · rw [star_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj ↦ hd j n (Finset.mem_range.1 hj)
    · have := pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
      push_cast
      linarith

end Orthogonal

namespace LinearMap

section Annihilator

variable {P : A →ₗ[ℂ] B} {ι : B →⋆ₙₐ[ℂ] A}

/-- For `0 ≤ g` with `‖g‖ ≤ 1` and `t ≥ 0`, `(1 + t) ‖g² y‖ ≤ ‖y + t g y‖`. -/
private theorem one_add_mul_norm_mul_le [PartialOrder B] [StarOrderedRing B] {g : B} (hg : 0 ≤ g)
    (hg1 : ‖g‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (y : B) :
    (1 + t) * ‖g * g * y‖ ≤ ‖y + t • (g * y)‖ := by
  have hσ (x : ℝ) (hx : x ∈ quasispectrum ℝ g) : 0 ≤ x ∧ x ≤ 1 :=
    ⟨quasispectrum_nonneg_of_nonneg g hg x hx,
      (Real.le_norm_self x).trans ((quasispectrum.norm_le_norm_of_mem hx).trans hg1)⟩
  have hne (x : ℝ) (hx : x ∈ quasispectrum ℝ g) : 1 + t * x ≠ 0 := by
    have := mul_nonneg ht (hσ x hx).1
    positivity
  -- `k` is the function `(1 + t) s² / (1 + t s)` of `g`, which is at most `1` on `[0, 1]`.
  let f : ℝ → ℝ := fun s ↦ (1 + t) * s ^ 2 / (1 + t * s)
  have hf : ContinuousOn f (quasispectrum ℝ g) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) hne
  have _hf0 : f 0 = 0 := by simp [f]
  have hk : ‖cfcₙ f g‖ ≤ 1 := norm_cfcₙ_le fun x hx ↦ by
    obtain ⟨h0, h1⟩ := hσ x hx
    have hx1 : 0 < 1 + t * x := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_one hx1]
    nlinarith [mul_nonneg ht h0, mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg ht
      (mul_nonneg h0 (sub_nonneg.2 h1))]
  have hmul : cfcₙ f g + t • (cfcₙ f g * g) = (1 + t) • (g * g) := by
    calc cfcₙ f g + t • (cfcₙ f g * g)
        = cfcₙ (fun s ↦ f s + t • (f s * s)) g := by
          rw [cfcₙ_add .., cfcₙ_smul .., cfcₙ_mul f (fun s ↦ s) g, cfcₙ_id' ℝ g]
      _ = cfcₙ (fun s ↦ (1 + t) • (s * s)) g := cfcₙ_congr fun x hx ↦ by
          have := hne x hx
          simp only [f, smul_eq_mul]
          field_simp
      _ = (1 + t) • (g * g) := by
          rw [cfcₙ_smul .., cfcₙ_mul (fun s ↦ s) (fun s ↦ s) g, cfcₙ_id' ℝ g]
  calc (1 + t) * ‖g * g * y‖ = ‖cfcₙ f g * (y + t • (g * y))‖ := by
        rw [mul_add, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← add_mul, hmul,
          smul_mul_assoc, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖y + t • (g * y)‖ :=
        (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hk)

/-- The main step, for a positive contraction `f`. -/
private theorem mul_map_eq_zero_of_nonneg [PartialOrder B] [StarOrderedRing B]
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hι : Function.LeftInverse P ι) {f : B} (hf : 0 ≤ f)
    (hf1 : ‖f‖ ≤ 1) {u : A} (hu : ι f * u = 0) : f * P u = 0 := by
  set y := P u
  let s : Set ℝ := {r | ∃ g : B, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ ι g * u = 0 ∧ ‖g * y‖ = r}
  have hs : BddAbove s := by
    refine ⟨‖y‖, ?_⟩
    rintro _ ⟨g, -, hg1, -, rfl⟩
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hg1)
  have hfs : ‖f * y‖ ∈ s := ⟨f, hf, hf1, hu, rfl⟩
  set L := sSup s
  by_contra hne
  have hL : 0 < L := (norm_pos_iff.2 hne).trans_le (le_csSup hs hfs)
  -- For `g = √f'` the estimate for `z = u + t ι(g y)` bounds `‖f' y‖` by `L`.
  have key (t : ℝ) (ht : 0 ≤ t) : ((1 + t) * L) ^ 2 ≤ ‖u‖ ^ 2 + t ^ 2 * L ^ 2 := by
    refine (Real.le_sqrt' (by positivity)).1 <| (le_div_iff₀' (by positivity)).1 <|
      csSup_le ⟨_, hfs⟩ ?_
    rintro _ ⟨f', hf', hf1', hu', rfl⟩
    rw [le_div_iff₀' (by positivity)]
    have hgg : CFC.sqrt f' * CFC.sqrt f' = f' := CFC.sqrt_mul_sqrt_self f'
    have hg0 : 0 ≤ CFC.sqrt f' := CFC.sqrt_nonneg f'
    generalize CFC.sqrt f' = g at hgg hg0
    have hg1 : ‖g‖ ≤ 1 := by
      have := CStarRing.norm_star_mul_self (x := g)
      rw [hg0.isSelfAdjoint.star_eq, hgg] at this
      nlinarith [norm_nonneg g]
    have hgu : ι g * u = 0 := by
      rw [← star_mul_self_eq_zero, star_mul, ← map_star, hg0.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (ι g), ← map_mul, hgg, hu', mul_zero]
    have hgL : ‖g * y‖ ≤ L := le_csSup hs ⟨g, hg0, hg1, hgu, rfl⟩
    have horth : star u * (t • ι (g * y)) = 0 := by
      rw [mul_smul_comm, map_mul, ← mul_assoc]
      nth_rw 1 [← hg0.isSelfAdjoint.star_eq]
      rw [map_star, ← star_mul, hgu, star_zero, zero_mul, smul_zero]
    have hPz : P (u + t • ι (g * y)) = y + t • (g * y) := by
      rw [map_add, LinearMap.map_smul_of_tower, hι]
    refine Real.le_sqrt_of_sq_le ?_
    calc ((1 + t) * ‖f' * y‖) ^ 2 ≤ ‖u + t • ι (g * y)‖ ^ 2 := by
          gcongr
          rw [← hgg]
          exact (one_add_mul_norm_mul_le hg0 hg1 ht y).trans (hPz ▸ hP _)
      _ ≤ ‖u‖ ^ 2 + ‖t • ι (g * y)‖ ^ 2 := norm_add_sq_le_of_star_mul_eq_zero horth
      _ ≤ ‖u‖ ^ 2 + t ^ 2 * L ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          gcongr
          exact (NonUnitalStarAlgHom.norm_apply_le ι _).trans hgL
  have h := key (‖u‖ ^ 2 / L ^ 2) (by positivity)
  have h' : ‖u‖ ^ 2 / L ^ 2 * L ^ 2 = ‖u‖ ^ 2 := div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_nonneg ‖u‖, pow_pos hL 2]

/-- A contractive linear map `P : A → B` retracting `ι : B → A` maps the right annihilator of `ι c`
into the right annihilator of `c`. -/
private theorem mul_map_eq_zero (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hι : Function.LeftInverse P ι) {c : B}
    {u : A} (hu : ι c * u = 0) : c * P u = 0 := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  rcases eq_or_ne c 0 with rfl | hc
  · exact zero_mul _
  -- Apply the previous lemma to `‖c‖⁻² c⋆ c`.
  have h := mul_map_eq_zero_of_nonneg hP hι (f := (‖c‖ ^ 2)⁻¹ • (star c * c)) (u := u)
    (smul_nonneg (by positivity) (star_mul_self_nonneg c)) ?_ ?_
  · rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity), mul_assoc] at h
    rw [← star_mul_self_eq_zero, star_mul, mul_assoc, h, mul_zero]
  · rw [norm_smul, CStarRing.norm_star_mul_self, ← sq, norm_inv, norm_pow, norm_norm]
    exact (inv_mul_cancel₀ (by positivity)).le
  · rw [← Complex.coe_smul, map_smul, map_mul, smul_mul_assoc, mul_assoc, hu, mul_zero, smul_zero]

/-- If `ι h * u = u`, then `h * P u = P u`. -/
private theorem mul_map_eq_self (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hι : Function.LeftInverse P ι) {h : B}
    {u : A} (hu : ι h * u = u) : h * P u = P u := by
  -- `s (1 - h)` annihilates `P u` for every `s`, in particular for `s = (P u - h * P u)⋆`.
  have key (s : B) : s * (P u - h * P u) = 0 := by
    have : (s - s * h) * P u = 0 :=
      mul_map_eq_zero hP hι (by rw [map_sub, map_mul, sub_mul, mul_assoc, hu, sub_self])
    rwa [mul_sub, ← mul_assoc, ← sub_mul]
  exact (sub_eq_zero.1 (star_mul_self_eq_zero.1 (key _))).symm

end Annihilator

section Bimodule

variable {P : A →ₗ[ℂ] B} {ι : B →⋆ₙₐ[ℂ] A}

/-- For self-adjoint contractions `e k` with `e k * e j = e k` for `j < k`, the sum of the first
`2 m` defects `P (ι (e k) * x) - e k * P x` has norm at most `4 √m ‖x‖`. -/
private theorem norm_sum_range_map_mul_sub_le (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hι : Function.LeftInverse P ι) {e : ℕ → B} (hsa : ∀ k, IsSelfAdjoint (e k))
    (he1 : ∀ k, ‖e k‖ ≤ 1) (he : ∀ j k, j < k → e k * e j = e k) (x : A) (m : ℕ) :
    ‖∑ k ∈ Finset.range (2 * m), (P (ι (e k) * x) - e k * P x)‖ ≤ 4 * √m * ‖x‖ := by
  set d : ℕ → B := fun k ↦ P (ι (e k) * x) - e k * P x with hd
  have hnorm (k : ℕ) : ‖d k‖ ≤ 2 * ‖x‖ := by
    have h1 : ‖P (ι (e k) * x)‖ ≤ ‖x‖ := (hP _).trans <| (norm_mul_le _ _).trans <|
      mul_le_of_le_one_left (norm_nonneg _) ((NonUnitalStarAlgHom.norm_apply_le ι _).trans (he1 k))
    have h2 : ‖e k * P x‖ ≤ ‖x‖ := (norm_mul_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (he1 k)).trans (hP x)
    linarith [norm_sub_le (P (ι (e k) * x)) (e k * P x)]
  have he' (j k : ℕ) (hjk : j < k) : e j * e k = e k := by
    simpa [(hsa j).star_eq, (hsa k).star_eq] using congrArg star (he j k hjk)
  -- `e m` annihilates `d j` for `j < m` and fixes `d k` for `m < k`.
  have hleft (j m : ℕ) (hjm : j < m) : e m * d j = 0 := by
    have h := mul_map_eq_zero hP hι (c := e m) (u := x - ι (e j) * x)
      (by rw [mul_sub, ← mul_assoc, ← map_mul, he j m hjm, sub_self])
    rw [map_sub, mul_sub, sub_eq_zero] at h
    rw [hd, mul_sub, ← h, ← mul_assoc, he j m hjm, sub_self]
  have hright (m k : ℕ) (hmk : m < k) : e m * d k = d k := by
    rw [hd, mul_sub, ← mul_assoc, he' m k hmk,
      mul_map_eq_self hP hι (by rw [← mul_assoc, ← map_mul, he' m k hmk])]
  have horth (j k : ℕ) (hjk : j + 1 < k) : star (d j) * d k = 0 := by
    rw [← hright (j + 1) k hjk, ← mul_assoc]
    nth_rw 1 [← (hsa (j + 1)).star_eq]
    rw [← star_mul, hleft j (j + 1) j.lt_succ_self, star_zero, zero_mul]
  have hsum : ∑ k ∈ Finset.range (2 * m), d k =
      ∑ k ∈ Finset.range m, d (2 * k) + ∑ k ∈ Finset.range m, d (2 * k + 1) := by
    rw [← Finset.sum_add_distrib]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, add_assoc]
  have hbound (d' : ℕ → B) (h1 : ∀ k, ‖d' k‖ ≤ 2 * ‖x‖)
      (h2 : ∀ j k, j < k → star (d' j) * d' k = 0) :
      ‖∑ k ∈ Finset.range m, d' k‖ ≤ √m * (2 * ‖x‖) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt m.cast_nonneg]
    exact norm_sum_range_sq_le h1 h2 m
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  linarith [hbound (fun k ↦ d (2 * k)) (fun k ↦ hnorm _) fun j k h ↦ horth _ _ (by lia),
    hbound (fun k ↦ d (2 * k + 1)) (fun k ↦ hnorm _) fun j k h ↦ horth _ _ (by lia)]

/-- For `0 ≤ b ≤ 1` there are self-adjoint contractions `e k` with sum `n b` over `k < n`, and
`e k * e j = e k` for `j < k`. They are the functions `min (n s) (k + 1) - min (n s) k` of `b`. -/
private theorem exists_sum_range_eq_smul [PartialOrder B] [StarOrderedRing B] {b : B} (hb : 0 ≤ b)
    (hb1 : ‖b‖ ≤ 1) (n : ℕ) :
    ∃ e : ℕ → B, (∀ k, IsSelfAdjoint (e k)) ∧ (∀ k, ‖e k‖ ≤ 1) ∧
      (∀ j k, j < k → e k * e j = e k) ∧ ∑ k ∈ Finset.range n, e k = n • b := by
  have hσ (x : ℝ) (hx : x ∈ quasispectrum ℝ b) : 0 ≤ x ∧ x ≤ 1 :=
    ⟨quasispectrum_nonneg_of_nonneg b hb x hx,
      (Real.le_norm_self x).trans ((quasispectrum.norm_le_norm_of_mem hx).trans hb1)⟩
  let f : ℕ → ℝ → ℝ := fun k s ↦ min (n * s) (k + 1 : ℕ) - min (n * s) k
  have hf (k : ℕ) : Continuous (f k) := by fun_prop
  have hf0 (k : ℕ) : f k 0 = 0 := by
    simp only [f, mul_zero]
    rw [min_eq_left (Nat.cast_nonneg _), min_eq_left (Nat.cast_nonneg _), sub_zero]
  refine ⟨fun k ↦ cfcₙ (f k) b, fun k ↦ IsSelfAdjoint.cfcₙ, fun k ↦ norm_cfcₙ_le fun x _ ↦ ?_,
    fun j k hjk ↦ ?_, ?_⟩
  · have h1 : min (n * x) k ≤ min (n * x) (k + 1 : ℕ) := min_le_min_left _ (by simp)
    have h2 : min (n * x) (k + 1 : ℕ) ≤ min (n * x) k + 1 := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by simp)
    rw [Real.norm_of_nonneg (sub_nonneg.2 h1)]
    linarith
  · rw [← cfcₙ_mul (f k) (f j) b (hf k).continuousOn (hf0 k) (hf j).continuousOn (hf0 j)]
    refine cfcₙ_congr fun x _ ↦ ?_
    have hjk' : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
    rcases le_total (n * x) k with h | h
    · -- to the left of `k / n` the function `f k` vanishes
      have hk : f k x = 0 := by
        simp only [f]
        rw [min_eq_left h, min_eq_left (h.trans (by simp)), sub_self]
      rw [hk, zero_mul]
    · -- to the right of `k / n` the function `f j` is `1`
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ n * x := hjk'.trans h
      have hj : f j x = 1 := by
        simp only [f]
        rw [min_eq_right h1, min_eq_right (le_trans (by simp) h1)]
        simp
      rw [hj, mul_one]
  · rw [← cfcₙ_sum f b _ (fun k _ ↦ (hf k).continuousOn) (fun k _ ↦ hf0 k),
      ← Nat.cast_smul_eq_nsmul ℝ n b, ← cfcₙ_const_mul_id (n : ℝ) b]
    refine cfcₙ_congr fun x hx ↦ ?_
    have hx0 : 0 ≤ (n : ℝ) * x := mul_nonneg n.cast_nonneg (hσ x hx).1
    have hxn : (n : ℝ) * x ≤ n := mul_le_of_le_one_right n.cast_nonneg (hσ x hx).2
    simp only [Finset.sum_apply, f]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ min (n * x) (k : ℝ)), min_eq_left hxn, Nat.cast_zero,
      min_eq_right hx0, sub_zero]

/-- **Contractive retractions are left module maps.** Let `ι : B → A` be a star homomorphism of
C⋆-algebras and `P : A → B` a linear map which does not increase norms, with `P (ι b) = b` for all
`b`. Then `P (ι b * a) = b * P a`. -/
theorem map_mul_left_of_norm_map_le_of_leftInverse (hP : ∀ a, ‖P a‖ ≤ ‖a‖)
    (hι : Function.LeftInverse P ι) (b : B) (a : A) : P (ι b * a) = b * P a := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  have hb : b ∈ Submodule.span ℂ ({x : B | 0 ≤ x} ∩ Metric.closedBall 0 1) := by
    rw [CStarAlgebra.span_nonneg_inter_closedBall one_pos]
    trivial
  induction hb using Submodule.span_induction with
  | zero => simp
  | add b c _ _ hb hc => rw [map_add, add_mul, map_add, hb, hc, add_mul]
  | smul r b _ hb => rw [map_smul, smul_mul_assoc, map_smul, hb, smul_mul_assoc]
  | mem b hb =>
    obtain ⟨hb0, hb1⟩ := hb
    rw [mem_closedBall_zero_iff] at hb1
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    -- The defect of `b` is the average of the defects of `e 0, …, e (2 m - 1)`.
    have key (m : ℕ) (hm : 0 < m) : ‖P (ι b * a) - b * P a‖ ≤ 2 * ‖a‖ * (√m)⁻¹ := by
      obtain ⟨e, hsa, he1, he, hsum⟩ := exists_sum_range_eq_smul hb0 hb1 (2 * m)
      have h := norm_sum_range_map_mul_sub_le hP hι hsa he1 he a m
      rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, hsum,
        map_nsmul, smul_mul_assoc, smul_mul_assoc, map_nsmul, ← smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
      have hm' : (0 : ℝ) < √m := Real.sqrt_pos.2 (by exact_mod_cast hm)
      have hsq : √(m : ℝ) * √m = m := Real.mul_self_sqrt m.cast_nonneg
      rw [← div_eq_mul_inv, le_div_iff₀ hm']
      refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hm')
      push_cast at h
      calc 2 * √(m : ℝ) * (‖P (ι b * a) - b * P a‖ * √m)
          = 2 * (√(m : ℝ) * √m) * ‖P (ι b * a) - b * P a‖ := by ring
        _ ≤ 4 * √m * ‖a‖ := by rwa [hsq]
        _ = 2 * √m * (2 * ‖a‖) := by ring
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * ‖a‖ * (√(m : ℝ))⁻¹) .atTop (nhds (2 * ‖a‖ * 0)) :=
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul _
    rw [mul_zero] at hlim
    exact ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, key⟩)

/-- **Contractive retractions are right module maps**: in the situation of
`LinearMap.map_mul_left_of_norm_map_le_of_leftInverse`, `P (a * ι b) = P a * b`. -/
theorem map_mul_right_of_norm_map_le_of_leftInverse (hP : ∀ a, ‖P a‖ ≤ ‖a‖)
    (hι : Function.LeftInverse P ι) (a : A) (b : B) : P (a * ι b) = P a * b := by
  -- `x ↦ (P x⋆)⋆` is another contractive retraction.
  let Q : A →ₗ[ℂ] B :=
    { toFun x := star (P (star x))
      map_add' x y := by simp
      map_smul' c x := by simp }
  have hQ (x : A) : Q x = star (P (star x)) := rfl
  have h := map_mul_left_of_norm_map_le_of_leftInverse (P := Q) (ι := ι)
    (fun x ↦ by simpa [hQ] using hP (star x)) (fun x ↦ by rw [hQ, ← map_star ι, hι, star_star])
    (star b) (star a)
  simpa [hQ, map_star ι] using congrArg star h

/-- **Contractive retractions are positive**: in the situation of
`LinearMap.map_mul_left_of_norm_map_le_of_leftInverse`, `0 ≤ P a` for `0 ≤ a`. -/
theorem map_nonneg_of_norm_map_le_of_leftInverse [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B] (hP : ∀ a, ‖P a‖ ≤ ‖a‖) (hι : Function.LeftInverse P ι)
    {a : A} (ha : 0 ≤ a) : 0 ≤ P a := by
  -- The unital extension of `P` to the unitizations is contractive, hence positive.
  have h := (Unitization.linearMap 1 P).map_nonneg_of_norm_map_le_of_map_one (fun x ↦ ?_)
    (by simp) ((Unitization.inr_nonneg_iff ℂ).2 ha)
  · simpa using h
  rw [Unitization.norm_eq_sup, Unitization.norm_eq_sup]
  refine sup_le_sup (by simp) (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ ?_)
  have hx : (algebraMap ℂ (B →L[ℂ] B) (Unitization.linearMap 1 P x).fst +
      ContinuousLinearMap.mul ℂ B (Unitization.linearMap 1 P x).snd) b =
      P ((algebraMap ℂ (A →L[ℂ] A) x.fst + ContinuousLinearMap.mul ℂ A x.snd) (ι b)) := by
    simp [Algebra.algebraMap_eq_smul_one, hι b, map_mul_right_of_norm_map_le_of_leftInverse hP hι]
  rw [hx]
  exact (hP _).trans <| (ContinuousLinearMap.le_opNorm _ _).trans <| by
    gcongr
    exact NonUnitalStarAlgHom.norm_apply_le ι b

end Bimodule

end LinearMap

section CompletelyPositive

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- **Tomiyama's theorem for retractions.** A linear map `P : A → B` of C⋆-algebras which does not
increase norms and retracts a star homomorphism `ι : B → A` is completely positive. -/
def CompletelyPositiveMap.ofLeftInverse (P : A →ₗ[ℂ] B) (ι : B →⋆ₙₐ[ℂ] A)
    (hP : ∀ a, ‖P a‖ ≤ ‖a‖) (hι : Function.LeftInverse P ι) : A →CP B where
  toLinearMap := P
  map_cstarMatrix_nonneg' _ _ hM := P.cstarMatrix_map_nonneg_of_map_mul ι
    (fun _ ↦ P.map_nonneg_of_norm_map_le_of_leftInverse hP hι)
    (P.map_mul_right_of_norm_map_le_of_leftInverse hP hι) hM

@[simp]
theorem CompletelyPositiveMap.toLinearMap_ofLeftInverse (P : A →ₗ[ℂ] B) (ι : B →⋆ₙₐ[ℂ] A)
    (hP : ∀ a, ‖P a‖ ≤ ‖a‖) (hι : Function.LeftInverse P ι) :
    (CompletelyPositiveMap.ofLeftInverse P ι hP hι).toLinearMap = P :=
  (rfl)

@[simp]
theorem CompletelyPositiveMap.coe_ofLeftInverse (P : A →ₗ[ℂ] B) (ι : B →⋆ₙₐ[ℂ] A)
    (hP : ∀ a, ‖P a‖ ≤ ‖a‖) (hι : Function.LeftInverse P ι) :
    ⇑(CompletelyPositiveMap.ofLeftInverse P ι hP hι) = P :=
  (rfl)

end CompletelyPositive

namespace TauCeti

section Subalgebra

/-- The range of a continuous projection is closed: if `P : A → A` is a continuous linear map with
range in `S` that fixes every element of `S`, then `S = {x | P x = x}` is closed. -/
theorem isClosed_of_forall_mem_of_forall_mem_eq {S : NonUnitalStarSubalgebra ℂ A} {P : A →L[ℂ] A}
    (hrange : ∀ x, P x ∈ S) (hfix : ∀ x ∈ S, P x = x) : IsClosed (S : Set A) := by
  have : (S : Set A) = {x | P x = x} :=
    Set.ext fun x ↦ ⟨hfix x, fun hx ↦ hx ▸ hrange x⟩
  exact this ▸ isClosed_eq P.continuous continuous_id

/-- **Tomiyama's theorem.** Let `P` be a bounded linear map on a possibly nonunital C⋆-algebra `A`
with range in a star subalgebra `S`, fixing every element of `S`, with `‖P‖ ≤ 1`. Then `P` is
positive, `P (a * x * b) = a * P x * b` for `a, b ∈ S`, and `P` is completely positive.

The hypotheses force `‖P‖ = 1` unless `S = 0`. -/
theorem tomiyama [PartialOrder A] [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A)
    (P : A →L[ℂ] A) (hrange : ∀ x, P x ∈ S) (hfix : ∀ x ∈ S, P x = x) (hnorm : ‖P‖ ≤ 1) :
    (∀ x, 0 ≤ x → 0 ≤ P x) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ x, P (a * x * b) = a * P x * b) ∧
      ∃ Φ : CompletelyPositiveMap A A, Φ.toLinearMap = P.toLinearMap := by
  have : IsClosed (S : Set A) := isClosed_of_forall_mem_of_forall_mem_eq hrange hfix
  let := CStarAlgebra.spectralOrder S
  have := CStarAlgebra.spectralOrderedRing S
  let ι : S →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype S
  let Q : A →ₗ[ℂ] S := P.toLinearMap.codRestrict S.toNonUnitalSubalgebra.toSubmodule hrange
  have hQ (x : A) : ι (Q x) = P x := rfl
  have hQnorm (x : A) : ‖Q x‖ ≤ ‖x‖ := (P.le_opNorm x).trans (mul_le_of_le_one_left
    (norm_nonneg _) hnorm)
  have hQι : Function.LeftInverse Q ι := fun s ↦ Subtype.ext (hfix s s.property)
  let Φ : A →CP A :=
    (CompletelyPositiveMap.ofClass ι).comp (CompletelyPositiveMap.ofLeftInverse Q ι hQnorm hQι)
  have hΦ (x : A) : Φ x = P x := (CompletelyPositiveMap.comp_apply ..).trans (hQ x)
  refine ⟨fun x hx ↦ hΦ x ▸ map_nonneg Φ hx, fun a ha b hb x ↦ ?_, Φ, LinearMap.ext hΦ⟩
  have h1 := Q.map_mul_right_of_norm_map_le_of_leftInverse hQnorm hQι (a * x) ⟨b, hb⟩
  have h2 := Q.map_mul_left_of_norm_map_le_of_leftInverse hQnorm hQι ⟨a, ha⟩ x
  exact congrArg ι (h1.trans (congrArg (· * _) h2))

end Subalgebra

namespace CStarConditionalExpectation

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B]
  [PartialOrder B] [StarOrderedRing B]

/-- A contractive linear retraction of a unital star homomorphism `ι : B → A` is a C⋆-conditional
expectation onto `ι`. -/
def ofLeftInverse (P : A →ₗ[ℂ] B) (ι : B →⋆ₐ[ℂ] A) (hP : ∀ a, ‖P a‖ ≤ ‖a‖)
    (hι : Function.LeftInverse P ι) : CStarConditionalExpectation ι where
  toPositiveLinearMap := .mk₀ P fun _ ↦
    P.map_nonneg_of_norm_map_le_of_leftInverse (ι := ι.toNonUnitalStarAlgHom) hP hι
  map_one' := by simpa using! hι 1
  map_mul_left' := P.map_mul_left_of_norm_map_le_of_leftInverse (ι := ι.toNonUnitalStarAlgHom) hP hι
  map_mul_right' :=
    P.map_mul_right_of_norm_map_le_of_leftInverse (ι := ι.toNonUnitalStarAlgHom) hP hι

@[simp]
theorem coe_ofLeftInverse (P : A →ₗ[ℂ] B) (ι : B →⋆ₐ[ℂ] A) (hP : ∀ a, ‖P a‖ ≤ ‖a‖)
    (hι : Function.LeftInverse P ι) : ⇑(ofLeftInverse P ι hP hι) = P :=
  (rfl)

/-- A linear map `P : A → B` is a C⋆-conditional expectation onto a unital star homomorphism
`ι : B → A` if and only if it does not increase norms and `P (ι b) = b` for all `b`. -/
theorem exists_coe_eq_iff {P : A →ₗ[ℂ] B} {ι : B →⋆ₐ[ℂ] A} :
    (∃ E : CStarConditionalExpectation ι, ⇑E = P) ↔
      (∀ a, ‖P a‖ ≤ ‖a‖) ∧ Function.LeftInverse P ι := by
  refine ⟨?_, fun h ↦ ⟨ofLeftInverse P ι h.1 h.2, coe_ofLeftInverse ..⟩⟩
  rintro ⟨E, hE⟩
  rw [← hE]
  exact ⟨E.norm_map_le, E.map_inclusion⟩

end CStarConditionalExpectation

end TauCeti
