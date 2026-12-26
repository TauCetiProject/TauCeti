/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Monic
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
import TauCeti.FieldTheory.IntermediateField.Algebraic
import TauCeti.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.BaseChange
import TauCeti.RingTheory.Polynomial.Abv.Root

/-!
# Heights and integral equations over the ratios of the coordinates

Let `K` be a field, `x = (x i)` and `y = (y j)` finite tuples in a field extension `F` of `K`, and
suppose that for each `i` with `x i ≠ 0` the quotient `y j / x i` is a root of a monic polynomial
`P i j` whose coefficients are polynomials over `K` in the ratios `x l / x i`. Then the `y j` are
bounded by the `x i`, with constants that depend only on the polynomials `P i j`:

* at every absolute value `w` of `F`, `max_j w (y j) ≤ N * max_c w c * max_i w (x i)`, where `c`
  ranges over `1` and the finitely many coefficients in `K` of the `P i j`, and `N` is a natural
  number, which can be omitted if `w` is nonarchimedean
  (`TauCeti.exists_iSup_abv_le_of_monic`). To see this, take for `i` an index at which `w (x i)` is
  largest, so that all ratios `x l / x i` have absolute value at most one;
* if `K` is a generalized global field, `h_K (y) ≤ h_K (x) + C` for all such tuples over an
  algebraic extension `Ω` of `K`
  (`Height.GeneralizedGlobalField.exists_normalizedHeight_le_add_of_monic`).

For nonarchimedean `w` the first bound is `max_j w (y j) ≤ max_i w (x i)` unless one of the finitely
many constants `c` has `w c > 1`, so the comparison constant is trivial at all but finitely many
nonarchimedean places of a generalized global field `K`, and at all places above them.

The equations hold for the coordinates of a point of a proper scheme with respect to two families of
sections of a line bundle, if the first family has no common zero.

## References

* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open Polynomial Finset

namespace TauCeti

/-- The value of a polynomial over `K` at a point whose coordinates have absolute value at most one
is at most the number of monomials times a bound for the coefficients. -/
private theorem apply_aeval_le_card_mul {σ K F : Type*} [Field K] [Field F] [Algebra K F]
    (w : AbsoluteValue F ℝ) (p : MvPolynomial σ K) {a : σ → F} (ha : ∀ l, w (a l) ≤ 1) {A : ℝ}
    (hA : ∀ m ∈ p.support, w (algebraMap K F (p.coeff m)) ≤ A) :
    w (MvPolynomial.aeval a p) ≤ #p.support * A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← nsmul_eq_mul]
  refine (w.sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun m hm ↦ ?_)
  rw [w.map_mul, map_prod]
  refine (mul_le_of_le_one_right (w.nonneg _)
    (prod_le_one₀ (fun l _ ↦ w.nonneg _) fun l _ ↦ ?_)).trans (hA m hm)
  rw [w.map_pow]
  exact pow_le_one₀ (w.nonneg _) (ha l)

/-- The value of a polynomial over `K` at a point whose coordinates have nonarchimedean absolute
value at most one is bounded by the coefficients. -/
private theorem apply_aeval_le_of_isNonarchimedean {σ K F : Type*} [Field K] [Field F]
    [Algebra K F] {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) (p : MvPolynomial σ K)
    {a : σ → F} (ha : ∀ l, w (a l) ≤ 1) {A : ℝ} (h0 : 0 ≤ A)
    (hA : ∀ m ∈ p.support, w (algebraMap K F (p.coeff m)) ≤ A) :
    w (MvPolynomial.aeval a p) ≤ A := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using h0
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  obtain ⟨m, hm, hle⟩ := hw.finset_image_add_of_nonempty
    (fun m ↦ algebraMap K F (p.coeff m) * ∏ i ∈ m.support, a i ^ m i)
    (MvPolynomial.support_nonempty.mpr hp)
  refine hle.trans ?_
  rw [w.map_mul, map_prod]
  refine (mul_le_of_le_one_right (w.nonneg _)
    (prod_le_one₀ (fun l _ ↦ w.nonneg _) fun l _ ↦ ?_)).trans (hA m hm)
  rw [w.map_pow]
  exact pow_le_one₀ (w.nonneg _) (ha l)

/-- **Uniform local comparison from integral equations.** Let `P i j` be finitely many monic
polynomials over the polynomial ring `K[X_l : l ∈ ι]`. There are a finite set `S` of elements of `K`
containing `1` and a natural number `N`, such that for every absolute value `w` of an extension `F`
of `K` and all tuples `x ≠ 0` and `y` in `F` for which `y j / x i` is a root of `P i j` at the
ratios `x l / x i` whenever `x i ≠ 0`, the largest `w (y j)` is at most `N` times the largest
`w (c * x i)` with `c ∈ S`. If `w` is nonarchimedean, the factor `N` is not needed. -/
theorem exists_iSup_abv_le_of_monic {K ι κ : Type*} [Field K] [Finite ι] [Finite κ]
    (P : ι → κ → (MvPolynomial ι K)[X]) (hP : ∀ i j, (P i j).Monic) :
    ∃ (S : Finset K) (N : ℕ), 1 ∈ S ∧ 1 ≤ N ∧
      ∀ {F : Type*} [Field F] [Algebra K F] (w : AbsoluteValue F ℝ) {x : ι → F} {y : κ → F},
        x ≠ 0 →
        (∀ i j, x i ≠ 0 → (P i j).eval₂ (MvPolynomial.aeval fun l ↦ x l / x i : _ →ₐ[K] F).toRingHom
          (y j / x i) = 0) →
        (⨆ j, w (y j) ≤ N * ⨆ p : S × ι, w (algebraMap K F p.1 * x p.2)) ∧
        (IsNonarchimedean w → ⨆ j, w (y j) ≤ ⨆ p : S × ι, w (algebraMap K F p.1 * x p.2)) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  -- `S` consists of `1` and all coefficients of the `P i j`, and `N` counts their monomials.
  let S : Finset K := insert 1 (univ.biUnion fun q : ι × κ ↦
    (range (P q.1 q.2).natDegree).biUnion fun k ↦
      ((P q.1 q.2).coeff k).support.image ((P q.1 q.2).coeff k).coeff)
  let N : ℕ := 1 + ∑ q : ι × κ, ∑ k ∈ range (P q.1 q.2).natDegree, #((P q.1 q.2).coeff k).support
  refine ⟨S, N, mem_insert_self _ _, Nat.le_add_right _ _, fun {F} _ _ w {x y} hx h ↦ ?_⟩
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨l₀⟩
  -- Choose `i` with `w (x i)` maximal; then the ratios have absolute value at most one.
  obtain ⟨i, hi⟩ := Finite.exists_max fun l ↦ w (x l)
  have hxi : 0 < w (x i) := (w.pos hl₀).trans_le (hi l₀)
  have hxi0 : x i ≠ 0 := w.pos_iff.mp hxi
  have ha (l : ι) : w (x l / x i) ≤ 1 := by
    rw [map_div₀, div_le_one hxi]
    exact hi l
  set G := ⨆ p : S × ι, w (algebraMap K F p.1 * x p.2)
  -- `A = G / w (x i)` bounds the elements of `S`.
  have hS (c : K) (hc : c ∈ S) : w (algebraMap K F c) ≤ G / w (x i) := by
    rw [le_div_iff₀ hxi, ← w.map_mul]
    exact Finite.le_ciSup_of_le (⟨c, hc⟩, i) le_rfl
  have hA : 1 ≤ G / w (x i) := by simpa using hS 1 (mem_insert_self _ _)
  have hcoeff (j : κ) (k : ℕ) (hk : k < (P i j).natDegree) (m : ι →₀ ℕ)
      (hm : m ∈ ((P i j).coeff k).support) :
      w (algebraMap K F (((P i j).coeff k).coeff m)) ≤ G / w (x i) :=
    hS _ (mem_insert_of_mem (mem_biUnion.mpr ⟨(i, j), mem_univ _,
      mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hm⟩⟩))
  have hG0 : 0 ≤ G := Real.iSup_nonneg fun _ ↦ w.nonneg _
  refine ⟨Real.iSup_le (fun j ↦ ?_) (by positivity), fun hw ↦ Real.iSup_le (fun j ↦ ?_) hG0⟩
  · have hsum : ∑ k ∈ range (P i j).natDegree,
        w ((MvPolynomial.aeval fun l ↦ x l / x i : _ →ₐ[K] F).toRingHom ((P i j).coeff k)) ≤
          N * (G / w (x i)) := by
      refine (sum_le_sum fun k hk ↦ apply_aeval_le_card_mul w ((P i j).coeff k) ha
        (hcoeff j k (mem_range.mp hk))).trans ?_
      rw [← sum_mul, ← Nat.cast_sum]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (zero_le_one.trans hA)
      exact (single_le_sum (f := fun q : ι × κ ↦ ∑ k ∈ range (P q.1 q.2).natDegree,
        #((P q.1 q.2).coeff k).support) (fun _ _ ↦ Nat.zero_le _) (mem_univ (i, j))).trans
        (Nat.le_add_left _ _)
    have hN : (1 : ℝ) ≤ N * (G / w (x i)) :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.le_add_right _ _)) hA
    have := w.apply_le_of_monic_of_eval₂_eq_zero (hP i j) (h i j hxi0) hN hsum
    rwa [map_div₀, ← mul_div_assoc, div_le_div_iff_of_pos_right hxi] at this
  · have := hw.apply_le_of_monic_of_eval₂_eq_zero (hP i j) (h i j hxi0) hA fun k hk ↦
      apply_aeval_le_of_isNonarchimedean hw _ ha (zero_le_one.trans hA) (hcoeff j k hk)
    rwa [map_div₀, div_le_div_iff_of_pos_right hxi] at this

end TauCeti

namespace Height.GeneralizedGlobalField

open Module AdmissibleAbsValues

variable {K : Type*} [Field K] [GeneralizedGlobalField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {ι κ : Type*} [Finite ι] [Finite κ]

/-- **Global comparison from integral equations.** Let `P i j` be finitely many monic polynomials
over `K[X_l : l ∈ ι]`. There is a constant `C` such that `h_K (y) ≤ h_K (x) + C` for all tuples
`x ≠ 0` and `y` over `Ω` for which `y j / x i` is a root of `P i j` at the ratios `x l / x i`
whenever `x i ≠ 0`. -/
theorem exists_normalizedHeight_le_add_of_monic (P : ι → κ → (MvPolynomial ι K)[X])
    (hP : ∀ i j, (P i j).Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ι → Ω} {y : κ → Ω}, x ≠ 0 →
      (∀ i j, x i ≠ 0 → (P i j).eval₂ (MvPolynomial.aeval fun l ↦ x l / x i : _ →ₐ[K] Ω).toRingHom
        (y j / x i) = 0) →
      normalizedHeight K y ≤ normalizedHeight K x + C := by
  obtain ⟨S, N, h1S, hN, hloc⟩ := TauCeti.exists_iSup_abv_le_of_monic P hP
  let c : S → K := Subtype.val
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine ⟨totalWeight K * Real.log N + logHeight c,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN')) (logHeight_nonneg _),
    fun {x y} hx h ↦ ?_⟩
  -- Descend both tuples to a common finite extension `F` of `K`.
  obtain ⟨F, _, z, hz⟩ := IntermediateField.exists_finiteDimensional_val_comp_eq (F := K)
    (Sum.elim x y) fun _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨u, v, rfl⟩ : ∃ (u : ι → F) (v : κ → F), z = Sum.elim u v :=
    ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
  obtain rfl : F.val ∘ u = x := funext fun i ↦ congrFun hz (.inl i)
  obtain rfl : F.val ∘ v = y := funext fun j ↦ congrFun hz (.inr j)
  have hu : u ≠ 0 := by
    rintro rfl
    exact hx (funext fun _ ↦ map_zero F.val)
  -- The equations hold in `F`.
  have hF (i : ι) (j : κ) (hi : u i ≠ 0) :
      (P i j).eval₂ (MvPolynomial.aeval fun l ↦ u l / u i : _ →ₐ[K] F).toRingHom
        (v j / u i) = 0 := by
    apply F.val.toRingHom.injective
    rw [map_zero, Polynomial.hom_eval₂]
    have h := h i j (by simpa using hi)
    convert h using 2
    · refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun l ↦ ?_
      · simp
      · simp
    · simp
  -- Multiply the local estimates in `F`.
  have key : letI := extendAbsValues K F
      logHeight v ≤ totalWeight F * Real.log N + logHeight (algebraMap K F ∘ c) + logHeight u := by
    let := extendAbsValues K F
    have hc : algebraMap K F ∘ c ≠ 0 := fun h0 ↦ by
      simpa [c] using congrFun h0 ⟨1, h1S⟩
    have h := mulHeight_le_of_forall_iSup_le
      (fun p : S × ι ↦ (algebraMap K F ∘ c) p.1 * u p.2) v hN' (p := 1)
      (fun w _ ↦ by simpa [c] using (hloc w hu hF).1)
      (fun w hw ↦ by simpa [c] using (hloc w hu hF).2 (isNonarchimedean w hw))
    rw [pow_one, mulHeight_fun_mul_eq hc hu] at h
    have h' := Real.log_le_log (mulHeight_pos _) h
    rwa [Real.log_mul (pow_ne_zero _ (zero_lt_one.trans_le hN').ne')
        (mul_ne_zero (mulHeight_ne_zero _) (mulHeight_ne_zero _)), Real.log_pow,
      Real.log_mul (mulHeight_ne_zero _) (mulHeight_ne_zero _), ← add_assoc] at h'
  rw [logHeight_algebraMap, totalWeight_extendAbsValues, Nat.cast_mul] at key
  have hpos : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr finrank_pos
  rw [normalizedHeight_algHom_comp K F F.val, normalizedHeight_algHom_comp K F F.val,
    inv_mul_le_iff₀ hpos, mul_add, mul_inv_cancel_left₀ hpos.ne']
  linarith

end Height.GeneralizedGlobalField
