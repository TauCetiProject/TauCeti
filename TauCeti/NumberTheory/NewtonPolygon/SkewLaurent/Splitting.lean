/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Slopes
import TauCeti.Algebra.SkewMonoidAlgebra.Division
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Basic

/-!
# Formal threshold splitting of cyclic skew Laurent modules

Let `K` be a division ring with an action of `Multiplicative ℤ` by ring automorphisms and let
`D = SkewMonoidAlgebra K (Multiplicative ℤ)`. Every monic operator `P ∈ D` supported in `[0, n]`
with nonzero constant term gives a finite-dimensional quotient `D ⧸ Ideal.span {P}` of dimension
`n` over `K`, spanned by the classes of `1, Φ, …, Φ^(n - 1)`.

Over a valuation `v : AddValuation K (WithTop ℝ)` preserved by the `ℤ`-action, skew Laurent
operators have no zero divisors, cyclic quotients with disjoint Newton slope multisets admit only
the zero `D`-linear map between them, and any bilateral factorization `P = Q * R = R' * Q'` with
`R` and `Q'` having disjoint Newton slopes induces a direct-sum splitting
`D ⧸ Ideal.span {P} ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})`.

When `v` is sequentially complete, every real number `γ` outside `P.newtonSlopes v` produces monic
threshold factorizations in both orders and hence splits `D ⧸ Ideal.span {P}` into a summand with
slopes strictly below `γ` and a summand with slopes strictly above `γ`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §§2.2.1–2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §§1.3–1.4.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

section DivisionRing

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem image_toAdd_nonempty {P : D} (hP : P ≠ 0) : (P.support.image toAdd).Nonempty :=
  by_contra fun he ↦ hP (support_eq_empty.mp
    (Finset.image_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he)))

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem exists_isGreatest_support {P : D} (hP : P ≠ 0) :
    ∃ u : ℤ, P.coeff (ofAdd u) ≠ 0 ∧ ∀ i : ℤ, u < i → P.coeff (ofAdd i) = 0 := by
  have hne := image_toAdd_nonempty hP
  refine ⟨(P.support.image toAdd).max' hne, ?_, fun i hi ↦ by_contra fun h0 ↦ ?_⟩
  · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    rw [← hxe, ofAdd_toAdd]; exact mem_support_iff.mp hx
  · have := Finset.le_max' _ i
      (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, toAdd_ofAdd i⟩); omega

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem exists_isLeast_support {P : D} (hP : P ≠ 0) :
    ∃ l : ℤ, P.coeff (ofAdd l) ≠ 0 ∧ ∀ i : ℤ, i < l → P.coeff (ofAdd i) = 0 := by
  have hne := image_toAdd_nonempty hP
  refine ⟨(P.support.image toAdd).min' hne, ?_, fun i hi ↦ by_contra fun h0 ↦ ?_⟩
  · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    rw [← hxe, ofAdd_toAdd]; exact mem_support_iff.mp hx
  · have := Finset.min'_le _ i
      (Finset.mem_image.mpr ⟨ofAdd i, mem_support_iff.mpr h0, toAdd_ofAdd i⟩); omega

private theorem coeff_mul_eq_of_unique {P Q : D} {a b : ℤ}
    (huniq : ∀ x ∈ P.coeff.support, x ≠ ofAdd a → Q.coeff (x⁻¹ * ofAdd (a + b)) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  by_cases hmem : ofAdd a ∈ P.coeff.support
  · rw [Finset.sum_eq_single (ofAdd a)
      (fun x hx hne ↦ by rw [huniq x hx hne, smul_zero, mul_zero]) (fun h ↦ absurd hmem h),
      ← ofAdd_neg, ← ofAdd_add, neg_add_cancel_left]
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul, Finset.sum_eq_zero]
    exact fun x hx ↦ by rw [huniq x hx fun h ↦ hmem (h ▸ hx), smul_zero, mul_zero]

private theorem coeff_mul_eq_top {P Q : D} {a b : ℤ}
    (hP : ∀ i : ℤ, a < i → P.coeff (ofAdd i) = 0)
    (hQ : ∀ i : ℤ, b < i → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_eq_of_unique fun x hx hne ↦ by
    have hxa : x.toAdd ≤ a :=
      not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hx (by simpa using hP _ h)
    have hlt : x.toAdd < a := lt_of_le_of_ne hxa fun h ↦ hne (toAdd.injective (by simpa using h))
    rw [← ofAdd_toAdd x, ← ofAdd_neg, ← ofAdd_add]; exact hQ _ (by omega)

private theorem coeff_mul_eq_bot {P Q : D} {a b : ℤ}
    (hP : ∀ i : ℤ, i < a → P.coeff (ofAdd i) = 0) (hQ : ∀ i : ℤ, i < b → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd (a + b)) = P.coeff (ofAdd a) * (ofAdd a • Q.coeff (ofAdd b)) :=
  coeff_mul_eq_of_unique fun x hx hne ↦ by
    have hxa : a ≤ x.toAdd :=
      not_lt.mp fun h ↦ Finsupp.mem_support_iff.mp hx (by simpa using hP _ h)
    have hgt : a < x.toAdd :=
      lt_of_le_of_ne hxa fun h ↦ hne (toAdd.injective (by simpa using h.symm))
    rw [← ofAdd_toAdd x, ← ofAdd_neg, ← ofAdd_add]; exact hQ _ (by omega)

private theorem smul_ne_zero_of_ne_zero (g : Multiplicative ℤ) {x : K} (hx : x ≠ 0) : g • x ≠ 0 :=
  fun h0 ↦ hx (by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) h0)

/-- Skew Laurent operators over a division ring have no zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    by_contra h; push Not at h
    obtain ⟨uP, hPu, hPtop⟩ := exists_isGreatest_support h.left
    obtain ⟨uQ, hQu, hQtop⟩ := exists_isGreatest_support h.right
    have hc := coeff_mul_eq_top hPtop hQtop; rw [hPQ, coeff_zero] at hc
    exact mul_ne_zero hPu (smul_ne_zero_of_ne_zero (ofAdd uP) hQu) hc.symm

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem ne_zero_of_monic {P : D} {n : ℕ} (h : P.coeff (ofAdd (n : ℤ)) = 1) : P ≠ 0 :=
  fun h0 ↦ by rw [h0, coeff_zero] at h; exact zero_ne_one h

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem card_newtonSlopes_of_monic {v : AddValuation K (WithTop ℝ)} {P : D} {n : ℕ}
    (hm : P.coeff (ofAdd (n : ℤ)) = 1) (h0 : P.coeff 1 ≠ 0)
    (hs : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    (P.newtonSlopes v).card = n := by
  simpa using card_newtonSlopes_of_window (v := v) (Int.natCast_nonneg n) hs
    (by simpa [ofAdd_zero] using h0) (by rw [hm]; exact one_ne_zero)

private theorem isMonicWin_mul {P Q : D} {m n : ℕ}
    (hPm : P.coeff (ofAdd (m : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hPs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hQn : Q.coeff (ofAdd (n : ℤ)) = 1) (hQ0 : Q.coeff 1 ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → Q.coeff (ofAdd i) = 0) :
    (P * Q).coeff (ofAdd ((m + n : ℕ) : ℤ)) = 1 ∧ (P * Q).coeff 1 ≠ 0 ∧
      ∀ i : ℤ, i < 0 ∨ ((m + n : ℕ) : ℤ) < i → (P * Q).coeff (ofAdd i) = 0 := by
  refine ⟨?_, ?_, fun i hi ↦ coeff_mul_eq_zero_outside hPs hQs (by omega)⟩
  · rw [Nat.cast_add, coeff_mul_eq_top (fun _ hi ↦ hPs _ (.inr hi)) (fun _ hi ↦ hQs _ (.inr hi)),
      hPm, hQn, smul_one, mul_one]
  · rw [← ofAdd_zero, ← add_zero (0 : ℤ), coeff_mul_eq_bot (fun _ hi ↦ hPs _ (.inl hi))
      (fun _ hi ↦ hQs _ (.inl hi)), ofAdd_zero, one_smul]; exact mul_ne_zero hP0 hQ0

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → D)
    (a : Multiplicative ℤ) : (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-! ### Two-sided window division and `K`-basis of cyclic quotients -/

private theorem exists_eq_mul_add_nonneg {P : D} (hP0 : P.coeff 1 ≠ 0)
    (hPlo : ∀ i : ℤ, i < 0 → P.coeff (ofAdd i) = 0) (m : ℕ) (f : D)
    (hf : ∀ i : ℤ, i < -(m : ℤ) → f.coeff (ofAdd i) = 0) :
    ∃ q g : D, f = q * P + g ∧ ∀ i : ℤ, i < 0 → g.coeff (ofAdd i) = 0 := by
  induction m generalizing f with
  | zero => exact ⟨0, f, by simp, fun i hi ↦ hf i (by omega)⟩
  | succ m ih =>
    let j : ℤ := -(m + 1 : ℤ)
    let c : K := f.coeff (ofAdd j) * (ofAdd j • P.coeff 1)⁻¹
    let t : D := single (ofAdd j) c
    have hsub (i : ℤ) (hi : i < -(m : ℤ)) : (f - t * P).coeff (ofAdd i) = 0 := by
      rw [coeff_sub, sub_apply, coeff_single_mul_ofAdd, toAdd_ofAdd]
      by_cases he : i = j
      · subst he; have hj := smul_ne_zero_of_ne_zero (ofAdd j) hP0
        rw [sub_self, ofAdd_zero, show c * (ofAdd j • P.coeff 1) = f.coeff (ofAdd j) by
          dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hj, mul_one], sub_self]
      · rw [hf i (by omega), hPlo (i - j) (by omega), smul_zero, mul_zero, sub_self]
    obtain ⟨q, g, hqg, hg⟩ := ih (f - t * P) hsub
    exact ⟨q + t, g, by rw [add_mul, add_right_comm, ← hqg, sub_add_cancel], hg⟩

/-- Two-sided remainder division modulo a monic operator `P` supported in `[0, n]` with nonzero
constant term: every operator is congruent left-modulo `P` to one supported in `[0, n)`. -/
theorem exists_eq_mul_add_window {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) (f : D) :
    ∃ q r : D, f = q * P + r ∧ ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0 := by
  obtain ⟨b, hb⟩ := (f.support.finite_toSet.image toAdd).bddBelow
  obtain ⟨q₁, g, hfg, hg⟩ := exists_eq_mul_add_nonneg hP0 (fun i hi ↦ hP i (.inl hi)) (-b).toNat f
    fun i hi ↦ by_contra fun h0 ↦ by
      have := hb ⟨ofAdd i, mem_support_iff.mpr h0, toAdd_ofAdd i⟩; omega
  obtain ⟨q₂, r, hgr, hr⟩ := exists_eq_mul_add_of_monic hmonic hP hg
  exact ⟨q₁ + q₂, r, by rw [hfg, hgr, add_mul, add_assoc], fun i hi ↦ hr i (by omega)⟩

/-- No nonzero operator supported in `[0, n)` lies in the left ideal generated by a monic
operator `P` supported in `[0, n]` with nonzero constant term. -/
theorem eq_zero_of_mem_span_of_window {P r : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hr : r ∈ Ideal.span {P})
    (hwin : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) : r = 0 := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hr
  by_cases hq0 : q = 0
  · rw [← hq, hq0, zero_mul]
  obtain ⟨l, hql, hqlo⟩ := exists_isLeast_support hq0
  obtain ⟨u, hqu, hqhi⟩ := exists_isGreatest_support hq0
  have hl_ge : 0 ≤ l := not_lt.mp fun hlt ↦ by
    have hc := coeff_mul_eq_bot hqlo (fun i hi ↦ hP i (.inl hi))
    rw [add_zero, hq, hwin l (.inl hlt)] at hc
    exact mul_ne_zero hql (smul_ne_zero_of_ne_zero (ofAdd l) (by rwa [ofAdd_zero])) hc.symm
  have hu_lt : u + (n : ℤ) < (n : ℤ) := not_le.mp fun hge ↦ by
    have hc := coeff_mul_eq_top hqhi (fun i hi ↦ hP i (.inr hi))
    rw [hq, hwin (u + n) (.inr hge), hmonic, smul_one, mul_one] at hc; exact hqu hc.symm
  have hlu : l ≤ u := not_lt.mp fun hlt ↦ hql (hqhi l hlt); omega

private def quotientSpanFunEquiv {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    (Fin n → K) ≃ₗ[K] (D ⧸ Ideal.span {P}) :=
  let φ : (Fin n → K) →ₗ[K] (D ⧸ Ideal.span {P}) :=
    { toFun := fun c ↦ Submodule.Quotient.mk (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i))
      map_add' := fun c d ↦ by
        rw [← Submodule.Quotient.mk_add, ← Finset.sum_add_distrib]
        exact congrArg Submodule.Quotient.mk (Finset.sum_congr rfl fun i _ ↦ single_add _ _ _)
      map_smul' := fun k c ↦ by
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, Finset.smul_sum]
        refine congrArg Submodule.Quotient.mk (Finset.sum_congr rfl fun i _ ↦ ?_)
        ext x; simp [smul_eq_mul] }
  LinearEquiv.ofBijective φ ⟨fun c d hcd ↦ by
    have hmem : (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (c i - d i)) ∈ Ideal.span {P} := by
      have hsub : φ (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp hsub
    have hwin (i : ℤ) (hi : i < 0 ∨ (n : ℤ) ≤ i) :
        (∑ j : Fin n, single (ofAdd (j.val : ℤ)) (c j - d j)).coeff (ofAdd i) = 0 := by
      rw [coeff_finset_sum, Finset.sum_eq_zero]
      exact fun j _ ↦ by
        rw [coeff_single_apply, ite_eq_right fun h ↦ by
          have := congrArg toAdd h; simp at this; omega]
    have h0 := eq_zero_of_mem_span_of_window hmonic hP0 hP hmem hwin
    funext i
    have hc := congrArg (fun x : D ↦ x.coeff (ofAdd (i.val : ℤ))) h0
    rw [coeff_finset_sum, coeff_zero, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [coeff_single_apply, ite_eq_right fun h ↦
        hji (Fin.ext (Int.ofNat.inj (ofAdd.injective h.symm)))])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), coeff_single_apply, ite_eq_left rfl] at hc
    exact sub_eq_zero.mp hc,
  fun x ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨q, r, hqr, hr⟩ := exists_eq_mul_add_window hmonic hP0 hP f
    refine ⟨fun i ↦ r.coeff (ofAdd (i.val : ℤ)), ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sum_single_coeff_of_window r hr, hqr,
      Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩), zero_add]⟩

/-- The standard `K`-basis `1, Φ, …, Φ^(n - 1)` of `D ⧸ Ideal.span {P}` for a monic operator `P`
supported in `[0, n]` with nonzero constant term. -/
def quotientSpanBasis {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.Basis (Fin n) K (D ⧸ Ideal.span {P}) :=
  (Pi.basisFun K (Fin n)).map (quotientSpanFunEquiv hmonic hP0 hP)

/-- The `i`-th element of `quotientSpanBasis` is the class of `Φ^i`. -/
@[simp]
theorem quotientSpanBasis_apply {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) (i : Fin n) :
    quotientSpanBasis hmonic hP0 hP i = Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) 1) := by
  dsimp only [quotientSpanBasis, Module.Basis.map_apply, Pi.basisFun_apply, quotientSpanFunEquiv,
    LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg Submodule.Quotient.mk ((Finset.sum_eq_single i (fun j _ hji ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_)
  · rw [Pi.basisFun_apply, Pi.single_eq_of_ne hji, single_zero]
  · rw [Pi.basisFun_apply, Pi.single_eq_same]

/-- The quotient by a monic operator supported in `[0, n]` with nonzero constant term is
finite-dimensional over `K`. -/
theorem finiteDimensional_quotientSpan {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    FiniteDimensional K (D ⧸ Ideal.span {P}) :=
  Module.Finite.of_basis (quotientSpanBasis hmonic hP0 hP)

/-- The `K`-dimension of `D ⧸ Ideal.span {P}` equals the degree `n`. -/
theorem finrank_quotientSpan {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    Module.finrank K (D ⧸ Ideal.span {P}) = n := by
  rw [Module.finrank_eq_card_basis (quotientSpanBasis hmonic hP0 hP), Fintype.card_fin]

/-! ### Hom-orthogonality and bilateral direct-sum splitting -/

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem eq_zero_of_newtonSlopes_add_eq_of_disjoint
    {v : AddValuation K (WithTop ℝ)} {a B C E : D} {m : ℕ}
    (hEm : E.coeff (ofAdd (m : ℤ)) = 1) (hE0 : E.coeff 1 ≠ 0)
    (hEs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → E.coeff (ofAdd i) = 0)
    (ha : ∀ i : ℤ, i < 0 ∨ (m : ℤ) ≤ i → a.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (B.newtonSlopes v) (E.newtonSlopes v))
    (hsl : a ≠ 0 → a.newtonSlopes v + B.newtonSlopes v = C.newtonSlopes v + E.newtonSlopes v) :
    a = 0 := by
  by_contra hane
  have hle : E.newtonSlopes v ≤ a.newtonSlopes v :=
    Multiset.le_iff_count.mpr fun σ ↦ by
      have hc := congrArg (Multiset.count σ) (hsl hane)
      simp only [Multiset.count_add] at hc
      by_cases hσ : σ ∈ E.newtonSlopes v
      · rw [Multiset.count_eq_zero.mpr (Multiset.disjoint_right.mp hdisj hσ)] at hc; omega
      · simp [Multiset.count_eq_zero.mpr hσ]
  have hm_pos : 0 < m := by
    by_contra h0
    exact hane (by ext x; rw [← ofAdd_toAdd x]; exact ha x.toAdd (by omega))
  have hcard_a : (a.newtonSlopes v).card ≤ m - 1 := by
    have := card_newtonSlopes_le_of_window (v := v) (a := 0) (b := (m : ℤ) - 1) (by omega)
      fun i hi ↦ ha i (by omega)
    omega
  have hcard_le := Multiset.card_le_card hle
  rw [card_newtonSlopes_of_monic hEm hE0 hEs] at hcard_le; omega

/-- Cyclic skew Laurent modules with disjoint Newton slope multisets have no nonzero `D`-linear
maps between them. -/
theorem subsingleton_linearMap_quotientSpan_of_disjoint_newtonSlopes
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} {n₂ : ℕ} (hP₁ : P₁ ≠ 0)
    (hmonic₂ : P₂.coeff (ofAdd (n₂ : ℤ)) = 1) (hP₂0 : P₂.coeff 1 ≠ 0)
    (hP₂ : ∀ i : ℤ, i < 0 ∨ (n₂ : ℤ) < i → P₂.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun φ ↦ by
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
    obtain ⟨q, a, hqa, ha⟩ := exists_eq_mul_add_window hmonic₂ hP₂0 hP₂ f
    have hmk : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a := by
      rw [← hf, hqa, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩), zero_add]
    have hP₁a : P₁ * a ∈ Ideal.span {P₂} := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hsm : P₁ • (Submodule.Quotient.mk a : D ⧸ Ideal.span {P₂}) = 0 := by
        rw [← hmk, ← map_smul, show P₁ • (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {P₁}) = 0 by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
          exact Ideal.subset_span (Set.mem_singleton P₁), map_zero]
      exact (Submodule.Quotient.mk_smul _ _ _).symm.trans hsm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hP₁a
    have ha0 : a = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint hmonic₂ hP₂0 hP₂ ha hdisj
      (B := P₁) (C := b) fun hane ↦ by
      have hbne : b ≠ 0 := fun h0 ↦ mul_ne_zero hP₁ hane (by rw [← hb, h0, zero_mul])
      rw [add_comm, ← newtonSlopes_mul hv hP₁ hane, ← hb,
        newtonSlopes_mul hv hbne (ne_zero_of_monic hmonic₂)]
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : φ (d • Submodule.Quotient.mk 1) = 0 := by
      rw [map_smul, hmk, ha0, Submodule.Quotient.mk_zero, smul_zero]
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h1
    exact h1

/-- If a monic operator `P` factors in both orders as `P = Q * R = R' * Q'` with `R` and `Q'`
having disjoint Newton slopes, then `D ⧸ Ideal.span {P}` splits as
`(D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})`. -/
def quotientSpanProdEquiv {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D} {m d : ℕ}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hQm : Q.coeff (ofAdd (m : ℤ)) = 1) (hQ0 : Q.coeff 1 ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q.coeff (ofAdd i) = 0)
    (hRd : R.coeff (ofAdd (d : ℤ)) = 1) (hR0 : R.coeff 1 ≠ 0)
    (hRs : ∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0)
    (hQ'm : Q'.coeff (ofAdd (m : ℤ)) = 1) (hQ'0 : Q'.coeff 1 ≠ 0)
    (hQ's : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q'.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) :
    (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}) :=
  let φ : (D ⧸ Ideal.span {P}) →ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}) :=
    Submodule.liftQ (Ideal.span {P}) ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ) fun x hx ↦ by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      refine LinearMap.mem_ker.mpr (Prod.ext ?_ ?_) <;>
        refine (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ?_)
      · exact ⟨s * Q, by rw [mul_assoc, hQR]⟩
      · exact ⟨s * R', by rw [mul_assoc, hR'Q']⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨hfR, hfQ'⟩ := Prod.ext_iff.mp hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hfR)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hfQ')
    obtain ⟨s, r, hsr, hr⟩ := exists_eq_mul_add_window hQm hQ0 hQs a
    have hrQ' : r * R = (b - s * R') * Q' := by
      have h1 : f = s * P + r * R := by rw [← ha, hsr, add_mul, mul_assoc, hQR]
      rw [sub_mul, mul_assoc, hR'Q', hb, h1, add_sub_cancel_left]
    have hr0 : r = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint hQ'm hQ'0 hQ's hr hdisj
      (B := R) (C := b - s * R') fun hrne ↦ by
      have hcne : b - s * R' ≠ 0 := fun h0 ↦
        mul_ne_zero hrne (ne_zero_of_monic hRd) (by rw [hrQ', h0, zero_mul])
      rw [← newtonSlopes_mul hv hrne (ne_zero_of_monic hRd), hrQ',
        newtonSlopes_mul hv hcne (ne_zero_of_monic hQ'm)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨s, by rw [← ha, hsr, hr0, add_zero, mul_assoc, hQR]⟩)
  have hsurj : Function.Surjective φ := by
    obtain ⟨hPm, hP0, hPs⟩ := isMonicWin_mul hQm hQ0 hQs hRd hR0 hRs
    have hPm' : P.coeff (ofAdd ((m + d : ℕ) : ℤ)) = 1 := hQR ▸ hPm
    have hP0' : P.coeff 1 ≠ 0 := hQR ▸ hP0
    have hPs' : ∀ i : ℤ, i < 0 ∨ ((m + d : ℕ) : ℤ) < i → P.coeff (ofAdd i) = 0 := hQR ▸ hPs
    have := finiteDimensional_quotientSpan hPm' hP0' hPs'
    have := finiteDimensional_quotientSpan hRd hR0 hRs
    have := finiteDimensional_quotientSpan hQ'm hQ'0 hQ's
    have hdim : Module.finrank K (D ⧸ Ideal.span {P}) =
        Module.finrank K ((D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
      rw [Module.finrank_prod, finrank_quotientSpan hPm' hP0' hPs',
        finrank_quotientSpan hRd hR0 hRs, finrank_quotientSpan hQ'm hQ'0 hQ's, add_comm]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.restrictScalars K)
      hdim).mp hinj
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Evaluation formula for `quotientSpanProdEquiv` on representatives. -/
@[simp]
theorem quotientSpanProdEquiv_apply_mk {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D} {m d : ℕ}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hQm : Q.coeff (ofAdd (m : ℤ)) = 1) (hQ0 : Q.coeff 1 ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q.coeff (ofAdd i) = 0)
    (hRd : R.coeff (ofAdd (d : ℤ)) = 1) (hR0 : R.coeff 1 ≠ 0)
    (hRs : ∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0)
    (hQ'm : Q'.coeff (ofAdd (m : ℤ)) = 1) (hQ'0 : Q'.coeff 1 ≠ 0)
    (hQ's : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q'.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) (f : D) :
    quotientSpanProdEquiv hv hQR hR'Q' hQm hQ0 hQs hRd hR0 hRs hQ'm hQ'0 hQ's hdisj
      (Submodule.Quotient.mk f) = (Submodule.Quotient.mk f, Submodule.Quotient.mk f) := (rfl)

private theorem coeff_mul_lo_zero {A B P : D} (hAB : A * B = P)
    (hAlo : ∀ i < 0, A.coeff (ofAdd i) = 0) (hA0 : A.coeff 1 ≠ 0)
    (hPlo : ∀ i < 0, P.coeff (ofAdd i) = 0) {i : ℤ} (hi : i < 0) : B.coeff (ofAdd i) = 0 := by
  by_contra h0
  obtain ⟨l, hBl, hBmin⟩ := exists_isLeast_support (show B ≠ 0 from fun h ↦ h0 (by simp [h]))
  have hc := coeff_mul_eq_bot hAlo hBmin
  rw [zero_add, hAB, hPlo l (lt_of_le_of_lt (not_lt.mp fun h ↦ h0 (hBmin i h)) hi),
    ofAdd_zero, one_smul] at hc; exact mul_ne_zero hA0 hBl hc.symm

private theorem coeff_mul_lo_zero_left {A B P : D} (hAB : A * B = P)
    (hBlo : ∀ i < 0, B.coeff (ofAdd i) = 0) (hB0 : B.coeff 1 ≠ 0)
    (hPlo : ∀ i < 0, P.coeff (ofAdd i) = 0) {i : ℤ} (hi : i < 0) : A.coeff (ofAdd i) = 0 := by
  by_contra h0
  obtain ⟨l, hAl, hAmin⟩ := exists_isLeast_support (show A ≠ 0 from fun h ↦ h0 (by simp [h]))
  have hc := coeff_mul_eq_bot hAmin hBlo
  rw [add_zero, hAB, hPlo l (lt_of_le_of_lt (not_lt.mp fun h ↦ h0 (hAmin i h)) hi),
    ofAdd_zero] at hc; exact mul_ne_zero hAl (smul_ne_zero_of_ne_zero (ofAdd l) hB0) hc.symm

private theorem coeff_mul_hi_zero_left {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hBhi : ∀ i, d < i → B.coeff (ofAdd i) = 0) (hBd : B.coeff (ofAdd d) ≠ 0)
    (hPhi : ∀ i, m + d < i → P.coeff (ofAdd i) = 0) {i : ℤ} (hi : m < i) :
    A.coeff (ofAdd i) = 0 := by
  by_contra h0
  obtain ⟨u, hAu, hAmax⟩ := exists_isGreatest_support (show A ≠ 0 from fun h ↦ h0 (by simp [h]))
  have hc := coeff_mul_eq_top hAmax hBhi
  have hu : m < u := lt_of_lt_of_le hi (not_lt.mp fun h ↦ h0 (hAmax i h))
  rw [hAB, hPhi (u + d) (by omega)] at hc
  exact mul_ne_zero hAu (smul_ne_zero_of_ne_zero (ofAdd u) hBd) hc.symm

private theorem coeff_mul_hi_zero_right {A B P : D} {d m : ℤ} (hAB : A * B = P)
    (hAhi : ∀ i, d < i → A.coeff (ofAdd i) = 0) (hAd : A.coeff (ofAdd d) ≠ 0)
    (hPhi : ∀ i, d + m < i → P.coeff (ofAdd i) = 0) {i : ℤ} (hi : m < i) :
    B.coeff (ofAdd i) = 0 := by
  by_contra h0
  obtain ⟨u, hBu, hBmax⟩ := exists_isGreatest_support (show B ≠ 0 from fun h ↦ h0 (by simp [h]))
  have hc := coeff_mul_eq_top hAhi hBmax
  have hu : m < u := lt_of_lt_of_le hi (not_lt.mp fun h ↦ h0 (hBmax i h))
  rw [hAB, hPhi (d + u) (by omega)] at hc
  exact mul_ne_zero hAd (smul_ne_zero_of_ne_zero (ofAdd d) hBu) hc.symm

/-! ### Monic threshold factorizations and formal splitting -/

section Complete

variable {v : AddValuation K (WithTop ℝ)}
  (hcomplete : v.IsSeqComplete) (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hcomplete hv

/-- Right-monic threshold factorization `P = Q * R` at a non-slope `γ`, normalized so both `Q`
and `R` are monic operators supported in `[0, deg]` with nonzero constant terms. -/
theorem exists_monic_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ Q R : D, Q * R = P ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) := by
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  have hd_le : d ≤ n := card_newtonSlopes_of_monic (v := v) hmonic hP0 hP ▸
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hface : P.newtonFace v γ = {(d : ℤ)} := by
    simpa only [zero_add] using newtonFace_eq_singleton_of_notMem_newtonSlopes
      (fun i hi ↦ hP i (.inl hi)) (by simpa [ofAdd_zero] using hP0) hγ
  obtain ⟨⟨Q, R⟩, ⟨hQR, hQlo, hQf, hRhi, hRd, hRf⟩, _⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hQ0 : Q.coeff 1 ≠ 0 := by
    have h0 := coeff_ne_zero_of_mem_newtonFace (hQf ▸ Set.mem_singleton (0 : ℤ))
    rwa [ofAdd_zero] at h0
  have hRlo : ∀ i < 0, R.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_mul_lo_zero hQR hQlo hQ0 (fun j hj ↦ hP j (.inl hj)) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_mul_hi_zero_left hQR hRhi (hRd.symm ▸ one_ne_zero) (fun j hj ↦ hP j (.inr (by omega))) hi
  have hQtop : Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 := by
    have hc := coeff_mul_eq_top hQhi hRhi
    rw [hQR, show ((n - d : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) by omega, hmonic, hRd, smul_one,
      mul_one] at hc; exact hc.symm
  have hR0 : R.coeff 1 ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_eq_bot hQlo hRlo
    rwa [add_zero, hQR, ofAdd_zero, one_smul, h0, mul_zero] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_mul_of_newtonFace_eq_singleton hv hQR hQlo hQf hRhi hRf
  exact ⟨Q, R, hQR, hQtop, hQ0, fun i hi ↦ hi.elim (hQlo i) (hQhi i),
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspL σ hle).right,
    hRd, hR0, fun i hi ↦ hi.elim (hRlo i) (hRhi i),
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspR σ hge).right⟩

/-- Left-monic threshold factorization `P = R * Q` at a non-slope `γ`, normalized so both `R`
and `Q` are monic operators supported in `[0, deg]` with nonzero constant terms. -/
theorem exists_monic_left_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ R Q : D, R * Q = P ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) := by
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  have hd_le : d ≤ n := card_newtonSlopes_of_monic (v := v) hmonic hP0 hP ▸
    Multiset.card_le_card (Multiset.filter_le _ _)
  have hface : P.newtonFace v γ = {(d : ℤ)} := by
    simpa only [zero_add] using newtonFace_eq_singleton_of_notMem_newtonSlopes
      (fun i hi ↦ hP i (.inl hi)) (by simpa [ofAdd_zero] using hP0) hγ
  obtain ⟨⟨R₀, Q₀⟩, ⟨hRQ, hRhi, hRf, hQlo, hQ0₁, hQf⟩, _⟩ :=
    existsUnique_left_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hRlo : ∀ i < 0, R₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_mul_lo_zero_left hRQ hQlo (hQ0₁.symm ▸ (one_ne_zero : (1 : K) ≠ 0))
      (fun j hj ↦ hP j (.inl hj)) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_mul_hi_zero_right hRQ hRhi (coeff_ne_zero_of_mem_newtonFace (hRf ▸ Set.mem_singleton _))
      (fun j hj ↦ hP j (.inr (by omega))) hi
  let c : K := Q₀.coeff (ofAdd ((n - d : ℕ) : ℤ))
  have htop : R₀.coeff (ofAdd (d : ℤ)) * (ofAdd (d : ℤ) • c) = 1 := by
    have hc := coeff_mul_eq_top hRhi hQhi
    rw [hRQ, show (d : ℤ) + ((n - d : ℕ) : ℤ) = (n : ℤ) by omega, hmonic] at hc
    exact hc.symm
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, smul_zero, mul_zero] at htop; exact zero_ne_one htop
  let R := R₀ * single 1 c; let Q := single 1 c⁻¹ * Q₀
  have hRQ' : R * Q = P := by
    dsimp [R, Q]; rw [mul_assoc, ← mul_assoc (single 1 c), single_mul_single, one_mul, one_smul,
      mul_inv_cancel₀ hc_ne, ← one_def, one_mul, hRQ]
  have hRc (i : ℤ) : R.coeff (ofAdd i) = R₀.coeff (ofAdd i) * (ofAdd i • c) := by simp [R]
  have hQc (i : ℤ) : Q.coeff (ofAdd i) = c⁻¹ * Q₀.coeff (ofAdd i) := by simp [Q]
  have hR0 : R.coeff 1 ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_eq_bot (fun i hi ↦ by rw [hRc, hRlo i hi, zero_mul])
      (fun i hi ↦ by rw [hQc, hQlo i hi, mul_zero])
    rwa [add_zero, hRQ', ofAdd_zero, one_smul, h0, zero_mul] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_left_mul_of_newtonFace_eq_singleton hv hRQ hRhi hRf hQlo hQf
  have hu (x : K) (hx : x ≠ 0) : IsUnit (single (1 : Multiplicative ℤ) x) :=
    ⟨⟨single 1 x, single 1 x⁻¹, by simp [single_mul_single, hx],
      by simp [single_mul_single, hx]⟩, rfl⟩
  exact ⟨R, Q, hRQ', by rw [hRc]; exact htop, hR0,
    fun i hi ↦ by rw [hRc, hi.elim (hRlo i) (hRhi i), zero_mul],
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_right_of_isUnit hv (hu c hc_ne)] at hσ)).ne' (hspR σ hge).right,
    by rw [hQc, inv_mul_cancel₀ hc_ne],
    by rw [← ofAdd_zero, hQc, ofAdd_zero, hQ0₁, mul_one]; exact inv_ne_zero hc_ne,
    fun i hi ↦ by rw [hQc, hi.elim (hQlo i) (hQhi i), mul_zero],
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_left_of_isUnit hv (hu c⁻¹ (inv_ne_zero hc_ne))] at hσ)).ne'
        (hspL σ hle).right⟩

/-- Threshold direct-sum splitting of `D ⧸ Ideal.span {P}` at any real non-slope `γ` into a
summand with Newton slopes strictly below `γ` and a summand with Newton slopes strictly above
`γ`. -/
theorem exists_quotientSpan_prodEquiv_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff 1 ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ R Q' : D,
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) ∧
      Q'.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q'.coeff 1 ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q'.coeff (ofAdd i) = 0) ∧
      Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) ∧
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
  obtain ⟨Q, R, hQR, hQt, hQ0, hQs, hQsl, hRd, hR0, hRs, hRsl⟩ :=
    exists_monic_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ
  obtain ⟨R', Q', hR'Q', hR'd, _, _, hR'sl, hQ't, hQ'0, hQ's, hQ'sl⟩ :=
    exists_monic_left_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ
  have hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v) :=
    Multiset.disjoint_left.mpr fun h1 h2 ↦ (hRsl _ h1).not_gt (hQ'sl _ h2)
  have hR_eq : R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) := by
    rw [← hQR, newtonSlopes_mul hv (ne_zero_of_monic hQt) (ne_zero_of_monic hRd),
      Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun σ hσ ↦ (hQsl σ hσ).not_gt),
      Multiset.filter_eq_self.mpr hRsl, zero_add]
  have hQ'_eq : Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) := by
    rw [← hR'Q', newtonSlopes_mul hv (ne_zero_of_monic hR'd) (ne_zero_of_monic hQ't),
      Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun σ hσ ↦ (hR'sl σ hσ).not_gt),
      Multiset.filter_eq_self.mpr hQ'sl, zero_add]
  exact ⟨R, Q', hRd, hR0, hRs, hR_eq, hQ't, hQ'0, hQ's, hQ'_eq,
    ⟨quotientSpanProdEquiv hv hQR hR'Q' hQt hQ0 hQs hRd hR0 hRs hQ't hQ'0 hQ's hdisj⟩⟩

end Complete

end DivisionRing

end SkewMonoidAlgebra
