/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Slopes
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Formal threshold splitting of cyclic skew Laurent modules

For a valuation preserved by the integer action on a division ring `K`, disjoint Newton slope
multisets force every linear map between the corresponding cyclic quotients to vanish when the
source operator is nonzero. A bilateral factorization `P = Q * R = R' * Q'` with nonzero product,
equal widths for `Q` and `Q'`, and disjoint slopes for `R` and `Q'` splits the cyclic quotient
of `P` as the product of those of `R` and `Q'`.

For a monic operator supported in `[0, n]` with nonzero constant term and a sequentially
complete valuation, a threshold outside the slopes gives monic factorizations in both orders.
Normalizing by a unit gives a quotient splitting for any nonzero operator into slopes below
and above the threshold.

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
private theorem card_newtonSlopes_of_monic {v : AddValuation K (WithTop ℝ)} {P : D} {n : ℕ}
    (hm : P.coeff (ofAdd (n : ℤ)) = 1) (h0 : P.coeff (ofAdd 0) ≠ 0)
    (hs : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0) :
    (P.newtonSlopes v).card = n := by
  simpa using card_newtonSlopes_of_window (v := v) hs (mt v.top_iff.mp h0)
    (by rw [hm, v.map_one]; exact WithTop.coe_ne_top)

/-! ### Hom-orthogonality and bilateral direct-sum splitting -/

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem eq_zero_of_newtonSlopes_add_eq_of_disjoint
    {v : AddValuation K (WithTop ℝ)} {a B C E : D} {m : ℕ}
    (hcard : (E.newtonSlopes v).card = m)
    (ha : ∀ i : ℤ, i < 0 ∨ (m : ℤ) ≤ i → a.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (B.newtonSlopes v) (E.newtonSlopes v))
    (hsl : a ≠ 0 → a.newtonSlopes v + B.newtonSlopes v = C.newtonSlopes v + E.newtonSlopes v) :
    a = 0 := by
  by_contra hane
  have he := Multiset.inter_add_sub_of_add_eq_add (hsl hane).symm
  rw [Multiset.inter_eq_zero_iff_disjoint.mpr hdisj.symm, zero_add] at he
  have hle : E.newtonSlopes v ≤ a.newtonSlopes v := he.symm.trans_le (Multiset.sub_le_self _ _)
  have hlt := (eq_zero_or_degWidth_lt_of_window_zero ha).resolve_left hane
  have hcard_le := Multiset.card_le_card hle
  rw [hcard, card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp)] at hcard_le
  exact hlt.not_ge hcard_le

private theorem mul_mem_span_of_quotientSpan_apply_mk_one {P₁ P₂ a : D}
    (φ : (D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂}))
    (h : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a) :
    P₁ * a ∈ Ideal.span {P₂} := by
  rw [← Submodule.Quotient.mk_eq_zero, ← TauCeti.map_quotient_mk_eq_mk_mul φ h P₁,
    (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton P₁)), map_zero]

private theorem quotientSpan_linearMap_eq_zero_of_apply_mk_one {P₁ P₂ a : D}
    (φ : (D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂}))
    (h : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a) (ha : a = 0) : φ = 0 := by
  refine Submodule.quot_hom_ext _ _ _ fun x ↦ ?_
  rw [TauCeti.map_quotient_mk_eq_mk_mul φ h x, ha, mul_zero,
    Submodule.Quotient.mk_zero, LinearMap.zero_apply]

/-- Suppose the action preserves the valuation, `P₁ ≠ 0`, and `P₂` is monic with support in
`[0, n₂]` and nonzero constant coefficient. If the Newton slopes are disjoint, every `D`-linear
map from the cyclic module of `P₁` to that of `P₂` vanishes. -/
private theorem subsingleton_quotientSpan_of_monic
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} {n₂ : ℕ} (hP₁ : P₁ ≠ 0)
    (hmonic₂ : P₂.coeff (ofAdd (n₂ : ℤ)) = 1) (hP₂0 : P₂.coeff (ofAdd 0) ≠ 0)
    (hP₂ : ∀ i : ℤ, i < 0 ∨ (n₂ : ℤ) < i → P₂.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun φ ↦ by
    obtain ⟨a, hmk, ha⟩ := exists_window_representative (hmonic₂.symm ▸ isUnit_one)
      (by rw [← ofAdd_zero]; exact hP₂0.isUnit) hP₂ (φ (Submodule.Quotient.mk 1))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (mul_mem_span_of_quotientSpan_apply_mk_one φ hmk)
    have ha0 : a = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint
      (card_newtonSlopes_of_monic hmonic₂ hP₂0 hP₂) ha hdisj
      (B := P₁) (C := b) fun hane ↦ by
      have hbne : b ≠ 0 := fun h0 ↦ mul_ne_zero hP₁ hane (by rw [← hb, h0, zero_mul])
      rw [add_comm, ← newtonSlopes_mul hv hP₁ hane, ← hb,
        newtonSlopes_mul hv hbne (ne_zero_of_coeff_ne_zero (hmonic₂.trans_ne one_ne_zero))]
    exact quotientSpan_linearMap_eq_zero_of_apply_mk_one φ hmk ha0

/-- With a nonzero source relation, disjoint slopes force every cyclic quotient map to vanish. -/
theorem subsingleton_linearMap_quotientSpan_of_disjoint_newtonSlopes
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} (hP₁ : P₁ ≠ 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) := by
  by_cases hP₂ : P₂ = 0
  · refine (subsingleton_iff_forall_eq 0).mpr fun φ ↦ ?_
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
    have hmul := mul_mem_span_of_quotientSpan_apply_mk_one φ ha.symm
    rw [hP₂, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hmul
    exact quotientSpan_linearMap_eq_zero_of_apply_mk_one φ ha.symm
      ((mul_eq_zero.mp hmul).resolve_left hP₁)
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP₂
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P₂]
  exact subsingleton_quotientSpan_of_monic hv hP₁ hm h0 hs
    (by rw [newtonSlopes_mul_left_of_isUnit hv u.isUnit]; exact hdisj)

/-- The common left multiples of the two right factors are exactly the left multiples
of the original operator when their slopes are disjoint and the widths match. -/
theorem inf_span_singleton_eq_of_disjoint_newtonSlopes {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hP : P ≠ 0) (hwidth : Q.degWidth = Q'.degWidth)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) :
    Ideal.span {R} ⊓ Ideal.span {Q'} = Ideal.span {P} := by
  refine le_antisymm ?_ (le_inf (hQR ▸ Submodule.span_singleton_mul_le Q R)
    (hR'Q' ▸ Submodule.span_singleton_mul_le R' Q'))
  have hQ : Q ≠ 0 := left_ne_zero_of_mul (hQR.symm ▸ hP)
  have hR : R ≠ 0 := right_ne_zero_of_mul (hQR.symm ▸ hP)
  have hQ' : Q' ≠ 0 := right_ne_zero_of_mul (hR'Q'.symm ▸ hP)
  intro f hf
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hf.1
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hf.2
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hQ
  obtain ⟨s, r, hsr, hr⟩ := exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hm hs h0.isUnit a
  have h1 : f = s * u.val * P + r * R := by
    rw [← ha, hsr, add_mul]
    simp only [mul_assoc, hQR]
  have hrQ' : r * R = (b - s * u.val * R') * Q' := by
    rw [sub_mul, mul_assoc _ R', hR'Q', hb, h1, add_sub_cancel_left]
  have hcard : (Q'.newtonSlopes v).card = Q.degWidth :=
    (card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp) Q').trans hwidth.symm
  have hr0 : r = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint hcard hr hdisj
    (B := R) (C := b - s * u.val * R') fun hrne ↦ by
    have hcne : b - s * u.val * R' ≠ 0 := fun h ↦
      mul_ne_zero hrne hR (by rw [hrQ', h, zero_mul])
    rw [← newtonSlopes_mul hv hrne hR, hrQ', newtonSlopes_mul hv hcne hQ']
  exact Ideal.mem_span_singleton'.mpr ⟨s * u.val, by rw [h1, hr0, zero_mul, add_zero]⟩

private theorem finrank_quotientSpan_prod {P Q R Q' : D}
    (hQR : Q * R = P) (hP : P ≠ 0) (hQ' : Q' ≠ 0) (hwidth : Q.degWidth = Q'.degWidth) :
    Module.finrank K (D ⧸ Ideal.span {P}) =
      Module.finrank K ((D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
  have hQ : Q ≠ 0 := left_ne_zero_of_mul (hQR.symm ▸ hP)
  have hR : R ≠ 0 := right_ne_zero_of_mul (hQR.symm ▸ hP)
  have := finite_quotientSpan_of_ne_zero hR
  have := finite_quotientSpan_of_ne_zero hQ'
  rw [Module.finrank_prod, finrank_quotient_span_eq_degWidth,
    finrank_quotient_span_eq_degWidth, finrank_quotient_span_eq_degWidth,
    ← hQR, degWidth_mul hQ hR, hwidth, add_comm]

private theorem quotientSpanProdMap_bijective {P Q R R' Q' : D}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hP : P ≠ 0) (hwidth : Q.degWidth = Q'.degWidth)
    (hker : ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ).ker = Ideal.span {P}) :
    Function.Bijective (Submodule.liftQ (Ideal.span {P})
      ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ) hker.ge) := by
  let ψ := (Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ
  let φ := Submodule.liftQ (Ideal.span {P}) ψ hker.ge
  have hinj : Function.Injective φ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  have hR : R ≠ 0 := right_ne_zero_of_mul (hQR.symm ▸ hP)
  have hQ' : Q' ≠ 0 := right_ne_zero_of_mul (hR'Q'.symm ▸ hP)
  have := finite_quotientSpan_of_ne_zero hP
  have := finite_quotientSpan_of_ne_zero hR
  have := finite_quotientSpan_of_ne_zero hQ'
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.restrictScalars K)
      (finrank_quotientSpan_prod hQR hP hQ' hwidth)).mp hinj⟩

/-- Two factorizations of a nonzero operator split its cyclic quotient if the right factors
have disjoint Newton slopes and the first left factor has the width of the second right factor. -/
def quotientSpanProdEquiv {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hP : P ≠ 0) (hwidth : Q.degWidth = Q'.degWidth)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) :
    (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}) :=
  let ψ := (Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ
  have hker : LinearMap.ker ψ = Ideal.span {P} := by
    unfold ψ
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
    exact inf_span_singleton_eq_of_disjoint_newtonSlopes hv hQR hR'Q' hP hwidth hdisj
  LinearEquiv.ofBijective (Submodule.liftQ (Ideal.span {P}) ψ hker.ge)
    (quotientSpanProdMap_bijective hQR hR'Q' hP hwidth hker)

/-- Evaluation formula for `quotientSpanProdEquiv` on representatives. -/
@[simp]
theorem quotientSpanProdEquiv_apply_mk {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hP : P ≠ 0) (hwidth : Q.degWidth = Q'.degWidth)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) (f : D) :
    quotientSpanProdEquiv hv hQR hR'Q' hP hwidth hdisj
      (Submodule.Quotient.mk f) = (Submodule.Quotient.mk f, Submodule.Quotient.mk f) := by
  rw [quotientSpanProdEquiv, LinearEquiv.ofBijective_apply, Submodule.liftQ_apply,
    LinearMap.prod_apply, Function.prod_apply]
  simp only [Submodule.mkQ_apply]

/-! ### Monic threshold factorizations and formal splitting -/

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem threshold_face {v : AddValuation K (WithTop ℝ)} {P : D} {n : ℕ} {γ : ℝ}
    (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    d ≤ n ∧ P.newtonFace v γ = {(d : ℤ)} := by
  let d := ((P.newtonSlopes v).filter (· < γ)).card
  have hd_le : d ≤ n := by
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    simpa using card_newtonSlopes_le_of_window (v := v) hP
  have hface : P.newtonFace v γ = {(d : ℤ)} := by
    simpa only [zero_add] using newtonFace_eq_singleton_of_notMem_newtonSlopes
      (v := v) (fun i hi ↦ hP i (.inl hi)) (mt v.top_iff.mp hP0) hγ
  exact ⟨hd_le, hface⟩

section Complete

variable {v : AddValuation K (WithTop ℝ)}
  (hcomplete : v.IsSeqComplete) (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hcomplete hv

/-- Threshold factorization with the low slopes on the right, `P = Q * R` at a non-slope `γ`,
normalized so both `Q`
and `R` are monic operators supported in `[0, deg]` with nonzero constant terms. -/
theorem exists_monic_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    ∃ Q R : D, Q * R = P ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) := by
  subst d
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hP0 hP hγ
  obtain ⟨⟨Q, R⟩, ⟨hQR, hQlo, hQf, hRhi, hRd, hRf⟩, _⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hQ0 : Q.coeff (ofAdd 0) ≠ 0 := coeff_ne_zero_of_newtonFace_eq_singleton hQf
  have hRlo : ∀ i < 0, R.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_left_lowest_regular hQR hQlo
      hQ0.isUnit.isRegular.left.mem_nonZeroDivisorsLeft
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_right_leading_regular hQR hRhi
      (by rw [hRd]; exact one_mem _)
      (fun j hj ↦ hP j (.inr (by omega))) hi
  have hQtop : Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 := by
    have hc := coeff_mul_add_of_upper_bounds hQhi hRhi
    rw [hQR, show ((n - d : ℕ) : ℤ) + (d : ℤ) = (n : ℤ) by omega, hmonic, hRd, smul_one,
      mul_one] at hc; exact hc.symm
  have hR0 : R.coeff (ofAdd 0) ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_add_of_lower_bounds hQlo hRlo
    rwa [add_zero, hQR, h0, ofAdd_zero, one_smul, mul_zero] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_mul_of_newtonFace_eq_singleton hv hQR hQlo hQf hRhi hRf
  exact ⟨Q, R, hQR, hQtop, hQ0, fun i hi ↦ hi.elim (hQlo i) (hQhi i),
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspL σ hle).right,
    hRd, hR0, fun i hi ↦ hi.elim (hRlo i) (hRhi i),
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp hσ).ne' (hspR σ hge).right⟩

/-- Threshold factorization with the low slopes on the left, `P = R * Q` at a non-slope `γ`,
normalized so both `R`
and `Q` are monic operators supported in `[0, deg]` with nonzero constant terms. -/
theorem exists_monic_left_mul_of_notMem_newtonSlopes {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    ∃ R Q : D, R * Q = P ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) := by
  subst d
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hP0 hP hγ
  obtain ⟨⟨R₀, Q₀⟩, ⟨hRQ, hRhi, hRf, hQlo, hQ0₁, hQf⟩, _⟩ :=
    existsUnique_left_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hRlo : ∀ i < 0, R₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_right_lowest_regular hRQ hQlo
      (by rw [ofAdd_zero, hQ0₁]; exact one_mem _)
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_left_leading_regular hRQ hRhi
      (coeff_ne_zero_of_newtonFace_eq_singleton hRf).isUnit.isRegular.left.mem_nonZeroDivisorsLeft
      (fun j hj ↦ hP j (.inr (by omega))) hi
  let c : K := Q₀.coeff (ofAdd ((n - d : ℕ) : ℤ))
  have htop : R₀.coeff (ofAdd (d : ℤ)) * (ofAdd (d : ℤ) • c) = 1 := by
    have hc := coeff_mul_add_of_upper_bounds hRhi hQhi
    rw [hRQ, show (d : ℤ) + ((n - d : ℕ) : ℤ) = (n : ℤ) by omega, hmonic] at hc
    exact hc.symm
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, smul_zero, mul_zero] at htop; exact zero_ne_one htop
  let R := R₀ * single 1 c; let Q := single 1 c⁻¹ * Q₀
  have hRQ' : R * Q = P := by
    have hc : (single 1 c : D) * single 1 c⁻¹ = 1 := by
      simp [single_mul_single, mul_inv_cancel₀ hc_ne]
    dsimp [R, Q]
    rw [mul_assoc, ← mul_assoc (single 1 c), hc, one_mul, hRQ]
  have hRc (i : ℤ) : R.coeff (ofAdd i) = R₀.coeff (ofAdd i) * (ofAdd i • c) := by simp [R]
  have hQc (i : ℤ) : Q.coeff (ofAdd i) = c⁻¹ * Q₀.coeff (ofAdd i) := by simp [Q]
  have hR0 : R.coeff (ofAdd 0) ≠ 0 := fun h0 ↦ hP0 <| by
    have hc := coeff_mul_add_of_lower_bounds (fun i hi ↦ by rw [hRc, hRlo i hi, zero_mul])
      (fun i hi ↦ by rw [hQc, hQlo i hi, mul_zero])
    rwa [add_zero, hRQ', h0, ofAdd_zero, one_smul, zero_mul] at hc
  obtain ⟨hspL, hspR⟩ :=
    newtonSlopeMultiplicity_eq_of_left_mul_of_newtonFace_eq_singleton hv hRQ hRhi hRf hQlo hQf
  have hu (x : K) (hx : x ≠ 0) : IsUnit (single (1 : Multiplicative ℤ) x) :=
    isUnit_single isUnit_one (IsUnit.mk0 x hx)
  exact ⟨R, Q, hRQ', by rw [hRc]; exact htop, hR0,
    fun i hi ↦ by rw [hRc, hi.elim (hRlo i) (hRhi i), zero_mul],
    fun σ hσ ↦ lt_of_not_ge fun hge ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_right_of_isUnit hv (hu c hc_ne)] at hσ)).ne' (hspR σ hge).right,
    by rw [hQc, inv_mul_cancel₀ hc_ne],
    by rw [hQc, ofAdd_zero, hQ0₁, mul_one]; exact inv_ne_zero hc_ne,
    fun i hi ↦ by rw [hQc, hi.elim (hQlo i) (hQhi i), mul_zero],
    fun σ hσ ↦ lt_of_not_ge fun hle ↦ (mem_newtonSlopes_iff.mp (by
      rwa [newtonSlopes_mul_left_of_isUnit hv (hu c⁻¹ (inv_ne_zero hc_ne))] at hσ)).ne'
        (hspL σ hle).right⟩

/-- Threshold direct-sum splitting of `D ⧸ Ideal.span {P}` at any real non-slope `γ` into a
summand with Newton slopes strictly below `γ` and a summand with Newton slopes strictly above
`γ`. -/
private theorem exists_quotientSpan_prodEquiv_of_monic {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ R Q' : D,
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) ∧
      Q'.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q'.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q'.coeff (ofAdd i) = 0) ∧
      Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) ∧
      ∃ e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}),
        ∀ f : D, e (Submodule.Quotient.mk f) =
          (Submodule.Quotient.mk f, Submodule.Quotient.mk f) := by
  obtain ⟨Q, R, hQR, hQt, hQ0, hQs, hQsl, hRd, hR0, hRs, hRsl⟩ :=
    exists_monic_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ rfl
  obtain ⟨R', Q', hR'Q', hR'd, _, _, hR'sl, hQ't, hQ'0, hQ's, hQ'sl⟩ :=
    exists_monic_left_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ rfl
  have hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v) :=
    Multiset.disjoint_left.mpr fun h1 h2 ↦ (hRsl _ h1).not_gt (hQ'sl _ h2)
  have hR_eq : R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) := by
    exact filter_newtonSlopes_mul hv hQR
      (exists_valuation_coeff_ne_top (ne_zero_of_coeff_ne_zero (hQt.trans_ne one_ne_zero)) v)
      (· < γ) (fun σ hσ ↦ (hQsl σ hσ).not_gt) hRsl
  have hQ'_eq : Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) := by
    exact filter_newtonSlopes_mul hv hR'Q'
      (exists_valuation_coeff_ne_top (ne_zero_of_coeff_ne_zero (hR'd.trans_ne one_ne_zero)) v)
      (γ < ·) (fun σ hσ ↦ (hR'sl σ hσ).not_gt) hQ'sl
  exact ⟨R, Q', hRd, hR0, hRs, hR_eq, hQ't, hQ'0, hQ's, hQ'_eq,
    ⟨quotientSpanProdEquiv hv hQR hR'Q' (ne_zero_of_coeff_ne_zero (hmonic.trans_ne one_ne_zero)) (by
      rw [← card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp),
        ← card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp),
        card_newtonSlopes_of_monic hQt hQ0 hQs, card_newtonSlopes_of_monic hQ't hQ'0 hQ's])
      hdisj, fun f ↦ quotientSpanProdEquiv_apply_mk ..⟩⟩

/-- A nonzero operator over a complete valued division ring with valuation-preserving action
splits at every threshold outside its Newton slopes. The factors are normalized to start at zero. -/
theorem exists_quotientSpan_prodEquiv_of_notMem_newtonSlopes {P : D} {γ : ℝ} (hP : P ≠ 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
    ∃ R Q' : D,
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) ∧
      Q'.coeff (ofAdd ((P.degWidth - d : ℕ) : ℤ)) = 1 ∧ Q'.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((P.degWidth - d : ℕ) : ℤ) < i → Q'.coeff (ofAdd i) = 0) ∧
      Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) ∧
      ∃ e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}),
        ∀ f : D, e (Submodule.Quotient.mk f) =
          (Submodule.Quotient.mk f, Submodule.Quotient.mk f) := by
  subst d
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP
  have he := newtonSlopes_mul_left_of_isUnit hv (Q := P) u.isUnit
  have h := exists_quotientSpan_prodEquiv_of_monic hcomplete hv hm h0 hs
    (show γ ∉ ((u : D) * P).newtonSlopes v by rwa [he])
  rwa [he, Ideal.span_singleton_mul_left_unit u.isUnit] at h

end Complete

end DivisionRing

end SkewMonoidAlgebra
