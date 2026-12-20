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

Let `K` be a division ring with an action of `Multiplicative ℤ` by ring automorphisms and let
`D = SkewMonoidAlgebra K (Multiplicative ℤ)`. Every monic operator `P ∈ D` supported in `[0, n]`
with nonzero constant term gives a finite-dimensional quotient `D ⧸ Ideal.span {P}` of dimension
`n` over `K`, spanned by the classes of `1, Φ, …, Φ^(n - 1)`.

For a valuation `v : AddValuation K (WithTop ℝ)`
preserved by the `ℤ`-action, cyclic quotients of nonzero operators with disjoint
Newton slope multisets admit only
the zero `D`-linear map between them, and a bilateral factorization `P = Q * R = R' * Q'` with
monic factors `Q, R, Q'` supported in their degree windows with nonzero constant terms,
`deg Q = deg Q'`, and disjoint slopes for `R` and `Q'`, induces a direct-sum splitting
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
    (hEm : E.coeff (ofAdd (m : ℤ)) = 1) (hE0 : E.coeff (ofAdd 0) ≠ 0)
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
  have hlt := (eq_zero_or_degWidth_lt_of_window_zero ha).resolve_left hane
  have hcard_le := Multiset.card_le_card hle
  rw [card_newtonSlopes_of_monic hEm hE0 hEs,
    card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp)] at hcard_le
  exact hlt.not_ge hcard_le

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
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
    obtain ⟨q, a, hqa, ha⟩ :=
      exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic₂ hP₂
        hP₂0.isUnit f
    have hmk : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk a := by
      rw [← hf, hqa, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩), zero_add]
    have hP₁a : P₁ * a ∈ Ideal.span {P₂} := by
      rw [← Submodule.Quotient.mk_eq_zero]
      rw [← TauCeti.map_quotient_mk_eq_mk_mul φ hmk P₁,
        (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton P₁)), map_zero]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hP₁a
    have ha0 : a = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint hmonic₂ hP₂0 hP₂ ha hdisj
      (B := P₁) (C := b) fun hane ↦ by
      have hbne : b ≠ 0 := fun h0 ↦ mul_ne_zero hP₁ hane (by rw [← hb, h0, zero_mul])
      rw [add_comm, ← newtonSlopes_mul hv hP₁ hane, ← hb,
        newtonSlopes_mul hv hbne (ne_zero_of_coeff_eq_one hmonic₂)]
    refine Submodule.quot_hom_ext _ _ _ fun x ↦ ?_
    rw [TauCeti.map_quotient_mk_eq_mk_mul φ hmk x, ha0, mul_zero,
      Submodule.Quotient.mk_zero, LinearMap.zero_apply]

/-- Cyclic quotients by nonzero operators with disjoint Newton slopes are Hom-orthogonal. -/
theorem subsingleton_linearMap_quotientSpan_of_disjoint_newtonSlopes
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) := by
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP₂
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P₂]
  exact subsingleton_quotientSpan_of_monic hv hP₁ hm h0 hs
    (by rw [newtonSlopes_mul_left_of_isUnit hv u.isUnit]; exact hdisj)

/-- If a monic operator `P` factors in both orders as `P = Q * R = R' * Q'` with `R` and `Q'`
having disjoint Newton slopes, and `Q, R, Q'` monic with nonzero constant terms in their degree
windows and `deg Q = deg Q'`, then `D ⧸ Ideal.span {P}` splits as
`(D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})`. -/
def quotientSpanProdEquiv {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D} {m d : ℕ}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hQm : Q.coeff (ofAdd (m : ℤ)) = 1) (hQ0 : Q.coeff (ofAdd 0) ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q.coeff (ofAdd i) = 0)
    (hRd : R.coeff (ofAdd (d : ℤ)) = 1) (hR0 : R.coeff (ofAdd 0) ≠ 0)
    (hRs : ∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0)
    (hQ'm : Q'.coeff (ofAdd (m : ℤ)) = 1) (hQ'0 : Q'.coeff (ofAdd 0) ≠ 0)
    (hQ's : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q'.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) :
    (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}) :=
  let φ : (D ⧸ Ideal.span {P}) →ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'}) :=
    Submodule.liftQ (Ideal.span {P}) ((Ideal.span {R}).mkQ.prod (Ideal.span {Q'}).mkQ) fun x hx ↦ by
      refine LinearMap.mem_ker.mpr ?_
      simp only [LinearMap.prod_apply, Function.prod_apply,
        Submodule.mkQ_apply, Prod.mk_eq_zero,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨Submodule.span_singleton_mul_le Q R (hQR.symm ▸ hx),
        Submodule.span_singleton_mul_le R' Q' (hR'Q'.symm ▸ hx)⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [φ, Submodule.liftQ_apply, LinearMap.prod_apply, Function.prod_apply,
      Submodule.mkQ_apply,
      Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx.1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx.2
    obtain ⟨s, r, hsr, hr⟩ :=
      exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hQm hQs
        hQ0.isUnit a
    have hrQ' : r * R = (b - s * R') * Q' := by
      have h1 : f = s * P + r * R := by rw [← ha, hsr, add_mul, mul_assoc, hQR]
      rw [sub_mul, mul_assoc, hR'Q', hb, h1, add_sub_cancel_left]
    have hr0 : r = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint hQ'm hQ'0 hQ's hr hdisj
      (B := R) (C := b - s * R') fun hrne ↦ by
      have hcne : b - s * R' ≠ 0 := fun h0 ↦
        mul_ne_zero hrne (ne_zero_of_coeff_eq_one hRd) (by rw [hrQ', h0, zero_mul])
      rw [← newtonSlopes_mul hv hrne (ne_zero_of_coeff_eq_one hRd), hrQ',
        newtonSlopes_mul hv hcne (ne_zero_of_coeff_eq_one hQ'm)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨s, by rw [← ha, hsr, hr0, add_zero, mul_assoc, hQR]⟩)
  have hsurj : Function.Surjective φ := by
    obtain ⟨hPm, hP0, hPs⟩ := isMonicWin_mul hQm hQ0 hQs hRd hR0 hRs
    have hPm' : P.coeff (ofAdd ((m + d : ℕ) : ℤ)) = 1 := hQR ▸ hPm
    have hP0' : P.coeff (ofAdd 0) ≠ 0 := hQR ▸ hP0
    have hPs' : ∀ i : ℤ, i < 0 ∨ ((m + d : ℕ) : ℤ) < i → P.coeff (ofAdd i) = 0 := hQR ▸ hPs
    have := finite_quotientSpan hPm' hP0'.isUnit hPs'
    have := finite_quotientSpan hRd hR0.isUnit hRs
    have := finite_quotientSpan hQ'm hQ'0.isUnit hQ's
    have hdim : Module.finrank K (D ⧸ Ideal.span {P}) =
        Module.finrank K ((D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
      rw [Module.finrank_prod, finrank_quotientSpan hPm' hP0'.isUnit hPs',
        finrank_quotientSpan hRd hR0.isUnit hRs,
        finrank_quotientSpan hQ'm hQ'0.isUnit hQ's, add_comm]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.restrictScalars K)
      hdim).mp hinj
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-- Evaluation formula for `quotientSpanProdEquiv` on representatives. -/
@[simp]
theorem quotientSpanProdEquiv_apply_mk {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x) {P Q R R' Q' : D} {m d : ℕ}
    (hQR : Q * R = P) (hR'Q' : R' * Q' = P)
    (hQm : Q.coeff (ofAdd (m : ℤ)) = 1) (hQ0 : Q.coeff (ofAdd 0) ≠ 0)
    (hQs : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q.coeff (ofAdd i) = 0)
    (hRd : R.coeff (ofAdd (d : ℤ)) = 1) (hR0 : R.coeff (ofAdd 0) ≠ 0)
    (hRs : ∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0)
    (hQ'm : Q'.coeff (ofAdd (m : ℤ)) = 1) (hQ'0 : Q'.coeff (ofAdd 0) ≠ 0)
    (hQ's : ∀ i : ℤ, i < 0 ∨ (m : ℤ) < i → Q'.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v)) (f : D) :
    quotientSpanProdEquiv hv hQR hR'Q' hQm hQ0 hQs hRd hR0 hRs hQ'm hQ'0 hQ's hdisj
      (Submodule.Quotient.mk f) = (Submodule.Quotient.mk f, Submodule.Quotient.mk f) := by
  simp only [quotientSpanProdEquiv]
  erw [LinearEquiv.ofBijective_apply, Submodule.liftQ_apply, LinearMap.prod_apply]
  exact Prod.ext (Submodule.mkQ_apply _ _) (Submodule.mkQ_apply _ _)

/-! ### Monic threshold factorizations and formal splitting -/

omit [MulSemiringAction (Multiplicative ℤ) K] in
private theorem threshold_face {v : AddValuation K (WithTop ℝ)} {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    d ≤ n ∧ P.newtonFace v γ = {(d : ℤ)} := by
  let d := ((P.newtonSlopes v).filter (· < γ)).card
  have hd_le : d ≤ n := card_newtonSlopes_of_monic (v := v) hmonic hP0 hP ▸
    Multiset.card_le_card (Multiset.filter_le _ _)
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
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ Q R : D, Q * R = P ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) := by
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hmonic hP0 hP hγ
  obtain ⟨⟨Q, R⟩, ⟨hQR, hQlo, hQf, hRhi, hRd, hRf⟩, _⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hQ0 : Q.coeff (ofAdd 0) ≠ 0 := by
    have h0 := coeff_ne_zero_of_mem_newtonFace (hQf ▸ Set.mem_singleton (0 : ℤ))
    exact h0
  have hRlo : ∀ i < 0, R.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_left_lowest_ne_zero hQR hQlo hQ0
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_right_leading_ne_zero hQR hRhi (hRd.symm ▸ one_ne_zero)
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
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ R Q : D, R * Q = P ∧
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ R.newtonSlopes v, σ < γ) ∧
      Q.coeff (ofAdd ((n - d : ℕ) : ℤ)) = 1 ∧ Q.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((n - d : ℕ) : ℤ) < i → Q.coeff (ofAdd i) = 0) ∧
      (∀ σ ∈ Q.newtonSlopes v, γ < σ) := by
  set d := ((P.newtonSlopes v).filter (· < γ)).card
  obtain ⟨hd_le, hface⟩ := threshold_face hmonic hP0 hP hγ
  obtain ⟨⟨R₀, Q₀⟩, ⟨hRQ, hRhi, hRf, hQlo, hQ0₁, hQf⟩, _⟩ :=
    existsUnique_left_mul_of_newtonFace_eq_singleton hcomplete hv P γ (d : ℤ) hface
  have hRlo : ∀ i < 0, R₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_right_lowest_ne_zero hRQ hQlo
      (by rw [ofAdd_zero, hQ0₁]; exact one_ne_zero)
      (fun j hj ↦ hP j (.inl (by omega))) hi
  have hQhi : ∀ i, ((n - d : ℕ) : ℤ) < i → Q₀.coeff (ofAdd i) = 0 := fun _ hi ↦
    coeff_eq_zero_of_mul_eq_of_left_leading_ne_zero hRQ hRhi
      (coeff_ne_zero_of_mem_newtonFace (hRf ▸ Set.mem_singleton _))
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
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
  obtain ⟨Q, R, hQR, hQt, hQ0, hQs, hQsl, hRd, hR0, hRs, hRsl⟩ :=
    exists_monic_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ
  obtain ⟨R', Q', hR'Q', hR'd, _, _, hR'sl, hQ't, hQ'0, hQ's, hQ'sl⟩ :=
    exists_monic_left_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ
  have hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v) :=
    Multiset.disjoint_left.mpr fun h1 h2 ↦ (hRsl _ h1).not_gt (hQ'sl _ h2)
  have hR_eq : R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) := by
    exact filter_newtonSlopes_mul hv hQR
      (ne_zero_of_coeff_eq_one hQt) (ne_zero_of_coeff_eq_one hRd)
      (· < γ) (fun σ hσ ↦ (hQsl σ hσ).not_gt) hRsl
  have hQ'_eq : Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) := by
    exact filter_newtonSlopes_mul hv hR'Q'
      (ne_zero_of_coeff_eq_one hR'd) (ne_zero_of_coeff_eq_one hQ't)
      (γ < ·) (fun σ hσ ↦ (hR'sl σ hσ).not_gt) hQ'sl
  exact ⟨R, Q', hRd, hR0, hRs, hR_eq, hQ't, hQ'0, hQ's, hQ'_eq,
    ⟨quotientSpanProdEquiv hv hQR hR'Q' hQt hQ0 hQs hRd hR0 hRs hQ't hQ'0 hQ's hdisj⟩⟩

/-- A nonzero operator over a complete valued division ring with valuation-preserving action
splits at every threshold outside its Newton slopes. The factors are normalized to start at zero. -/
theorem exists_quotientSpan_prodEquiv_of_notMem_newtonSlopes {P : D} {γ : ℝ} (hP : P ≠ 0)
    (hγ : γ ∉ P.newtonSlopes v) :
    let d := ((P.newtonSlopes v).filter (· < γ)).card
    ∃ R Q' : D,
      R.coeff (ofAdd (d : ℤ)) = 1 ∧ R.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ (d : ℤ) < i → R.coeff (ofAdd i) = 0) ∧
      R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) ∧
      Q'.coeff (ofAdd ((P.degWidth - d : ℕ) : ℤ)) = 1 ∧ Q'.coeff (ofAdd 0) ≠ 0 ∧
      (∀ i : ℤ, i < 0 ∨ ((P.degWidth - d : ℕ) : ℤ) < i → Q'.coeff (ofAdd i) = 0) ∧
      Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) ∧
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {R}) × (D ⧸ Ideal.span {Q'})) := by
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP
  have he := newtonSlopes_mul_left_of_isUnit hv (Q := P) u.isUnit
  have h := exists_quotientSpan_prodEquiv_of_monic hcomplete hv hm h0 hs
    (show γ ∉ ((u : D) * P).newtonSlopes v by rwa [he])
  rwa [he, Ideal.span_singleton_mul_left_unit u.isUnit] at h

end Complete

end DivisionRing

end SkewMonoidAlgebra
