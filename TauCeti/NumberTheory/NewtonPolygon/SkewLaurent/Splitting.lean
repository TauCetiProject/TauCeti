/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.MonicFactorization
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Formal threshold splitting of cyclic skew Laurent modules

For a valuation preserved by the integer action on a division ring `K`, disjoint Newton slope
multisets force every linear map between the corresponding cyclic quotients to vanish when the
source operator is nonzero. Equivalently, a nonzero operator `A` kills no nonzero element of the
cyclic module `D ⧸ D R` over the skew Laurent operator ring `D` when the slopes of `A` and `R` are
disjoint.

A bilateral factorization `P = Q * R = R' * Q'` with nonzero product, equal widths for `Q` and
`Q'`, and disjoint slopes for `R` and `Q'` splits the cyclic quotient of `P` as the product of
those of `R` and `Q'`.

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

/-- Suppose the action preserves the valuation, `P₁ ≠ 0`, and `P₂` is monic with support in
`[0, n₂]` and nonzero constant coefficient. If the Newton slopes are disjoint, every `D`-linear
map from the cyclic module of `P₁` to that of `P₂` vanishes. -/
private theorem subsingleton_quotient_span_of_monic
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} {n₂ : ℕ} (hP₁ : P₁ ≠ 0)
    (hmonic₂ : P₂.coeff (ofAdd (n₂ : ℤ)) = 1) (hP₂0 : P₂.coeff (ofAdd 0) ≠ 0)
    (hP₂ : ∀ i : ℤ, i < 0 ∨ (n₂ : ℤ) < i → P₂.coeff (ofAdd i) = 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) :=
  subsingleton_iff_forall_eq 0 |>.mpr fun φ ↦ by
    obtain ⟨a, hmk, ha⟩ := exists_window_representative (hmonic₂.symm ▸ isUnit_one)
      hP₂0.isUnit hP₂ (φ (Submodule.Quotient.mk 1))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
      (φ.mul_mem_span_of_quotSpanSingleton_apply_mk_one hmk)
    have ha0 : a = 0 := eq_zero_of_newtonSlopes_add_eq_of_disjoint
      (card_newtonSlopes_of_monic hmonic₂ hP₂0 hP₂) ha hdisj
      (B := P₁) (C := b) fun hane ↦ by
      have hbne : b ≠ 0 := fun h0 ↦ mul_ne_zero hP₁ hane (by rw [← hb, h0, zero_mul])
      have hP₂ne : P₂ ≠ 0 := ne_zero_of_coeff_ne_zero hP₂0
      rw [add_comm, ← newtonSlopes_mul hv hP₁ hane, ← hb, newtonSlopes_mul hv hbne hP₂ne]
    exact Submodule.linearMap_qext _ (LinearMap.ext_ring (by simp [hmk, ha0]))

/-- If the action preserves the valuation, disjoint Newton slopes and a nonzero source relation
force every linear map between the cyclic quotients to vanish. -/
theorem subsingleton_linearMap_quotient_span_of_disjoint_newtonSlopes
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P₁ P₂ : D} (hP₁ : P₁ ≠ 0)
    (hdisj : Disjoint (P₁.newtonSlopes v) (P₂.newtonSlopes v)) :
    Subsingleton ((D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂})) := by
  by_cases hP₂ : P₂ = 0
  · refine (subsingleton_iff_forall_eq 0).mpr fun φ ↦ ?_
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
    have hmul := φ.mul_mem_span_of_quotSpanSingleton_apply_mk_one ha.symm
    rw [hP₂, Submodule.span_zero_singleton, Submodule.mem_bot] at hmul
    have ha0 := (mul_eq_zero.mp hmul).resolve_left hP₁
    exact Submodule.linearMap_qext _ (LinearMap.ext_ring (by simp [← ha, ha0]))
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP₂
  rw [← Ideal.span_singleton_mul_left_unit u.isUnit P₂]
  exact subsingleton_quotient_span_of_monic hv hP₁ hm h0 hs
    (by rw [newtonSlopes_mul_left_of_isUnit hv u.isUnit]; exact hdisj)

/-- **No solutions across disjoint slopes.** Suppose the action preserves the valuation, `A` is
nonzero, and `A` and `R` have disjoint Newton slopes. If `A * U` lies in the left ideal `D R`, so
does `U`. Equivalently, `A` kills no nonzero element of `D ⧸ D R`. -/
theorem mem_span_singleton_of_mul_mem_span_singleton_of_disjoint_newtonSlopes
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {A R U : D} (hA : A ≠ 0) (hdisj : Disjoint (A.newtonSlopes v) (R.newtonSlopes v))
    (h : A * U ∈ Ideal.span {R}) : U ∈ Ideal.span {R} := by
  have := subsingleton_linearMap_quotient_span_of_disjoint_newtonSlopes hv hA hdisj
  -- Right multiplication by `U` descends to a map `D ⧸ D A → D ⧸ D R`, which must vanish.
  let φ := Submodule.mapQ (Ideal.span {A}) (Ideal.span {R}) (LinearMap.toSpanSingleton D D U)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  have hφ : φ (Submodule.Quotient.mk 1) = 0 := by rw [Subsingleton.elim φ 0, LinearMap.zero_apply]
  simpa [φ] using hφ

/-- Suppose `P = Q * R = R' * Q'` is nonzero and the action preserves the valuation. If the
right factors `R` and `Q'` have disjoint Newton slopes and `Q` and `Q'` have equal widths, the
common left multiples of `R` and `Q'` are exactly the left multiples of `P`. -/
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

/-- If the action preserves the valuation, two factorizations of a nonzero operator split its
cyclic quotient when the right factors have disjoint Newton slopes and the first left factor
has the width of the second right factor. -/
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
    (liftQ_prod_mkQ_bijective hP (by
      have hne : Q * R ≠ 0 := hQR.symm ▸ hP
      rw [← hQR, degWidth_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
        hwidth, add_comm]) hker)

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

/-! ### Formal threshold splitting -/

section Complete

variable {v : AddValuation K (WithTop ℝ)}
  (hcomplete : v.IsSeqComplete) (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hcomplete hv

/-- Suppose the action preserves a sequentially complete valuation and `P` is monic with support
in `[0, n]` and nonzero constant coefficient. A real threshold `γ` outside its Newton slopes
splits the cyclic quotient into summands with slopes strictly below and strictly above `γ`. -/
private theorem exists_linearEquiv_quotient_span_prod_of_monic {P : D} {n : ℕ} {γ : ℝ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1) (hP0 : P.coeff (ofAdd 0) ≠ 0)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hγ : γ ∉ P.newtonSlopes v) {d : ℕ} (hd : d = ((P.newtonSlopes v).filter (· < γ)).card) :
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
    exists_monic_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ hd
  obtain ⟨R', Q', hR'Q', hR'd, _, _, hR'sl, hQ't, hQ'0, hQ's, hQ'sl⟩ :=
    exists_monic_left_mul_of_notMem_newtonSlopes hcomplete hv hmonic hP0 hP hγ hd
  have hdisj : Disjoint (R.newtonSlopes v) (Q'.newtonSlopes v) :=
    Multiset.disjoint_left.mpr fun h1 h2 ↦ (hRsl _ h1).not_gt (hQ'sl _ h2)
  have hQne : Q ≠ 0 := ne_zero_of_coeff_ne_zero hQ0
  have hR'ne : R' ≠ 0 := ne_zero_of_coeff_ne_zero (hR'd.trans_ne one_ne_zero)
  have hPne : P ≠ 0 := ne_zero_of_coeff_ne_zero hP0
  have hR_eq : R.newtonSlopes v = (P.newtonSlopes v).filter (· < γ) := by
    exact newtonSlopes_right_eq_filter_newtonSlopes_of_mul_eq hv hQR
      (exists_valuation_coeff_ne_top hQne v)
      (· < γ) (fun σ hσ ↦ (hQsl σ hσ).not_gt) hRsl
  have hQ'_eq : Q'.newtonSlopes v = (P.newtonSlopes v).filter (γ < ·) := by
    exact newtonSlopes_right_eq_filter_newtonSlopes_of_mul_eq hv hR'Q'
      (exists_valuation_coeff_ne_top hR'ne v)
      (γ < ·) (fun σ hσ ↦ (hR'sl σ hσ).not_gt) hQ'sl
  exact ⟨R, Q', hRd, hR0, hRs, hR_eq, hQ't, hQ'0, hQ's, hQ'_eq,
    ⟨quotientSpanProdEquiv hv hQR hR'Q' hPne (by
      rw [← card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp),
        ← card_newtonSlopes_eq_degWidth (fun _ ↦ v.top_iff.mp),
        card_newtonSlopes_of_monic hQt hQ0 hQs, card_newtonSlopes_of_monic hQ't hQ'0 hQ's])
      hdisj, fun f ↦ quotientSpanProdEquiv_apply_mk ..⟩⟩

/-- Suppose the action preserves a sequentially complete valuation and `P` is nonzero. A
threshold outside its Newton slopes splits the cyclic quotient as a product of the quotients
by two normalized operators. Their Newton slopes are respectively those strictly below and
strictly above the threshold. -/
theorem exists_linearEquiv_quotient_span_prod_of_notMem_newtonSlopes {P : D} {γ : ℝ} (hP : P ≠ 0)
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
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP
  have he := newtonSlopes_mul_left_of_isUnit hv (Q := P) u.isUnit
  have h := exists_linearEquiv_quotient_span_prod_of_monic hcomplete hv hm h0 hs
    (show γ ∉ ((u : D) * P).newtonSlopes v by rwa [he])
    (show d = ((((u : D) * P).newtonSlopes v).filter (· < γ)).card by rwa [he])
  rwa [he, Ideal.span_singleton_mul_left_unit u.isUnit] at h

end Complete

end DivisionRing

end SkewMonoidAlgebra
