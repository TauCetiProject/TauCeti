/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Weierstrass curves that descend to a subfield

Let `F → K` be an algebra. A Weierstrass curve `W` over `K` *descends to* `F`
(`WeierstrassCurve.DescendsTo F W`) when some elliptic curve `E` over `F` and some change of
variables `C` over `K` satisfy `C • E_K = W`, where `E_K` is the base change of `E`. Since a
change of variables fixes the point at infinity, this is descent of the pointed elliptic curve:
it asks that `W` be isomorphic over `K` to the base change of a curve over `F`, not that the
displayed coefficients of `W` lie in `F`.

For `F = ℚ` and `K` an imaginary quadratic field this is the descent condition on quadratic twists
in the work of Burungale and Tian on twists with nonvanishing central `L`-value: the twists of a
fixed curve over `K` that descend to `ℚ` are sparse in the height ordering. The coset bound on
such twists is in `TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Descent`.

## Main definitions

* `WeierstrassCurve.DescendsTo F W`: `W` is a change of variables of the base change of an
  elliptic curve over `F`.

## Main results

* `WeierstrassCurve.descendsTo_baseChange`: the base change of an elliptic curve over `F`
  descends to `F`.
* `WeierstrassCurve.descendsTo_smul_iff`: descent is invariant under changes of variables over
  `K`, so it depends only on the isomorphism class of `W`.
* `WeierstrassCurve.DescendsTo.isElliptic`: a curve that descends is elliptic.
* `WeierstrassCurve.DescendsTo.j_mem_range`: the `j`-invariant of a curve that descends to `F`
  lies in the image of `F`.
* `WeierstrassCurve.DescendsTo.exists_smul_baseChange_shortCurve_eq`: over fields in which `2`
  and `3` are nonzero, a curve that descends is a change of variables of the base change of an
  elliptic short curve `y² = x³ + αx + β` with `α, β ∈ F`.
* `WeierstrassCurve.descendsTo_shortCurve_iff`: over such fields, `y² = x³ + ax + b` descends
  exactly when it is elliptic and a scaling `(a, b) ↦ (w⁴a, w⁶b)` carries its coefficients
  into `F`.

## References

* A. Burungale and Y. Tian, *p-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin*,
  Remark 3.6(ii).
-/

public section

namespace WeierstrassCurve

section CommRing

variable (F : Type*) {K : Type*} [CommRing F] [CommRing K] [Algebra F K]

/-- A Weierstrass curve `W` over `K` **descends to** `F` when it is a change of variables over
`K` of the base change of an elliptic curve over `F`: `C • E_K = W`. This is descent of the
pointed curve up to isomorphism over `K`; the coefficients of `W` itself need not lie in `F`. -/
def DescendsTo (W : WeierstrassCurve K) : Prop :=
  ∃ E : WeierstrassCurve F, E.IsElliptic ∧ ∃ C : VariableChange K, C • E.baseChange K = W

variable {F} {W : WeierstrassCurve K}

/-- Unfolding `WeierstrassCurve.DescendsTo`: `W` descends to `F` exactly when `C • E_K = W` for
an elliptic curve `E` over `F` and a change of variables `C` over `K`. -/
theorem descendsTo_iff :
    W.DescendsTo F ↔
      ∃ E : WeierstrassCurve F, E.IsElliptic ∧ ∃ C : VariableChange K, C • E.baseChange K = W :=
  Iff.rfl

/-- The base change of an elliptic curve over `F` descends to `F`, with the identity change of
variables. -/
theorem descendsTo_baseChange (E : WeierstrassCurve F) [E.IsElliptic] :
    (E.baseChange K).DescendsTo F :=
  ⟨E, inferInstance, 1, one_smul _ _⟩

/-- A change of variables of a curve that descends also descends. -/
theorem DescendsTo.smul (h : W.DescendsTo F) (C : VariableChange K) : (C • W).DescendsTo F := by
  obtain ⟨E, hE, C', rfl⟩ := h
  exact ⟨E, hE, C * C', mul_smul _ _ _⟩

/-- **Descent depends only on the isomorphism class.** A change of variables of `W` descends to
`F` exactly when `W` does. -/
@[simp]
theorem descendsTo_smul_iff (C : VariableChange K) : (C • W).DescendsTo F ↔ W.DescendsTo F :=
  ⟨fun h ↦ by simpa using h.smul C⁻¹, fun h ↦ h.smul C⟩

/-- A curve that descends to `F` is elliptic: it is isomorphic to the base change of an elliptic
curve. -/
theorem DescendsTo.isElliptic (h : W.DescendsTo F) : W.IsElliptic := by
  obtain ⟨E, hE, C, rfl⟩ := h
  have : (E.baseChange K).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  infer_instance

/-- **The `j`-invariant of a curve that descends lies in the base.** If `C • E_K = W`, then
`j(W) = j(E_K)` is the image of `j(E)`. Over `ℚ` this is the necessary condition `j ∈ ℚ`; it is
not sufficient to pick out which twist of `W` descends. -/
theorem DescendsTo.j_mem_range (h : W.DescendsTo F) [W.IsElliptic] :
    W.j ∈ Set.range (algebraMap F K) := by
  obtain ⟨E, hE, C, rfl⟩ := h
  have : (E.baseChange K).IsElliptic := inferInstanceAs (E.map _).IsElliptic
  exact ⟨E.j, by rw [variableChange_j]; exact (E.map_j (algebraMap F K)).symm⟩

end CommRing

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {W : WeierstrassCurve K}

/-- **A curve that descends has a short model over the base.** If `2` and `3` are nonzero in `K`,
a curve over `K` that descends to `F` is a change of variables of the base change of an elliptic
short curve `y² = x³ + αx + β` with `α, β ∈ F`: put the curve over `F` in short normal form. -/
theorem DescendsTo.exists_smul_baseChange_shortCurve_eq (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h : W.DescendsTo F) :
    ∃ α β : F, (shortCurve α β).IsElliptic ∧
      ∃ C : VariableChange K, C • (shortCurve α β).baseChange K = W := by
  obtain ⟨E, hE, C, rfl⟩ := h
  have h2F : (2 : F) ≠ 0 := fun h ↦ h2 (by rw [← map_ofNat (algebraMap F K) 2, h, map_zero])
  have h3F : (3 : F) ≠ 0 := fun h ↦ h3 (by rw [← map_ofNat (algebraMap F K) 3, h, map_zero])
  let _ : Invertible (2 : F) := invertibleOfNonzero h2F
  let _ : Invertible (3 : F) := invertibleOfNonzero h3F
  set D := E.toShortNF
  refine ⟨(D • E).a₄, (D • E).a₆, by rw [shortCurve_a₄_a₆]; infer_instance,
    C * D⁻¹.baseChange K, ?_⟩
  rw [shortCurve_a₄_a₆, mul_smul, VariableChange.baseChange, baseChange, baseChange,
    map_variableChange, inv_smul_smul]

/-- **When a short curve descends.** If `2` and `3` are nonzero in `K`, the curve
`y² = x³ + ax + b` over `K` descends to `F` exactly when it is elliptic and some scaling
`(a, b) ↦ (w⁴a, w⁶b)` with `w ≠ 0` carries its coefficients into `F`. The scalings are the only
changes of variables between short curves, and a curve over `F` whose base change is elliptic is
elliptic. -/
theorem descendsTo_shortCurve_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {a b : K} :
    (shortCurve a b).DescendsTo F ↔ (shortCurve a b).IsElliptic ∧
      ∃ α β : F, ∃ w : K, w ≠ 0 ∧
        algebraMap F K α = w ^ 4 * a ∧ algebraMap F K β = w ^ 6 * b := by
  refine ⟨fun h ↦ ⟨h.isElliptic, ?_⟩, fun ⟨hE, α, β, w, hw, hα, hβ⟩ ↦ ?_⟩
  · -- a change of variables between short curves scales `(a₄, a₆)` by `(u⁻⁴, u⁻⁶)`
    obtain ⟨α, β, -, C, hC⟩ := h.exists_smul_baseChange_shortCurve_eq h2 h3
    rw [baseChange_shortCurve] at hC
    have : (C • shortCurve (algebraMap F K α) (algebraMap F K β)).IsShortNF :=
      hC ▸ inferInstance
    have ha := congrArg a₄ hC
    have hb := congrArg a₆ hC
    rw [variableChange_a₄_of_isShortNF _ _ (isRegular_iff_ne_zero.mpr h2), shortCurve_a₄,
      shortCurve_a₄] at ha
    rw [variableChange_a₆_of_isShortNF _ _ (isRegular_iff_ne_zero.mpr h2)
      (isRegular_iff_ne_zero.mpr h3), shortCurve_a₆, shortCurve_a₆] at hb
    refine ⟨α, β, C.u, C.u.ne_zero, ?_, ?_⟩
    · rw [← ha, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    · rw [← hb, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  · -- The discriminant of `y² = x³ + αx + β` maps to `w¹² Δ ≠ 0`, so that curve is elliptic.
    have hΔ : algebraMap F K (shortCurve α β).Δ = w ^ 12 * (shortCurve a b).Δ := by
      rw [← map_Δ, map_shortCurve, Δ_of_isShortNF, Δ_of_isShortNF]
      simp only [shortCurve_a₄, shortCurve_a₆, hα, hβ]
      ring
    have : (shortCurve α β).IsElliptic := by
      rw [isElliptic_iff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, map_zero, eq_comm] at hΔ
      exact (mul_ne_zero (pow_ne_zero 12 hw) (isUnit_iff_ne_zero.mp (shortCurve a b).isUnit_Δ)) hΔ
    refine ⟨shortCurve α β, this, ⟨Units.mk0 w hw, 0, 0, 0⟩, ?_⟩
    rw [baseChange_shortCurve, hα, hβ, smul_shortCurve]
    congr 1 <;> simp only [Units.val_inv_eq_inv_val, Units.val_mk0] <;> field_simp

end Field

end WeierstrassCurve
