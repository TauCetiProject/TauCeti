/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Valuation.Discrete.AddVal

/-!
# Frobenius-twisted conjugacy classes of units of `Breve E`

Let `E` be a nonarchimedean local field, let `Breve E` be the completion of its maximal unramified
extension, and let `σ` be the arithmetic Frobenius of `Breve E`. Two elements `a` and `b` of
`(Breve E)ˣ` are `σ`-conjugate when `a = x b σ(x)⁻¹` for some `x`. This file shows that the
valuation classifies these classes. The set of classes is the Kottwitz set `B(G)` for the split
torus `G = 𝔾ₘ`, so this is the bijection `B(𝔾ₘ) ≃ ℤ`.

The Frobenius preserves the valuation, so `σ`-conjugate elements have the same valuation.
Conversely, two elements of the same valuation differ by a unit of `𝒪[Breve E]`, and every such
unit has the form `σ(z) / z` by `TauCeti.MaxUnramifiedCompletion.exists_frobenius_pow_eq_mul`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.twistedConjClassesEquivInt`: the bijection from the
  `σ`-conjugacy classes of `(Breve E)ˣ` to `ℤ` given by the normalized valuation.

## Main results

* `TauCeti.MaxUnramifiedCompletion.mk_unitsMap_frobenius_eq_mk_iff`: two elements of `(Breve E)ˣ`
  are `σ`-conjugate if and only if they have the same valuation.
* `TauCeti.MaxUnramifiedCompletion.twistedConjClassesEquivInt_symm_apply`: the class that
  corresponds to `m` is the class of `ϖ ^ m`, for every uniformizer `ϖ` of `Breve E`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, §2.1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1 and Theorem III.2.2.
-/

public section
noncomputable section

open ValuativeRel MonoidHom

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The valuation classifies `σ`-conjugacy classes.** Two elements of `(Breve E)ˣ` are conjugate
under `b ↦ x b σ(x)⁻¹`, for the arithmetic Frobenius `σ`, if and only if they have the same
valuation. -/
theorem mk_unitsMap_frobenius_eq_mk_iff {a b : (Breve E)ˣ} :
    TwistedConjClasses.mk (Units.map (frobenius E : Breve E →* Breve E)) a =
        TwistedConjClasses.mk (Units.map (frobenius E : Breve E →* Breve E)) b ↔
      valuation (Breve E) a = valuation (Breve E) b := by
  rw [TwistedConjClasses.mk_eq_mk_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (valuation (Breve E)).ne_zero_iff.2 x.ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
      map_mul, map_inv₀, frobenius_valuation_eq]
    rw [mul_right_comm, mul_inv_cancel₀ hx, one_mul]
  · intro h
    have ha := a.ne_zero
    have hb := b.ne_zero
    -- The quotient `b / a` is a unit of `𝒪[Breve E]`, so it is `σ(z) / z`.
    obtain ⟨z, hz, hσz⟩ := exists_frobenius_pow_eq_mul one_ne_zero
      (u := (b : Breve E) * (a : Breve E)⁻¹)
      (by rw [map_mul, map_inv₀, h, mul_inv_cancel₀ ((valuation (Breve E)).ne_zero_iff.2 hb)])
    rw [pow_one] at hσz
    have hz0 : z ≠ 0 := (valuation (Breve E)).ne_zero_iff.1 (hz ▸ one_ne_zero)
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_mk0, hσz]
    field_simp

/-- The normalized orders of two units of `Breve E` agree exactly when their valuations agree. -/
private theorem ord_eq_ord_iff {a b : (Breve E)ˣ} :
    (valuation (Breve E)).discreteNormalization.ord (a : Breve E) =
        (valuation (Breve E)).discreteNormalization.ord (b : Breve E) ↔
      valuation (Breve E) a = valuation (Breve E) b := by
  have hv (x : (Breve E)ˣ) := (valuation (Breve E)).ne_zero_iff.2 x.ne_zero
  rw [(valuation (Breve E)).ord_discreteNormalization_eq_iff (hv a),
    ← ((valuation (Breve E)).ord_discreteNormalization_eq_iff (hv b)).1 rfl]

/-- The normalized order is constant on `σ`-conjugacy classes. -/
private theorem ord_mul_mul_inv (x b : (Breve E)ˣ) :
    (valuation (Breve E)).discreteNormalization.ord
        ((x * b * (Units.map (frobenius E : Breve E →* Breve E) x)⁻¹ : (Breve E)ˣ) : Breve E) =
      (valuation (Breve E)).discreteNormalization.ord (b : Breve E) :=
  ord_eq_ord_iff.2 (mk_unitsMap_frobenius_eq_mk_iff.1 (TwistedConjClasses.mk_mul_mul_inv x b))

variable (E) in
/-- The normalized order is a bijection from the `σ`-conjugacy classes to `ℤ`. -/
private theorem bijective_lift_ord :
    Function.Bijective (TwistedConjClasses.lift
      (fun b : (Breve E)ˣ ↦ (valuation (Breve E)).discreteNormalization.ord (b : Breve E))
      ord_mul_mul_inv) := by
  refine ⟨fun c c' h ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c'
    rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk] at h
    exact mk_unitsMap_frobenius_eq_mk_iff.2 (ord_eq_ord_iff.1 h)
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[Breve E]
    have hϖ' := hϖ.isUniformizer_valuation
    refine ⟨TwistedConjClasses.mk _ (Units.mk0 (ϖ : Breve E) hϖ'.ne_zero ^ m), ?_⟩
    rw [TwistedConjClasses.lift_mk, (valuation (Breve E)).ord_discreteNormalization_eq_iff
      ((valuation (Breve E)).ne_zero_iff.2 (Units.ne_zero _)), Units.val_zpow_eq_zpow_val,
      Units.val_mk0, map_zpow₀, hϖ'.val]

variable (E) in
/-- **The bijection `B(𝔾ₘ) ≃ ℤ`.** The normalized valuation, with value `1` on uniformizers,
identifies the `σ`-conjugacy classes of `(Breve E)ˣ` with the integers. -/
def twistedConjClassesEquivInt :
    (Units.map (frobenius E : Breve E →* Breve E)).TwistedConjClasses ≃ ℤ :=
  .ofBijective _ (bijective_lift_ord E)

/-- The integer attached to the class of `b` is the normalized valuation of `b`. -/
@[simp]
theorem coe_twistedConjClassesEquivInt_mk (b : (Breve E)ˣ) :
    (twistedConjClassesEquivInt E (TwistedConjClasses.mk _ b) : WithTop ℤ) =
      (valuation (Breve E)).intAddVal (b : Breve E) := by
  rw [twistedConjClassesEquivInt, Equiv.ofBijective_apply, TwistedConjClasses.lift_mk,
    (valuation (Breve E)).intAddVal_of_map_ne_zero
      ((valuation (Breve E)).ne_zero_iff.2 b.ne_zero)]

/-- The class of `a * b` corresponds to the sum of the integers of the classes of `a` and `b`. -/
theorem twistedConjClassesEquivInt_mk_mul (a b : (Breve E)ˣ) :
    twistedConjClassesEquivInt E (TwistedConjClasses.mk _ (a * b)) =
      twistedConjClassesEquivInt E (TwistedConjClasses.mk _ a) +
        twistedConjClassesEquivInt E (TwistedConjClasses.mk _ b) :=
  WithTop.coe_injective <| by
    rw [WithTop.coe_add, coe_twistedConjClassesEquivInt_mk, coe_twistedConjClassesEquivInt_mk,
      coe_twistedConjClassesEquivInt_mk, Units.val_mul, AddValuation.map_mul]

/-- The class that corresponds to `m` is the class of `ϖ ^ m`, for every uniformizer `ϖ`. -/
theorem twistedConjClassesEquivInt_symm_apply {ϖ : (Breve E)ˣ}
    (hϖ : (valuation (Breve E)).IsUniformizer (ϖ : Breve E)) (m : ℤ) :
    (twistedConjClassesEquivInt E).symm m = TwistedConjClasses.mk _ (ϖ ^ m) := by
  refine (Equiv.symm_apply_eq _).2 (WithTop.coe_injective ?_)
  rw [coe_twistedConjClassesEquivInt_mk, eq_comm, Valuation.intAddVal_eq_coe_iff,
    Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ.val]

end TauCeti.MaxUnramifiedCompletion
