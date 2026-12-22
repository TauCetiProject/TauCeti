/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.WeakSerreExactImageObstruction.Polynomial

/-!
# Analytic core of the exact image of the level-one Serre derivative

This file transports the polynomial operators to actual full-group weak forms and proves the six
residue formulas.  The polynomial recurrences and obstruction theory live in `Polynomial`.

This contributes to `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, §§1.2 and
2.1, accepted in TauCetiRoadmap PR #5007.  The accepted-file packet has SHA-256
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/

public section
open Polynomial
open Complex Real
open scoped Manifold ModularForm
namespace TauCeti.ModularForm.WeakSerre
noncomputable section
/-! ### The Serre derivative on powers of the discriminant -/
open Derivative
theorem serreDerivative_discriminant_pow (n : ℕ) :
    serreDerivative (12 * n : ℂ) (ModularForm.discriminant ^ n) = 0 := by
  induction n with
  | zero =>
      ext z
      simp [serreDerivative, normalizedDerivOfComplex]
  | succ n ih =>
      rw [pow_succ]
      convert serreDerivative_mul (12 * n : ℂ) 12
        (F := ModularForm.discriminant ^ n) (G := ModularForm.discriminant)
          (CuspForm.discriminant.holo'.pow n) CuspForm.discriminant.holo' using 1
      · push_cast
        ring_nf
      · rw [ih, ModularForm.serreDerivative_discriminant]
        simp
theorem serreDerivative_discriminant_zpow (c : ℤ) :
    serreDerivative (12 * c : ℂ) (fun τ ↦ ModularForm.discriminant τ ^ c) = 0 := by
  cases c with
  | ofNat n =>
      change serreDerivative (12 * n : ℂ) (ModularForm.discriminant ^ n) = 0
      exact serreDerivative_discriminant_pow n
  | negSucc n =>
      let B : UpperHalfPlane → ℂ :=
        fun τ ↦ ModularForm.discriminant τ ^ (-(n + 1 : ℤ))
      have hA := (TauCeti.isWeakForm_discriminant_zpow (n + 1)).mdifferentiable
      have hB := (TauCeti.isWeakForm_discriminant_zpow (-(n + 1))).mdifferentiable
      have hmul := serreDerivative_mul (12 * (n + 1) : ℂ)
        (12 * (-(n + 1 : ℤ)) : ℂ) hA hB
      have hAB :
          (fun τ ↦ ModularForm.discriminant τ ^ (n + 1 : ℤ)) * B = 1 := by
        funext τ
        change ModularForm.discriminant τ ^ (n + 1 : ℤ) *
          ModularForm.discriminant τ ^ (-(n + 1 : ℤ)) = 1
        rw [← zpow_add₀ (ModularForm.discriminant_ne_zero τ)]
        simp
      rw [show (12 * (n + 1) : ℂ) + 12 * (-(n + 1 : ℤ)) = 0 by push_cast; ring,
        hAB] at hmul
      have hAeq : (fun τ ↦ ModularForm.discriminant τ ^ ((n : ℤ) + 1)) =
          ModularForm.discriminant ^ (n + 1) := by
        funext τ
        rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast,
          Pi.pow_apply]
      rw [hAeq,
        show (12 : ℂ) * ((n : ℂ) + 1) = 12 * ((n + 1 : ℕ) : ℂ) by push_cast; ring,
        serreDerivative_discriminant_pow] at hmul
      have hleft : serreDerivative (0 : ℂ) (1 : UpperHalfPlane → ℂ) = 0 := by
        ext z
        rw [serreDerivative_apply]
        simp only [zero_mul, sub_zero, Pi.zero_apply]
        exact congrFun (normalizedDerivOfComplex_const (1 : ℂ)) z
      rw [hleft] at hmul
      have hprod : (ModularForm.discriminant ^ (n + 1)) *
          serreDerivative (12 * (-(n + 1 : ℤ)) : ℂ) B = 0 := by
        simpa only [zero_mul, zero_add] using hmul.symm
      have hzero : serreDerivative (12 * (-(n + 1 : ℤ)) : ℂ) B = 0 := by
        ext τ
        have hτ := congrFun hprod τ
        change ModularForm.discriminant τ ^ (n + 1) *
          serreDerivative (12 * (-(n + 1 : ℤ)) : ℂ) B τ = 0 at hτ
        exact (mul_eq_zero.mp hτ).resolve_left
          (pow_ne_zero _ (ModularForm.discriminant_ne_zero τ))
      rw [Int.negSucc_eq]
      change serreDerivative ((12 : ℂ) * ((-(n + 1 : ℤ) : ℤ) : ℂ)) B = 0
      have hc : ((-(n + 1 : ℤ) : ℤ) : ℂ) = -((n + 1 : ℤ) : ℂ) := by
        push_cast
        rfl
      rw [hc]
      exact hzero
theorem serreDerivative_mul_discriminant_zpow {k c : ℤ} {f : UpperHalfPlane → ℂ}
    (hf : MDiff f) :
    serreDerivative ((k + 12 * c : ℤ) : ℂ)
        (f * fun τ ↦ ModularForm.discriminant τ ^ c) =
      serreDerivative (k : ℂ) f * (fun τ ↦ ModularForm.discriminant τ ^ c) := by
  rw [show ((k + 12 * c : ℤ) : ℂ) = (k : ℂ) + 12 * (c : ℂ) by push_cast; ring]
  rw [serreDerivative_mul (k : ℂ) (12 * (c : ℂ)) hf
    (TauCeti.isWeakForm_discriminant_zpow c).mdifferentiable]
  have hΔ : serreDerivative (12 * (c : ℂ))
      (fun τ ↦ ModularForm.discriminant τ ^ c) = 0 := by
    simpa only using serreDerivative_discriminant_zpow c
  rw [hΔ]
  simp
theorem isWeakForm_serreDerivative {k : ℤ} {f : UpperHalfPlane → ℂ}
    (hf : TauCeti.IsWeakForm ⊤ k f) :
    TauCeti.IsWeakForm ⊤ (k + 2) (serreDerivative (k : ℂ) f) := by
  have hfMD := hf.mdifferentiable
  rw [TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow] at hf ⊢
  obtain ⟨m, F, hF⟩ := hf
  have hΓ : Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ)
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ≤
      (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range := by
    rintro x ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  let dF := serreDerivativeMF (k + 12 * (m : ℤ)) F hΓ
  let dF' : ModularForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) ⊤)
      (k + 2 + 12 * (m : ℤ)) :=
    ModularForm.mcast (by ring) dF
  have hdF : (dF : UpperHalfPlane → ℂ) =
      serreDerivative (k : ℂ) f * ModularForm.discriminant ^ m := by
    change serreDerivative ((k + 12 * (m : ℤ) : ℤ) : ℂ) (F : UpperHalfPlane → ℂ) = _
    rw [hF]
    rw [show ((k + 12 * (m : ℤ) : ℤ) : ℂ) = (k : ℂ) + 12 * m by push_cast; ring]
    change serreDerivative ((k : ℂ) + 12 * m)
        (f * (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) =
      serreDerivative (k : ℂ) f *
        (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m
    have hΔ : serreDerivative (12 * m : ℂ)
        ((CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) = 0 := by
      simpa only [CuspForm.coe_discriminant] using serreDerivative_discriminant_pow m
    calc
      _ = serreDerivative (k : ℂ) f *
            (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m +
          f * serreDerivative (12 * m : ℂ)
            ((CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m) :=
        serreDerivative_mul (F := f)
          (G := (CuspForm.discriminant : UpperHalfPlane → ℂ) ^ m)
          (k : ℂ) (12 * m : ℂ) hfMD (CuspForm.discriminant.holo'.pow m)
      _ = _ := by rw [hΔ]; simp
  exact ⟨m, dF', hdF⟩
/-- The complex vector space of full-group weak modular forms of integral weight `k`, represented
as their actual functions on the upper half-plane. -/
@[expose] def weakFormSubmodule (k : ℤ) : Submodule ℂ (UpperHalfPlane → ℂ) where
  carrier := { f | TauCeti.IsWeakForm ⊤ k f }
  zero_mem' := TauCeti.isWeakForm_zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c
/-- Full-group weak scalar forms of integral weight `k`. -/
abbrev WeakFormSpace (k : ℤ) := weakFormSubmodule k
/-- Evaluating a complex polynomial at the modular invariant `j` gives a full-group weak form of
weight zero. -/
theorem isWeakForm_aeval_j (P : ℂ[X]) :
    TauCeti.IsWeakForm ⊤ 0 (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) := by
  have hInv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) ∣[(0 : ℤ)] g =
        fun τ ↦ aeval (TauCeti.ModularForm.j τ) P := by
    rw [TauCeti.ModularForm.SL_slash_zero]
    ext τ
    simp only [TauCeti.ModularForm.j_smul_SL2Z]
  rw [TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction]
  refine ⟨Polynomial.mdifferentiable_aeval_j P, fun γ _ ↦ hInv γ,
    fun g ↦ ⟨1, by omega, ?_, ?_⟩⟩
  · rw [hInv]
    have hper : Function.Periodic
        ((fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
      UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
        rw [← UpperHalfPlane.modular_T_smul]
        simp only [TauCeti.ModularForm.j_smul_SL2Z]
    simpa using hper
  · rw [hInv]
    simpa only [Nat.cast_one] using Polynomial.meromorphicAt_cuspFunction_aeval_j P
/-- The linear map sending `P` to the actual weak modular function `P(j)`. -/
@[expose] noncomputable def polynomialInJLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 0 where
  toFun P := ⟨fun τ ↦ aeval (TauCeti.ModularForm.j τ) P, isWeakForm_aeval_j P⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp)
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp)
/-- Weakly holomorphic full-group modular functions are uniquely polynomials in `j`. -/
@[expose] noncomputable def polynomialInJLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 0 :=
  LinearEquiv.ofBijective polynomialInJLinearMap <| by
    constructor
    · intro P Q hPQ
      apply TauCeti.ModularForm.aeval_j_injective (R := ℂ) (RingHom.injective _)
      funext τ
      exact congrFun (congrArg Subtype.val hPQ) τ
    · intro f
      have hinv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
          f.val (γ • τ) = f.val τ := by
        have h := f.property.slash_eq γ (by simp)
        rw [TauCeti.ModularForm.SL_slash_zero] at h
        exact congrFun h τ
      have hmer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0 := by
        simpa only [Subgroup.strictLevel_top, SlashAction.slash_one, Nat.cast_one] using
          f.property.meromorphicAt_cuspFunction_slash 1
      obtain ⟨P, hP⟩ := TauCeti.ModularForm.exists_aeval_j_eq (R := ℂ)
        f.property.mdifferentiable hinv hmer (fun n _ ↦
          ⟨(TauCeti.UpperHalfPlane.laurentQExpansion 1 f).coeff n, rfl⟩)
      refine ⟨P, Subtype.ext (funext fun τ ↦ ?_)⟩
      exact hP τ
@[simp]
theorem polynomialInJLinearEquiv_apply (P : ℂ[X]) :
    polynomialInJLinearEquiv P = fun τ ↦ aeval (TauCeti.ModularForm.j τ) P := rfl
/- `ModularForm.E₄` is indexed by the subgroup `(mapGL ℝ).range`, whereas
`ModularFormClass.isWeakForm` at `Γ = ⊤` asks typeclass search to recognize
`Subgroup.map (mapGL ℝ) ⊤`.  Those groups are propositionally, but not definitionally, equal,
so the public theorem cannot be applied directly at this target type. -/
private theorem isWeakForm_E₄ : TauCeti.IsWeakForm ⊤ 4 ModularForm.E₄ := by
  refine
    { mdifferentiable := ModularFormClass.holo ModularForm.E₄
      slash_eq := fun γ _ ↦ ?_
      exists_isBigO_exp := fun g ↦ ?_ }
  · rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq ModularForm.E₄ _ ⟨γ, rfl⟩
  · exact ⟨0, (ModularFormClass.bdd_at_infty_slash ModularForm.E₄ g).trans
      (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)⟩
private theorem exists_eq_X_mul_X_sub_C {P : ℂ[X]} {a : ℂ} (ha : a ≠ 0)
    (h0 : aeval (0 : ℂ) P = 0) (hroot : aeval a P = 0) :
    ∃ Q : ℂ[X], P = X * (X - C a) * Q := by
  have hcoeff : P.coeff 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0
  obtain ⟨R, hR⟩ := Polynomial.X_dvd_iff.mpr hcoeff
  rw [hR, map_mul, aeval_X] at hroot
  have hRroot : R.IsRoot a := by
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using
      (mul_eq_zero.mp hroot).resolve_left ha
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hRroot
  exact ⟨Q, by rw [hR, hQ, mul_assoc]⟩
private theorem generatorLinearMap_injective {k : ℤ} (G : UpperHalfPlane → ℂ)
    (hG : MDiff G) (hG0 : G ≠ 0) (L : ℂ[X] →ₗ[ℂ] WeakFormSpace k)
    (hL : ∀ P τ, (L P).val τ = G τ * aeval (TauCeti.ModularForm.j τ) P) :
    Function.Injective L := by
  intro P Q hPQ
  have heq : G * (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P -
      aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun (congrArg Subtype.val hPQ) τ
    rw [hL, hL] at hτ
    change G τ * (aeval (TauCeti.ModularForm.j τ) P -
      aeval (TauCeti.ModularForm.j τ) Q) = 0
    linear_combination hτ
  have hright : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P -
      aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff hG
      ((Polynomial.mdifferentiable_aeval_j P).sub
        (Polynomial.mdifferentiable_aeval_j Q))).mp heq).resolve_left hG0
  apply TauCeti.ModularForm.aeval_j_injective (R := ℂ) (RingHom.injective _)
  funext τ
  exact sub_eq_zero.mp (congrFun hright τ)
/-- The coordinate map `P ↦ E₄ P(j)` from polynomials to full-group weak forms of weight four. -/
@[expose] noncomputable def residueFourLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 4 where
  toFun P := ⟨fun τ ↦ ModularForm.E₄ τ * aeval (TauCeti.ModularForm.j τ) P, by
    change TauCeti.IsWeakForm ⊤ 4 _
    convert isWeakForm_E₄.mul (isWeakForm_aeval_j P) using 1
    ring⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp [mul_add])
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp; ring)
theorem residueFourLinearMap_surjective : Function.Surjective residueFourLinearMap := by
  intro f
  let h : WeakFormSpace 0 := ⟨fun τ ↦
      f.val τ * ModularForm.E₄ τ ^ 2 * ModularForm.discriminant τ ^ (-1 : ℤ), by
    have h' := (f.property.mul (isWeakForm_E₄.pow 2)).mul
      (TauCeti.isWeakForm_discriminant_zpow (-1))
    change TauCeti.IsWeakForm ⊤ 0 _
    convert h' using 1
    ring⟩
  let P : ℂ[X] := polynomialInJLinearEquiv.symm h
  have hP : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) = h.val :=
    congrArg Subtype.val (polynomialInJLinearEquiv.apply_symm_apply h)
  have hP0 : aeval (0 : ℂ) P = 0 := by
    have hr := congrFun hP UpperHalfPlane.ρ
    simpa [h, TauCeti.ModularForm.j_ρ, TauCeti.ModularForm.E₄_ρ] using hr
  have hcoeff : P.coeff 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hP0
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hcoeff
  have heq : (fun τ ↦ ModularForm.E₄ τ ^ 2) *
      (f.val - fun τ ↦ ModularForm.E₄ τ *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun hP τ
    rw [hQ] at hτ
    simp only [map_mul, aeval_X] at hτ
    dsimp [h] at hτ
    rw [TauCeti.ModularForm.j_apply] at hτ
    field_simp [ModularForm.discriminant_ne_zero τ] at hτ
    change ModularForm.E₄ τ ^ 2 *
      (f.val τ - ModularForm.E₄ τ * eval (TauCeti.ModularForm.j τ) Q) = 0
    calc
      _ = ModularForm.E₄ τ ^ 2 * f.val τ -
          ModularForm.E₄ τ ^ 3 * eval (TauCeti.ModularForm.j τ) Q := by ring
      _ = ModularForm.E₄ τ ^ 2 * f.val τ -
          ModularForm.E₄ τ ^ 3 *
            eval (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) Q := by
        rw [TauCeti.ModularForm.j_apply]
      _ = 0 := by rw [hτ]; ring
  have hleft : (fun τ ↦ ModularForm.E₄ τ ^ 2) ≠ 0 := by
    intro hz
    have hzI := congrFun hz UpperHalfPlane.I
    simp only [Pi.zero_apply] at hzI
    exact pow_ne_zero 2 TauCeti.ModularForm.E₄_I_ne_zero hzI
  have hright : f.val - (fun τ ↦ ModularForm.E₄ τ *
      aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff
      ((ModularFormClass.holo ModularForm.E₄).pow 2)
      (f.property.mdifferentiable.sub ((ModularFormClass.holo ModularForm.E₄).mul
        (Polynomial.mdifferentiable_aeval_j Q)))).mp heq).resolve_left hleft
  refine ⟨Q, Subtype.ext (funext fun τ ↦ ?_)⟩
  exact (sub_eq_zero.mp (congrFun hright τ)).symm
theorem residueFourLinearMap_injective : Function.Injective residueFourLinearMap := by
  apply generatorLinearMap_injective (fun τ ↦ ModularForm.E₄ τ)
    (ModularFormClass.holo ModularForm.E₄)
  · intro hz
    have hzI := congrFun hz UpperHalfPlane.I
    simp only [Pi.zero_apply] at hzI
    exact TauCeti.ModularForm.E₄_I_ne_zero hzI
  · intro P τ
    rfl
/-- Every weight-four full-group weak modular form is uniquely `E₄ P(j)`. -/
@[expose] noncomputable def residueFourLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 4 :=
  LinearEquiv.ofBijective residueFourLinearMap
    ⟨residueFourLinearMap_injective, residueFourLinearMap_surjective⟩
@[simp]
theorem residueFourLinearEquiv_apply (P : ℂ[X]) :
    residueFourLinearEquiv P =
      fun τ ↦ ModularForm.E₄ τ * aeval (TauCeti.ModularForm.j τ) P := rfl
/- The same non-definitional full-group identification as for `E₄` is required for `E₆`. -/
private theorem isWeakForm_E₆ : TauCeti.IsWeakForm ⊤ 6 ModularForm.E₆ := by
  refine
    { mdifferentiable := ModularFormClass.holo ModularForm.E₆
      slash_eq := fun γ _ ↦ ?_
      exists_isBigO_exp := fun g ↦ ?_ }
  · rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq ModularForm.E₆ _ ⟨γ, rfl⟩
  · exact ⟨0, (ModularFormClass.bdd_at_infty_slash ModularForm.E₆ g).trans
      (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)⟩
/-- The coordinate map `P ↦ E₆ P(j)` from polynomials to full-group weak forms of weight six. -/
@[expose] noncomputable def residueSixLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 6 where
  toFun P := ⟨fun τ ↦ ModularForm.E₆ τ * aeval (TauCeti.ModularForm.j τ) P, by
    change TauCeti.IsWeakForm ⊤ 6 _
    convert isWeakForm_E₆.mul (isWeakForm_aeval_j P) using 1
    ring⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp [mul_add])
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp; ring)
theorem residueSixLinearMap_surjective : Function.Surjective residueSixLinearMap := by
  intro f
  let h : WeakFormSpace 0 := ⟨fun τ ↦
      f.val τ * ModularForm.E₆ τ * ModularForm.discriminant τ ^ (-1 : ℤ), by
    have h' := (f.property.mul isWeakForm_E₆).mul
      (TauCeti.isWeakForm_discriminant_zpow (-1))
    change TauCeti.IsWeakForm ⊤ 0 _
    convert h' using 1
    ring⟩
  let P : ℂ[X] := polynomialInJLinearEquiv.symm h
  have hP : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) = h.val :=
    congrArg Subtype.val (polynomialInJLinearEquiv.apply_symm_apply h)
  have hP1728 : aeval (1728 : ℂ) P = 0 := by
    have hI := congrFun hP UpperHalfPlane.I
    simpa [h, TauCeti.ModularForm.j_I, TauCeti.ModularForm.E₆_I] using hI
  have hroot : P.IsRoot (1728 : ℂ) := by
    simpa [Polynomial.IsRoot, Polynomial.aeval_def] using hP1728
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heq : (fun τ ↦ ModularForm.E₆ τ) *
      (f.val - fun τ ↦ ModularForm.E₆ τ *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun hP τ
    rw [hQ] at hτ
    simp only [map_mul, map_sub, aeval_X, aeval_C] at hτ
    dsimp [h] at hτ
    rw [TauCeti.ModularForm.j_sub_1728] at hτ
    field_simp [ModularForm.discriminant_ne_zero τ] at hτ
    change ModularForm.E₆ τ *
      (f.val τ - ModularForm.E₆ τ * eval (TauCeti.ModularForm.j τ) Q) = 0
    calc
      _ = ModularForm.E₆ τ * f.val τ -
          ModularForm.E₆ τ ^ 2 * eval (TauCeti.ModularForm.j τ) Q := by ring
      _ = 0 := by rw [hτ]; ring
  have hE₆ : (fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro hz
    have hzρ := congrFun hz UpperHalfPlane.ρ
    simp only [Pi.zero_apply] at hzρ
    exact TauCeti.ModularForm.E₆_ρ_ne_zero hzρ
  have hright : f.val - (fun τ ↦ ModularForm.E₆ τ *
      aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff (ModularFormClass.holo ModularForm.E₆)
      (f.property.mdifferentiable.sub ((ModularFormClass.holo ModularForm.E₆).mul
        (Polynomial.mdifferentiable_aeval_j Q)))).mp heq).resolve_left hE₆
  refine ⟨Q, Subtype.ext (funext fun τ ↦ ?_)⟩
  exact (sub_eq_zero.mp (congrFun hright τ)).symm
theorem residueSixLinearMap_injective : Function.Injective residueSixLinearMap := by
  apply generatorLinearMap_injective (fun τ ↦ ModularForm.E₆ τ)
    (ModularFormClass.holo ModularForm.E₆)
  · intro hz
    have hzρ := congrFun hz UpperHalfPlane.ρ
    simp only [Pi.zero_apply] at hzρ
    exact TauCeti.ModularForm.E₆_ρ_ne_zero hzρ
  · intro P τ
    rfl
/-- Every weight-six full-group weak modular form is uniquely `E₆ P(j)`. -/
@[expose] noncomputable def residueSixLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 6 :=
  LinearEquiv.ofBijective residueSixLinearMap
    ⟨residueSixLinearMap_injective, residueSixLinearMap_surjective⟩
@[simp]
theorem residueSixLinearEquiv_apply (P : ℂ[X]) :
    residueSixLinearEquiv P =
      fun τ ↦ ModularForm.E₆ τ * aeval (TauCeti.ModularForm.j τ) P := rfl
/-- The coordinate map `P ↦ E₄² P(j)` from polynomials to full-group weak forms of weight eight. -/
@[expose] noncomputable def residueEightLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 8 where
  toFun P := ⟨fun τ ↦ ModularForm.E₄ τ ^ 2 * aeval (TauCeti.ModularForm.j τ) P, by
    change TauCeti.IsWeakForm ⊤ 8 _
    convert (isWeakForm_E₄.pow 2).mul (isWeakForm_aeval_j P) using 1
    ring⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp [mul_add])
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp; ring)
theorem residueEightLinearMap_surjective : Function.Surjective residueEightLinearMap := by
  intro f
  let h : WeakFormSpace 0 := ⟨fun τ ↦
      f.val τ * ModularForm.E₄ τ * ModularForm.discriminant τ ^ (-1 : ℤ), by
    have h' := (f.property.mul isWeakForm_E₄).mul
      (TauCeti.isWeakForm_discriminant_zpow (-1))
    change TauCeti.IsWeakForm ⊤ 0 _
    convert h' using 1
    ring⟩
  let P : ℂ[X] := polynomialInJLinearEquiv.symm h
  have hP : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) = h.val :=
    congrArg Subtype.val (polynomialInJLinearEquiv.apply_symm_apply h)
  have hP0 : aeval (0 : ℂ) P = 0 := by
    have hr := congrFun hP UpperHalfPlane.ρ
    simpa [h, TauCeti.ModularForm.j_ρ, TauCeti.ModularForm.E₄_ρ] using hr
  have hcoeff : P.coeff 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hP0
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hcoeff
  have heq : (fun τ ↦ ModularForm.E₄ τ) *
      (f.val - fun τ ↦ ModularForm.E₄ τ ^ 2 *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun hP τ
    rw [hQ] at hτ
    simp only [map_mul, aeval_X] at hτ
    dsimp [h] at hτ
    rw [TauCeti.ModularForm.j_apply] at hτ
    field_simp [ModularForm.discriminant_ne_zero τ] at hτ
    change ModularForm.E₄ τ *
      (f.val τ - ModularForm.E₄ τ ^ 2 * eval (TauCeti.ModularForm.j τ) Q) = 0
    calc
      _ = ModularForm.E₄ τ * f.val τ -
          ModularForm.E₄ τ ^ 3 * eval (TauCeti.ModularForm.j τ) Q := by ring
      _ = ModularForm.E₄ τ * f.val τ -
          ModularForm.E₄ τ ^ 3 *
            eval (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) Q := by
        rw [TauCeti.ModularForm.j_apply]
      _ = 0 := by rw [hτ]; ring
  have hE₄ : (fun τ ↦ ModularForm.E₄ τ) ≠ 0 := by
    intro hz
    have hzI := congrFun hz UpperHalfPlane.I
    simp only [Pi.zero_apply] at hzI
    exact TauCeti.ModularForm.E₄_I_ne_zero hzI
  have hright : f.val - (fun τ ↦ ModularForm.E₄ τ ^ 2 *
      aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff (ModularFormClass.holo ModularForm.E₄)
      (f.property.mdifferentiable.sub ((ModularFormClass.holo ModularForm.E₄).pow 2 |>.mul
        (Polynomial.mdifferentiable_aeval_j Q)))).mp heq).resolve_left hE₄
  refine ⟨Q, Subtype.ext (funext fun τ ↦ ?_)⟩
  exact (sub_eq_zero.mp (congrFun hright τ)).symm
theorem residueEightLinearMap_injective : Function.Injective residueEightLinearMap := by
  apply generatorLinearMap_injective (fun τ ↦ ModularForm.E₄ τ ^ 2)
    ((ModularFormClass.holo ModularForm.E₄).pow 2)
  · intro hz
    have hzI := congrFun hz UpperHalfPlane.I
    simp only [Pi.zero_apply] at hzI
    exact pow_ne_zero 2 TauCeti.ModularForm.E₄_I_ne_zero hzI
  · intro P τ
    rfl
/-- Every weight-eight full-group weak modular form is uniquely `E₄² P(j)`. -/
@[expose] noncomputable def residueEightLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 8 :=
  LinearEquiv.ofBijective residueEightLinearMap
    ⟨residueEightLinearMap_injective, residueEightLinearMap_surjective⟩
@[simp]
theorem residueEightLinearEquiv_apply (P : ℂ[X]) :
    residueEightLinearEquiv P =
      fun τ ↦ ModularForm.E₄ τ ^ 2 * aeval (TauCeti.ModularForm.j τ) P := rfl
/-- The coordinate map `P ↦ E₄E₆ P(j)` from polynomials to full-group weak forms of weight ten. -/
@[expose] noncomputable def residueTenLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 10 where
  toFun P := ⟨fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
      aeval (TauCeti.ModularForm.j τ) P, by
    change TauCeti.IsWeakForm ⊤ 10 _
    convert (isWeakForm_E₄.mul isWeakForm_E₆).mul (isWeakForm_aeval_j P) using 1
    ring⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp [mul_add])
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp; ring)
theorem residueTenLinearMap_surjective : Function.Surjective residueTenLinearMap := by
  intro f
  let h : WeakFormSpace 0 := ⟨fun τ ↦ f.val τ * ModularForm.E₄ τ ^ 2 *
      ModularForm.E₆ τ * ModularForm.discriminant τ ^ (-2 : ℤ), by
    have h' := ((f.property.mul (isWeakForm_E₄.pow 2)).mul isWeakForm_E₆).mul
      (TauCeti.isWeakForm_discriminant_zpow (-2))
    change TauCeti.IsWeakForm ⊤ 0 _
    convert h' using 1
    ring⟩
  let P : ℂ[X] := polynomialInJLinearEquiv.symm h
  have hP : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) = h.val :=
    congrArg Subtype.val (polynomialInJLinearEquiv.apply_symm_apply h)
  have hP0 : aeval (0 : ℂ) P = 0 := by
    have hr := congrFun hP UpperHalfPlane.ρ
    simpa [h, TauCeti.ModularForm.j_ρ, TauCeti.ModularForm.E₄_ρ] using hr
  have hP1728 : aeval (1728 : ℂ) P = 0 := by
    have hI := congrFun hP UpperHalfPlane.I
    simpa [h, TauCeti.ModularForm.j_I, TauCeti.ModularForm.E₆_I] using hI
  obtain ⟨Q, hQ⟩ := exists_eq_X_mul_X_sub_C (by norm_num) hP0 hP1728
  have heq : ((fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ ModularForm.E₆ τ) *
      (f.val - fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun hP τ
    rw [hQ] at hτ
    simp only [map_mul, map_sub, aeval_X, aeval_C] at hτ
    dsimp [h] at hτ
    rw [TauCeti.ModularForm.j_sub_1728, TauCeti.ModularForm.j_apply] at hτ
    field_simp [ModularForm.discriminant_ne_zero τ] at hτ
    change (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) *
      (f.val τ - ModularForm.E₄ τ * ModularForm.E₆ τ *
        eval (TauCeti.ModularForm.j τ) Q) = 0
    calc
      _ = ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ * f.val τ -
          ModularForm.E₄ τ ^ 3 * ModularForm.E₆ τ ^ 2 *
            eval (TauCeti.ModularForm.j τ) Q := by ring
      _ = ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ * f.val τ -
          ModularForm.E₄ τ ^ 3 * ModularForm.E₆ τ ^ 2 *
            eval (ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) Q := by
        rw [TauCeti.ModularForm.j_apply]
      _ = 0 := by rw [hτ]; ring
  have hE₄sq : (fun τ ↦ ModularForm.E₄ τ ^ 2) ≠ 0 := by
    intro hz
    have hzI := congrFun hz UpperHalfPlane.I
    simp only [Pi.zero_apply] at hzI
    exact pow_ne_zero 2 TauCeti.ModularForm.E₄_I_ne_zero hzI
  have hE₆ : (fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro hz
    have hzρ := congrFun hz UpperHalfPlane.ρ
    simp only [Pi.zero_apply] at hzρ
    exact TauCeti.ModularForm.E₆_ρ_ne_zero hzρ
  have hleft : ((fun τ ↦ ModularForm.E₄ τ ^ 2) *
      fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro hz
    exact ((UpperHalfPlane.mul_eq_zero_iff
      ((ModularFormClass.holo ModularForm.E₄).pow 2)
      (ModularFormClass.holo ModularForm.E₆)).mp hz).elim hE₄sq hE₆
  have hright : f.val - (fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
      aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff
      ((ModularFormClass.holo ModularForm.E₄).pow 2 |>.mul
        (ModularFormClass.holo ModularForm.E₆))
      (f.property.mdifferentiable.sub (((ModularFormClass.holo ModularForm.E₄).mul
        (ModularFormClass.holo ModularForm.E₆)).mul
          (Polynomial.mdifferentiable_aeval_j Q)))).mp heq).resolve_left hleft
  refine ⟨Q, Subtype.ext (funext fun τ ↦ ?_)⟩
  exact (sub_eq_zero.mp (congrFun hright τ)).symm
theorem residueTenLinearMap_injective : Function.Injective residueTenLinearMap := by
  apply generatorLinearMap_injective
    ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₆ τ)
    ((ModularFormClass.holo ModularForm.E₄).mul
      (ModularFormClass.holo ModularForm.E₆))
  · have hE₄ : (fun τ ↦ ModularForm.E₄ τ) ≠ 0 := by
      intro hz
      exact TauCeti.ModularForm.E₄_I_ne_zero (congrFun hz UpperHalfPlane.I)
    have hE₆ : (fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
      intro hz
      exact TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun hz UpperHalfPlane.ρ)
    intro hz
    exact ((UpperHalfPlane.mul_eq_zero_iff (ModularFormClass.holo ModularForm.E₄)
      (ModularFormClass.holo ModularForm.E₆)).mp hz).elim hE₄ hE₆
  · intro P τ
    rfl
/-- Every weight-ten full-group weak modular form is uniquely `E₄E₆ P(j)`. -/
@[expose] noncomputable def residueTenLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 10 :=
  LinearEquiv.ofBijective residueTenLinearMap
    ⟨residueTenLinearMap_injective, residueTenLinearMap_surjective⟩
@[simp]
theorem residueTenLinearEquiv_apply (P : ℂ[X]) :
    residueTenLinearEquiv P = fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
      aeval (TauCeti.ModularForm.j τ) P := rfl
/-- The coordinate map `P ↦ E₄²E₆Δ⁻¹ P(j)` from polynomials to full-group weak forms of
weight two. -/
@[expose] noncomputable def residueTwoLinearMap : ℂ[X] →ₗ[ℂ] WeakFormSpace 2 where
  toFun P := ⟨fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
      ModularForm.discriminant τ ^ (-1 : ℤ) * aeval (TauCeti.ModularForm.j τ) P, by
    change TauCeti.IsWeakForm ⊤ 2 _
    have h := (((isWeakForm_E₄.pow 2).mul isWeakForm_E₆).mul
      (TauCeti.isWeakForm_discriminant_zpow (-1))).mul (isWeakForm_aeval_j P)
    convert h using 1
    ring⟩
  map_add' P Q := Subtype.ext (funext fun τ ↦ by simp [mul_add])
  map_smul' c P := Subtype.ext (funext fun τ ↦ by simp; ring)
theorem residueTwoLinearMap_surjective : Function.Surjective residueTwoLinearMap := by
  intro f
  let h : WeakFormSpace 0 := ⟨fun τ ↦ f.val τ * ModularForm.E₄ τ *
      ModularForm.E₆ τ * ModularForm.discriminant τ ^ (-1 : ℤ), by
    have h' := ((f.property.mul isWeakForm_E₄).mul isWeakForm_E₆).mul
      (TauCeti.isWeakForm_discriminant_zpow (-1))
    change TauCeti.IsWeakForm ⊤ 0 _
    convert h' using 1
    ring⟩
  let P : ℂ[X] := polynomialInJLinearEquiv.symm h
  have hP : (fun τ ↦ aeval (TauCeti.ModularForm.j τ) P) = h.val :=
    congrArg Subtype.val (polynomialInJLinearEquiv.apply_symm_apply h)
  have hP0 : aeval (0 : ℂ) P = 0 := by
    have hr := congrFun hP UpperHalfPlane.ρ
    simpa [h, TauCeti.ModularForm.j_ρ, TauCeti.ModularForm.E₄_ρ] using hr
  have hP1728 : aeval (1728 : ℂ) P = 0 := by
    have hI := congrFun hP UpperHalfPlane.I
    simpa [h, TauCeti.ModularForm.j_I, TauCeti.ModularForm.E₆_I] using hI
  obtain ⟨Q, hQ⟩ := exists_eq_X_mul_X_sub_C (by norm_num) hP0 hP1728
  have heq : ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₆ τ) *
      (f.val - fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
        ModularForm.discriminant τ ^ (-1 : ℤ) *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 := by
    funext τ
    have hτ := congrFun hP τ
    rw [hQ] at hτ
    simp only [map_mul, map_sub, aeval_X, aeval_C] at hτ
    dsimp [h] at hτ
    rw [TauCeti.ModularForm.j_sub_1728, TauCeti.ModularForm.j_apply] at hτ
    field_simp [ModularForm.discriminant_ne_zero τ] at hτ
    change (ModularForm.E₄ τ * ModularForm.E₆ τ) *
      (f.val τ - ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
        ModularForm.discriminant τ ^ (-1 : ℤ) *
          eval (TauCeti.ModularForm.j τ) Q) = 0
    field_simp [ModularForm.discriminant_ne_zero τ]
    rw [TauCeti.ModularForm.j_apply]
    linear_combination -hτ
  have hE₄ : (fun τ ↦ ModularForm.E₄ τ) ≠ 0 := by
    intro hz
    exact TauCeti.ModularForm.E₄_I_ne_zero (congrFun hz UpperHalfPlane.I)
  have hE₆ : (fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro hz
    exact TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun hz UpperHalfPlane.ρ)
  have hleft : ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
    intro hz
    exact ((UpperHalfPlane.mul_eq_zero_iff (ModularFormClass.holo ModularForm.E₄)
      (ModularFormClass.holo ModularForm.E₆)).mp hz).elim hE₄ hE₆
  have hright : f.val - (fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
      ModularForm.discriminant τ ^ (-1 : ℤ) *
        aeval (TauCeti.ModularForm.j τ) Q) = 0 :=
    ((UpperHalfPlane.mul_eq_zero_iff
      ((ModularFormClass.holo ModularForm.E₄).mul
        (ModularFormClass.holo ModularForm.E₆))
      (f.property.mdifferentiable.sub (((((ModularFormClass.holo ModularForm.E₄).pow 2).mul
        (ModularFormClass.holo ModularForm.E₆)).mul
          (TauCeti.isWeakForm_discriminant_zpow (-1)).mdifferentiable).mul
            (Polynomial.mdifferentiable_aeval_j Q)))).mp heq).resolve_left hleft
  refine ⟨Q, Subtype.ext (funext fun τ ↦ ?_)⟩
  exact (sub_eq_zero.mp (congrFun hright τ)).symm
theorem residueTwoLinearMap_injective : Function.Injective residueTwoLinearMap := by
  let G : UpperHalfPlane → ℂ := fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
    ModularForm.discriminant τ ^ (-1 : ℤ)
  apply generatorLinearMap_injective G
    ((((ModularFormClass.holo ModularForm.E₄).pow 2).mul
      (ModularFormClass.holo ModularForm.E₆)).mul
        (TauCeti.isWeakForm_discriminant_zpow (-1)).mdifferentiable)
  · have hbase : ((fun τ ↦ ModularForm.E₄ τ ^ 2) *
        fun τ ↦ ModularForm.E₆ τ) ≠ 0 := by
      intro hz
      have hor := (UpperHalfPlane.mul_eq_zero_iff
        ((ModularFormClass.holo ModularForm.E₄).pow 2)
        (ModularFormClass.holo ModularForm.E₆)).mp hz
      exact hor.elim (fun h ↦ pow_ne_zero 2 TauCeti.ModularForm.E₄_I_ne_zero
        (congrFun h UpperHalfPlane.I)) (fun h ↦ TauCeti.ModularForm.E₆_ρ_ne_zero
          (congrFun h UpperHalfPlane.ρ))
    have hinv : (fun τ ↦ ModularForm.discriminant τ ^ (-1 : ℤ)) ≠ 0 := by
      intro hz
      have hzI := congrFun hz UpperHalfPlane.I
      exact inv_ne_zero (ModularForm.discriminant_ne_zero UpperHalfPlane.I) (by simpa using hzI)
    intro hz
    exact ((UpperHalfPlane.mul_eq_zero_iff
      (((ModularFormClass.holo ModularForm.E₄).pow 2).mul
        (ModularFormClass.holo ModularForm.E₆))
      (TauCeti.isWeakForm_discriminant_zpow (-1)).mdifferentiable).mp hz).elim hbase hinv
  · intro P τ
    rfl
/-- Every weight-two full-group weak modular form is uniquely `E₄²E₆Δ⁻¹ P(j)`. -/
@[expose] noncomputable def residueTwoLinearEquiv : ℂ[X] ≃ₗ[ℂ] WeakFormSpace 2 :=
  LinearEquiv.ofBijective residueTwoLinearMap
    ⟨residueTwoLinearMap_injective, residueTwoLinearMap_surjective⟩
@[simp]
theorem residueTwoLinearEquiv_apply (P : ℂ[X]) :
    residueTwoLinearEquiv P = fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
      ModularForm.discriminant τ ^ (-1 : ℤ) *
        aeval (TauCeti.ModularForm.j τ) P := rfl
/-- Multiplication by an arbitrary integral power of `Δ` identifies weak-form spaces whose
weights differ by the corresponding multiple of twelve. -/
@[expose] noncomputable def mulDiscriminantZPowLinearEquiv (k c : ℤ) :
    WeakFormSpace k ≃ₗ[ℂ] WeakFormSpace (k + 12 * c) where
  toFun f := ⟨fun τ ↦ f.val τ * ModularForm.discriminant τ ^ c,
    f.property.mul (TauCeti.isWeakForm_discriminant_zpow c)⟩
  invFun f := ⟨fun τ ↦ f.val τ * ModularForm.discriminant τ ^ (-c), by
    have h := f.property.mul (TauCeti.isWeakForm_discriminant_zpow (-c))
    rw [show k + 12 * c + 12 * -c = k by ring] at h
    exact h⟩
  map_add' f g := Subtype.ext (funext fun τ ↦ by simp [add_mul])
  map_smul' a f := Subtype.ext (funext fun τ ↦ by simp [mul_assoc])
  left_inv f := Subtype.ext (funext fun τ ↦ by
    change (f.val τ * ModularForm.discriminant τ ^ c) *
      ModularForm.discriminant τ ^ (-c) = f.val τ
    rw [mul_assoc, ← zpow_add₀ (ModularForm.discriminant_ne_zero τ)]
    simp)
  right_inv f := Subtype.ext (funext fun τ ↦ by
    change (f.val τ * ModularForm.discriminant τ ^ (-c)) *
      ModularForm.discriminant τ ^ c = f.val τ
    rw [mul_assoc, ← zpow_add₀ (ModularForm.discriminant_ne_zero τ)]
    simp)
@[simp]
theorem mulDiscriminantZPowLinearEquiv_apply (k c : ℤ) (f : WeakFormSpace k) :
    mulDiscriminantZPowLinearEquiv k c f =
      fun τ ↦ f.val τ * ModularForm.discriminant τ ^ c := rfl
theorem weakForm_eq_zero_of_odd {k : ℤ} (hk : Odd k) (f : WeakFormSpace k) : f = 0 :=
  Subtype.ext (f.property.eq_zero_of_neg_one_mem (by simp) hk)
/-! ### Analytic identities underlying the polynomial operators -/
theorem normalizedDerivOfComplex_eval_j (P : ℂ[X]) :
    D (fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ P.derivative.eval (TauCeti.ModularForm.j τ) *
        D TauCeti.ModularForm.j τ := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [derivative_add]
      simp only [eval_add]
      change D ((fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) +
        fun τ ↦ Q.eval (TauCeti.ModularForm.j τ)) = _
      have hD := normalizedDerivOfComplex_add
        (fun τ ↦ P.eval (TauCeti.ModularForm.j τ))
        (fun τ ↦ Q.eval (TauCeti.ModularForm.j τ))
        (Polynomial.mdifferentiable_aeval_j P)
        (Polynomial.mdifferentiable_aeval_j Q)
      rw [hD, hP, hQ]
      funext τ
      simp only [Pi.add_apply]
      ring
  | monomial n a =>
      rw [derivative_monomial]
      simp only [eval_monomial]
      rw [show (fun τ ↦ a * TauCeti.ModularForm.j τ ^ n) =
        a • (TauCeti.ModularForm.j ^ n) by ext; simp]
      rw [normalizedDerivOfComplex_smul _ _
        (TauCeti.ModularForm.j_mdifferentiable.pow n),
        normalizedDerivOfComplex_pow _ _ TauCeti.ModularForm.j_mdifferentiable]
      funext τ
      simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
      simp only [Pi.natCast_apply]
      ring
theorem normalizedDerivOfComplex_j :
    D TauCeti.ModularForm.j = fun τ ↦
      -ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
        ModularForm.discriminant τ ^ (-1 : ℤ) := by
  have hmul := normalizedDerivOfComplex_mul TauCeti.ModularForm.j
    (fun τ ↦ ModularForm.discriminant τ) TauCeti.ModularForm.j_mdifferentiable
      CuspForm.discriminant.holo'
  have hjΔ : TauCeti.ModularForm.j * ModularForm.discriminant = ModularForm.E₄ ^ 3 := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [TauCeti.ModularForm.j_apply]
    field_simp [ModularForm.discriminant_ne_zero τ]
  rw [hjΔ, normalizedDerivOfComplex_pow _ _ (ModularFormClass.holo ModularForm.E₄),
    Derivative.normalizedDerivOfComplex_E₄,
    ModularForm.normalizedDerivOfComplex_discriminant] at hmul
  funext τ
  have hτ := congrFun hmul τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.natCast_apply, smul_eq_mul] at hτ
  rw [TauCeti.ModularForm.j_apply] at hτ
  norm_num at hτ
  field_simp [ModularForm.discriminant_ne_zero τ] at hτ
  ring_nf at hτ
  rw [zpow_neg_one, ← div_eq_mul_inv,
    eq_div_iff (ModularForm.discriminant_ne_zero τ)]
  linear_combination -hτ
theorem serreDerivative_eval_j (P : ℂ[X]) :
    serreDerivative 0 (fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
        ModularForm.discriminant τ ^ (-1 : ℤ) *
          (operatorZero P).eval (TauCeti.ModularForm.j τ) := by
  rw [serreDerivative_eq]
  funext τ
  rw [normalizedDerivOfComplex_eval_j, normalizedDerivOfComplex_j]
  simp only [zero_mul, sub_zero, operatorZero, eval_neg]
  ring
theorem serreDerivative_E₄_eval_j (P : ℂ[X]) :
    serreDerivative 4 (fun τ ↦ ModularForm.E₄ τ *
      P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.E₆ τ * (operatorFour P).eval
        (TauCeti.ModularForm.j τ) := by
  rw [show (4 : ℂ) = 4 + 0 by norm_num]
  change serreDerivative (4 + 0)
      ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) = _
  rw [serreDerivative_mul (F := fun τ ↦ ModularForm.E₄ τ)
    (G := fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) 4 0
    (ModularFormClass.holo ModularForm.E₄) (Polynomial.mdifferentiable_aeval_j P),
    Derivative.serreDerivative_E₄, serreDerivative_eval_j]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    operatorFour, eval_triangularOperator, sub_zero, operatorZero, eval_neg]
  rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
  field_simp [ModularForm.discriminant_ne_zero τ]
  ring
theorem serreDerivative_E₆_eval_j (P : ℂ[X]) :
    serreDerivative 6 (fun τ ↦ ModularForm.E₆ τ * P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.E₄ τ ^ 2 * (operatorSix P).eval
        (TauCeti.ModularForm.j τ) := by
  rw [show (6 : ℂ) = 6 + 0 by norm_num]
  change serreDerivative (6 + 0)
      ((fun τ ↦ ModularForm.E₆ τ) * fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) = _
  rw [serreDerivative_mul (F := fun τ ↦ ModularForm.E₆ τ)
    (G := fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) 6 0
    (ModularFormClass.holo ModularForm.E₆) (Polynomial.mdifferentiable_aeval_j P),
    Derivative.serreDerivative_E₆, serreDerivative_eval_j]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply,
    operatorSix, eval_triangularOperator, operatorZero, eval_neg]
  rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
  field_simp [ModularForm.discriminant_ne_zero τ]
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring
theorem serreDerivative_E₄_sq : serreDerivative 8 (fun τ ↦ ModularForm.E₄ τ ^ 2) =
      fun τ ↦ -(2 / 3 : ℂ) * ModularForm.E₄ τ * ModularForm.E₆ τ := by
  rw [show (8 : ℂ) = 4 + 4 by norm_num]
  simp only [pow_two]
  change serreDerivative (4 + 4)
    ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₄ τ) = _
  rw [serreDerivative_mul 4 4 (ModularFormClass.holo ModularForm.E₄)
    (ModularFormClass.holo ModularForm.E₄), Derivative.serreDerivative_E₄]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem serreDerivative_E₄_sq_eval_j (P : ℂ[X]) :
    serreDerivative 8 (fun τ ↦ ModularForm.E₄ τ ^ 2 * P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
        (operatorEight P).eval (TauCeti.ModularForm.j τ) := by
  rw [show (8 : ℂ) = 8 + 0 by norm_num]
  change serreDerivative (8 + 0)
      ((fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) = _
  rw [serreDerivative_mul (F := fun τ ↦ ModularForm.E₄ τ ^ 2)
    (G := fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) 8 0
    ((ModularFormClass.holo ModularForm.E₄).pow 2) (Polynomial.mdifferentiable_aeval_j P),
    serreDerivative_E₄_sq, serreDerivative_eval_j]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, operatorEight, eval_triangularOperator,
    sub_zero, operatorZero, eval_neg]
  rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
  field_simp [ModularForm.discriminant_ne_zero τ]
  ring
theorem serreDerivative_E₄_mul_E₆_eval_j (P : ℂ[X]) :
    serreDerivative 10 (fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
      P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.discriminant τ * (operatorTen P).eval
        (TauCeti.ModularForm.j τ) := by
  have hE4E6 : serreDerivative 10
      ((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₆ τ) =
      fun τ ↦ -(1 / 3 : ℂ) * ModularForm.E₆ τ ^ 2 -
        (1 / 2 : ℂ) * ModularForm.E₄ τ ^ 3 := by
    rw [show (10 : ℂ) = 4 + 6 by norm_num,
      serreDerivative_mul 4 6 (ModularFormClass.holo ModularForm.E₄)
        (ModularFormClass.holo ModularForm.E₆), Derivative.serreDerivative_E₄,
      Derivative.serreDerivative_E₆]
    funext τ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring_nf
  rw [show (10 : ℂ) = 10 + 0 by norm_num]
  change serreDerivative (10 + 0)
      (((fun τ ↦ ModularForm.E₄ τ) * fun τ ↦ ModularForm.E₆ τ) *
        fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) = _
  rw [serreDerivative_mul (F := (fun τ ↦ ModularForm.E₄ τ) *
      fun τ ↦ ModularForm.E₆ τ)
    (G := fun τ ↦ P.eval (TauCeti.ModularForm.j τ)) 10 0
    ((ModularFormClass.holo ModularForm.E₄).mul
      (ModularFormClass.holo ModularForm.E₆))
    (Polynomial.mdifferentiable_aeval_j P), hE4E6, serreDerivative_eval_j]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, operatorTen, eval_obstructionOperator,
    operatorZero, eval_neg]
  rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
  field_simp [ModularForm.discriminant_ne_zero τ]
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring_nf
theorem serreDerivative_residueTwo_eval_j (P : ℂ[X]) :
    serreDerivative 2 (fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
      ModularForm.discriminant τ ^ (-1 : ℤ) * P.eval (TauCeti.ModularForm.j τ)) =
      fun τ ↦ ModularForm.E₄ τ * (operatorTwo P).eval
        (TauCeti.ModularForm.j τ) := by
  have hE4sqE6 : serreDerivative 14
      ((fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ ModularForm.E₆ τ) =
      fun τ ↦ -(2 / 3 : ℂ) * ModularForm.E₄ τ * ModularForm.E₆ τ ^ 2 -
        (1 / 2 : ℂ) * ModularForm.E₄ τ ^ 4 := by
    rw [show (14 : ℂ) = 8 + 6 by norm_num,
      serreDerivative_mul (F := fun τ ↦ ModularForm.E₄ τ ^ 2)
        (G := fun τ ↦ ModularForm.E₆ τ) 8 6
        ((ModularFormClass.holo ModularForm.E₄).pow 2)
        (ModularFormClass.holo ModularForm.E₆), serreDerivative_E₄_sq,
      Derivative.serreDerivative_E₆]
    funext τ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    ring
  let G : UpperHalfPlane → ℂ := fun τ ↦ ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ *
    ModularForm.discriminant τ ^ (-1 : ℤ)
  have hbase : MDiff ((fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ ModularForm.E₆ τ) :=
    ((ModularFormClass.holo ModularForm.E₄).pow 2).mul
      (ModularFormClass.holo ModularForm.E₆)
  have hGdiff : MDiff G := by
    dsimp [G]
    exact hbase.mul (TauCeti.isWeakForm_discriminant_zpow (-1)).mdifferentiable
  have hG : serreDerivative 2 G = fun τ ↦ ModularForm.E₄ τ *
      (1152 - (7 / 6 : ℂ) * TauCeti.ModularForm.j τ) := by
    dsimp [G]
    rw [show (2 : ℂ) = (((14 + 12 * (-1) : ℤ) : ℤ) : ℂ) by norm_num]
    change serreDerivative (((14 + 12 * (-1) : ℤ) : ℤ) : ℂ)
      (((fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ ModularForm.E₆ τ) *
        fun τ ↦ ModularForm.discriminant τ ^ (-1 : ℤ)) = _
    rw [serreDerivative_mul_discriminant_zpow (k := 14) (c := -1)
      (f := (fun τ ↦ ModularForm.E₄ τ ^ 2) * fun τ ↦ ModularForm.E₆ τ) hbase]
    norm_num only [Int.cast_ofNat]
    rw [hE4sqE6]
    funext τ
    simp only [Pi.mul_apply]
    rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
    field_simp [ModularForm.discriminant_ne_zero τ]
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  rw [show (2 : ℂ) = 2 + 0 by norm_num]
  change serreDerivative (2 + 0) (fun τ ↦ G τ * P.eval (TauCeti.ModularForm.j τ)) = _
  rw [show (fun τ ↦ G τ * P.eval (TauCeti.ModularForm.j τ)) =
    G * fun τ ↦ P.eval (TauCeti.ModularForm.j τ) by rfl]
  rw [serreDerivative_mul (F := G) (G := fun τ ↦ P.eval (TauCeti.ModularForm.j τ))
    2 0 hGdiff (Polynomial.mdifferentiable_aeval_j P), hG, serreDerivative_eval_j]
  funext τ
  simp only [Pi.add_apply, Pi.mul_apply, G, operatorTwo, eval_obstructionOperator,
    operatorZero, eval_neg]
  rw [TauCeti.ModularForm.j_apply, zpow_neg_one]
  field_simp [ModularForm.discriminant_ne_zero τ]
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring
/-- The native Serre derivative as the actual changing-weight complex-linear map on weak forms. -/
@[expose] noncomputable def serreDerivativeLinearMap (k : ℤ) :
    WeakFormSpace k →ₗ[ℂ] WeakFormSpace (k + 2) where
  toFun f := ⟨serreDerivative (k : ℂ) f, by
    apply isWeakForm_serreDerivative
    exact f.property⟩
  map_add' f g := Subtype.ext (serreDerivative_add (k : ℂ)
    f.property.mdifferentiable g.property.mdifferentiable)
  map_smul' c f := Subtype.ext (serreDerivative_smul (k : ℂ) c
    f.property.mdifferentiable)
@[simp]
theorem serreDerivativeLinearMap_apply (k : ℤ) (f : WeakFormSpace k) :
    serreDerivativeLinearMap k f = serreDerivative (k : ℂ) f := rfl
theorem serreDerivative_mulDiscriminantZPow (k c : ℤ) (f : WeakFormSpace k) :
    serreDerivative ((k + 12 * c : ℤ) : ℂ)
      (mulDiscriminantZPowLinearEquiv k c f) =
      fun τ ↦ (serreDerivativeLinearMap k f).val τ *
        ModularForm.discriminant τ ^ c := by
  rw [mulDiscriminantZPowLinearEquiv_apply]
  change serreDerivative ((k + 12 * c : ℤ) : ℂ)
      (f.val * fun τ ↦ ModularForm.discriminant τ ^ c) = _
  rw [serreDerivative_mul_discriminant_zpow f.property.mdifferentiable]
  rfl
theorem serreDerivative_residueZero (P : ℂ[X]) :
    serreDerivativeLinearMap 0 (polynomialInJLinearEquiv P) =
      residueTwoLinearEquiv (operatorZero P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, polynomialInJLinearEquiv_apply,
    residueTwoLinearEquiv_apply]
  norm_num only [Int.cast_zero]
  exact serreDerivative_eval_j P
theorem serreDerivative_residueTwo (P : ℂ[X]) :
    serreDerivativeLinearMap 2 (residueTwoLinearEquiv P) =
      residueFourLinearEquiv (operatorTwo P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, residueTwoLinearEquiv_apply,
    residueFourLinearEquiv_apply]
  exact serreDerivative_residueTwo_eval_j P
theorem serreDerivative_residueFour (P : ℂ[X]) :
    serreDerivativeLinearMap 4 (residueFourLinearEquiv P) =
      residueSixLinearEquiv (operatorFour P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, residueFourLinearEquiv_apply,
    residueSixLinearEquiv_apply]
  exact serreDerivative_E₄_eval_j P
theorem serreDerivative_residueSix (P : ℂ[X]) :
    serreDerivativeLinearMap 6 (residueSixLinearEquiv P) =
      residueEightLinearEquiv (operatorSix P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, residueSixLinearEquiv_apply,
    residueEightLinearEquiv_apply]
  exact serreDerivative_E₆_eval_j P
theorem serreDerivative_residueEight (P : ℂ[X]) :
    serreDerivativeLinearMap 8 (residueEightLinearEquiv P) =
      residueTenLinearEquiv (operatorEight P) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, residueEightLinearEquiv_apply,
    residueTenLinearEquiv_apply]
  exact serreDerivative_E₄_sq_eval_j P
theorem serreDerivative_residueTen (P : ℂ[X]) :
    serreDerivativeLinearMap 10 (residueTenLinearEquiv P) =
      mulDiscriminantZPowLinearEquiv 0 1 (polynomialInJLinearEquiv (operatorTen P)) := by
  apply Subtype.ext
  rw [serreDerivativeLinearMap_apply, residueTenLinearEquiv_apply,
    mulDiscriminantZPowLinearEquiv_apply, polynomialInJLinearEquiv_apply]
  norm_num only [Int.cast_ofNat, zpow_one]
  change serreDerivative 10 (fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ *
      P.eval (TauCeti.ModularForm.j τ)) =
    fun τ ↦ (operatorTen P).eval (TauCeti.ModularForm.j τ) *
      ModularForm.discriminant τ
  rw [serreDerivative_E₄_mul_E₆_eval_j]
  funext τ
  ring
end
end TauCeti.ModularForm.WeakSerre
