/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.CyclotomicJ
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois conjugates of values of level-`N` modular functions

Let `F_N` be the field of modular functions of level `N` with Fourier coefficients in `ℚ(ζ_N)`,
with its right action `F ↦ F^γ` of `GL(2, ℤ/Nℤ)` (`TauCeti.modularFunctionFieldGLAction`), and let
`τ` be a point of the upper half-plane. This file proves that every ring endomorphism `σ` of `ℂ`
fixing `j(τ)` acts on the values at `τ` of the functions in `F_N` without poles on `ℍ` through a
single element of `GL(2, ℤ/Nℤ)`: there is `γ` with

`σ(F(τ)) = F^γ(τ)`

for every such `F`, and `σ` acts on `ℚ(ζ_N)` as `ζ_N ↦ ζ_N^(det γ)`
(`TauCeti.exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`).

The functions of `F_N` without poles on `ℍ` form a subring `B`, preserved by `GL(2, ℤ/Nℤ)`
(`TauCeti.forall_ne_infty_unop_modularFunctionFieldGLAction_iff`), and evaluation at `τ`
is a ring homomorphism `B → ℂ`. Since the action has the fixed field `ℚ(j)`
(`TauCeti.forall_unop_modularFunctionFieldGLAction_apply_eq_iff`), the invariant elements of `B`
are the elements of `ℚ(j)` without poles on `ℍ`, and `σ` fixes their values at `τ` because it
fixes `j(τ)` (`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_eq`). So the
two ring homomorphisms `F ↦ F(τ)` and `F ↦ σ(F(τ))` from `B` to `ℂ` agree on the invariants,
and two such points of an extension by a finite group with the same restriction to the invariants
are conjugate under the group (`TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq`).
This is the specialization of the Galois group of `F_N` over `ℚ(j)` at the point `τ`.

Where `j(τ) ≠ 0, 1728`, the Fricke values `f_a(τ)`, `a ≠ 0`, determine an element of
`GL(2, ℤ/Nℤ)` up to sign (`TauCeti.forall_frickeFunction_vecMul_apply_eq_iff`). So if `σ` sends
every Fricke value `f_a(τ)` to `f_{aM}(τ)` for some matrix `M`, then `σ(F(τ)) = F^M(τ)` for every
`F ∈ F_N` without poles on `ℍ`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction`): a law
of this shape for the values at `τ` follows from its case of the Fricke functions, which generate
`F_N` over `ℚ(ζ_N)(j)`. At an imaginary quadratic point `τ` and for `σ` fixing `K(j(τ))`, the
reciprocity law of complex multiplication is such a law, with `M` a multiplication matrix; this
file does not prove its Fricke case.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.1.
* N. Bourbaki, *Commutative Algebra*, Chapter V, §2, no. 2 (conjugacy of the points of an
  integral extension by a finite group with the same restriction to the invariants).
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite OnePoint Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open Matrix.GeneralLinearGroup (det)
open scoped Matrix MatrixGroups UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- **`GL(2, ℤ/Nℤ)` preserves holomorphy on `ℍ`.** For `γ ∈ GL(2, ℤ/Nℤ)` and `F ∈ F_N`, the function
`F^γ` has no pole on the upper half-plane exactly when `F` has none. -/
@[simp]
theorem forall_ne_infty_unop_modularFunctionFieldGLAction_iff
    (γ : GL (Fin 2) (ZMod N)) {F : modularFunctionField N} :
    (∀ τ : ℍ, (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) ↔
      ∀ τ : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  have key (γ : GL (Fin 2) (ZMod N)) {F : modularFunctionField N}
      (hF : ∀ τ : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
      ∀ τ : ℍ, (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
    -- `γ` acts by the fractional linear map of its special linear factor, then by `diag(1, d)`.
    obtain ⟨σ, hσ⟩ := (det γ).exists_ringEquiv_apply_stdAddChar_one
    have e : unop (modularFunctionFieldGLAction N γ) F = modularFunctionFieldDiagAction N (det γ)
        (unop (modularFunctionFieldActionZMod N γ.slFactor) F) := by
      conv_lhs => rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ]
      rw [map_mul, unop_mul, RingAut.mul_apply, unop_modularFunctionFieldGLAction_diagGL,
        modularFunctionFieldGLAction_toGL]
    rw [e, coe_modularFunctionFieldDiagAction_apply (σ := σ) hσ,
      forall_ne_infty_modularFunctionCoeffAction_iff, coe_unop_modularFunctionFieldActionZMod_apply]
    obtain ⟨g, hg⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) γ.slFactor
    intro τ
    rw [← hg, modularFunctionActionZMod_map, modularFunctionAction_apply_ofQuotient]
    exact hF _
  refine ⟨fun h ↦ ?_, key γ⟩
  simpa only [← RingAut.mul_apply, ← unop_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one,
    unop_one, RingAut.one_apply] using key γ⁻¹ h

/-- The functions of `F_N` without poles on the upper half-plane. -/
private def holomorphicSubring (N : ℕ) [NeZero N] : Subring (modularFunctionField N) :=
  (holomorphicSubalgebra (Set.range ofQuotient)).toSubring.comap (modularFunctionField N).subtype

private theorem mem_holomorphicSubring {F : modularFunctionField N} :
    F ∈ holomorphicSubring N ↔
      ∀ τ : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  rw [holomorphicSubring, Subring.mem_comap, Subalgebra.mem_toSubring, mem_holomorphicSubalgebra,
    Set.forall_mem_range]
  exact ⟨fun h τ ↦ h _, fun h p ↦ Quotient.inductionOn p h⟩

/-- The right action of `GL(2, ℤ/Nℤ)` on `F_N`, as a left action of the opposite group. -/
private def glRingAut (N : ℕ) [NeZero N] :
    (GL (Fin 2) (ZMod N))ᵐᵒᵖ →* RingAut (modularFunctionField N) :=
  (MulEquiv.opOp (RingAut (modularFunctionField N))).symm.toMonoidHom.comp
    (modularFunctionFieldGLAction N).op

/-- The value at `τ` of a function of `F_N` without poles on `ℍ`. -/
private def evalHolomorphic (τ : ℍ) : holomorphicSubring N →+* ℂ :=
  (evalFiniteOn (Set.mem_range_self (Quotient.mk _ τ))).toRingHom.comp
    (((modularFunctionField N).subtype.comp (holomorphicSubring N).subtype).codRestrict
      (holomorphicSubalgebra (Set.range ofQuotient)).toSubring fun F ↦
        Subring.mem_comap.mp F.property)

private theorem apply_ofQuotient_eq_evalHolomorphic (τ : ℍ) (F : holomorphicSubring N) :
    ((F : modularFunctionField N) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = evalHolomorphic τ F := by
  simp only [evalHolomorphic, AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
    Function.comp_apply, evalFiniteOn_apply, RingHom.codRestrict_apply]
  exact (coe_finitePart (mem_holomorphicSubring.mp F.property τ)).symm

/-- The specialization at `τ` of the action on the functions without poles on `ℍ`: two ring maps
from these functions to `ℂ` that agree on the invariants differ by an element of the group. -/
private theorem exists_forall_apply_ofQuotient_eq_of_forall_ne_infty {τ : ℍ}
    {σ : ℂ →+* ℂ} (hσ : σ (ModularForm.j τ) = ModularForm.j τ) :
    ∃ γ : GL (Fin 2) (ZMod N), ∀ F : modularFunctionField N,
      (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = z →
        (unop (modularFunctionFieldGLAction N γ) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = σ z := by
  let G := (GL (Fin 2) (ZMod N))ᵐᵒᵖ
  have : Finite G := Finite.of_equiv _ MulOpposite.opEquiv
  let := MulSemiringAction.compHom (modularFunctionField N) (glRingAut N)
  have hsmul (γ : G) (F : modularFunctionField N) :
      γ • F = unop (modularFunctionFieldGLAction N (unop γ)) F :=
    rfl
  have : IsInvariantSubring G (holomorphicSubring N) := ⟨fun γ F hF ↦ by
    rw [hsmul, mem_holomorphicSubring, forall_ne_infty_unop_modularFunctionFieldGLAction_iff]
    exact mem_holomorphicSubring.mp hF⟩
  let B := holomorphicSubring N
  have hsmulB (γ : G) (F : B) :
      ((γ • F : B) : modularFunctionField N) = unop (modularFunctionFieldGLAction N (unop γ)) F :=
    rfl
  have : Algebra.IsInvariant (FixedPoints.subring B G) B G := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  -- The constant `ζ_N` is moved by `σ` as by some `diag(1, d)`, so `σ` fixes the values of the
  -- invariants, which lie in `ℚ(j)`.
  obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
  have hd' : σ.comp (Subfield.closure {z : ℂ | z ^ N = 1}).subtype =
      (Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp
        (det (Matrix.GeneralLinearGroup.diagonal ![1, d])).cyclotomicConjugate := by
    rw [det_diagGL_one_left]
    exact RingHom.ext fun c ↦ (d.coe_cyclotomicConjugate hd c).symm
  have hagree : (evalHolomorphic τ).comp (algebraMap (FixedPoints.subring B G) B) =
      (σ.comp (evalHolomorphic τ)).comp (algebraMap (FixedPoints.subring B G) B) := by
    ext ⟨F, hF⟩
    have hfix (γ : GL (Fin 2) (ZMod N)) :
        unop (modularFunctionFieldGLAction N γ) (F : modularFunctionField N) = F :=
      congrArg Subtype.val (hF (op γ))
    have h := unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_eq
      (ι := RingHom.id ℂ) (κ := (Subfield.closure {z : ℂ | z ^ N = 1}).subtype)
      (RingHom.id_comp _) hd' (y₀ := ModularForm.j τ) rfl hσ
      (fun g ↦ by rw [← modularFunctionFieldGLAction_toGL]; exact hfix _)
      (apply_ofQuotient_eq_evalHolomorphic τ F)
    rw [hfix, apply_ofQuotient_eq_evalHolomorphic] at h
    exact OnePoint.coe_injective h
  obtain ⟨γ, hγ⟩ :=
    Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq (FixedPoints.subring B G) G _ _ hagree
  refine ⟨unop γ, fun F hF z hz ↦ ?_⟩
  have h := congr($hγ ⟨F, mem_holomorphicSubring.mpr hF⟩)
  simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply] at h
  rw [← Subtype.coe_mk F (mem_holomorphicSubring.mpr hF), ← hsmulB,
    apply_ofQuotient_eq_evalHolomorphic, h, ← OnePoint.coe_injective
      ((apply_ofQuotient_eq_evalHolomorphic τ ⟨F, mem_holomorphicSubring.mpr hF⟩).symm.trans hz)]

/-- **Ring endomorphisms of `ℂ` fixing `j(τ)` act on values at `τ` through `GL(2, ℤ/Nℤ)`.** Let
`σ` be a ring endomorphism of `ℂ` that fixes `j(τ)`. Then there is `γ ∈ GL(2, ℤ/Nℤ)` such that `σ`
acts on `ℚ(ζ_N)` as `ζ_N ↦ ζ_N^(det γ)`, and such that for every `F ∈ F_N` without poles on the
upper half-plane, `σ` sends the value `F(τ)` to the value `F^γ(τ)` of the translate of `F`. -/
theorem exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq {τ : ℍ}
    {σ : ℂ →+* ℂ} (hσ : σ (ModularForm.j τ) = ModularForm.j τ) :
    ∃ γ : GL (Fin 2) (ZMod N),
      σ.comp (Subfield.closure {z : ℂ | z ^ N = 1}).subtype =
          (Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp (det γ).cyclotomicConjugate ∧
        ∀ F : modularFunctionField N,
          (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
          (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
              (ofQuotient (Quotient.mk _ τ)) = z →
            (unop (modularFunctionFieldGLAction N γ) F :
                MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
                (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, hγ⟩ := exists_forall_apply_ofQuotient_eq_of_forall_ne_infty (N := N) hσ
  refine ⟨γ, RingHom.ext fun c ↦ ?_, hγ⟩
  -- On a constant, `F^γ` is the constant conjugated by `det γ`.
  have hc (c : Subfield.closure {z : ℂ | z ^ N = 1}) (τ' : ℍ) : (modularFunctionFieldConst N c :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) = ((c : ℂ) : OnePoint ℂ) := by
    simp [coe_modularFunctionFieldConst_apply, coe_algebraMap]
  have h := hγ _ (fun τ' ↦ (hc c τ').trans_ne (OnePoint.coe_ne_infty _)) _ (hc c τ)
  rw [unop_modularFunctionFieldGLAction_modularFunctionFieldConst, hc] at h
  exact (OnePoint.coe_injective h).symm

/-- **The value law follows from the Fricke values.** Let `τ` be a point of the upper half-plane
with `j(τ) ≠ 0, 1728`, that is `E₄(τ) E₆(τ) ≠ 0`, let `σ` be a ring endomorphism of `ℂ` fixing
`j(τ)`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy `σ(f_a(τ)) = f_{aM}(τ)` for every Fricke function `f_a`,
`a ≠ 0`. Then `σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` without poles on the upper half-plane. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction {τ : ℍ}
    (h₄ : ModularForm.E₄ τ ≠ 0) (h₆ : ModularForm.E₆ τ ≠ 0) {σ : ℂ →+* ℂ}
    (hσ : σ (ModularForm.j τ) = ModularForm.j τ) {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a : Fin 2 → ZMod N, a ≠ 0 →
      σ (frickeFunction a τ) = frickeFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N}
    (hF : ∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ')) ≠ ∞) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, -, hγ⟩ := exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (N := N) hσ
  -- On the Fricke values `γ` and `M` agree, so `M⁻¹ γ` fixes them all and is `± 1`.
  have hfricke (a : Fin 2 → ZMod N) :
      frickeFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) τ = σ (frickeFunction a τ) := by
    have h := hγ (frickeModularFunction a) (fun τ' ↦ by simp) (frickeFunction a τ)
      (by simp only [coe_frickeModularFunction, frickeMeromorphicFunction_ofQuotient_mk])
    simpa only [unop_modularFunctionFieldGLAction_frickeModularFunction,
      coe_frickeModularFunction, frickeMeromorphicFunction_ofQuotient_mk,
      OnePoint.coe_eq_coe] using h
  have hpm : M⁻¹ * γ = 1 ∨ M⁻¹ * γ = -1 := by
    refine (forall_frickeFunction_vecMul_apply_eq_iff h₄ h₆ (M⁻¹ * γ)).mp fun a ha ↦ ?_
    have ha' : a ᵥ* ((M⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) ≠ 0 := by
      intro h0
      apply ha
      simpa [Matrix.vecMul_vecMul] using
        congrArg (· ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) h0
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hfricke, hM _ ha', Matrix.vecMul_vecMul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  have hMγ : modularFunctionFieldGLAction N γ = modularFunctionFieldGLAction N M := by
    rcases hpm with h | h
    · rw [inv_mul_eq_one.mp h]
    · rw [inv_mul_eq_iff_eq_mul.mp h, mul_neg_one, modularFunctionFieldGLAction_neg]
  rw [← hMγ]
  exact hγ F hF z hz

end TauCeti
