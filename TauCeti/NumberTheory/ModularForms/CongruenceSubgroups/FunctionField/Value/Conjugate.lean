/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.CyclotomicJ
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Localization
import TauCeti.RingTheory.Invariant.Basic

/-!
# Galois conjugates of values of level-`N` modular functions

Let `F_N` be the field of modular functions of level `N` with Fourier coefficients in `ℚ(ζ_N)`,
with its right action `F ↦ F^γ` of `GL(2, ℤ/Nℤ)` (`TauCeti.modularFunctionFieldGLAction`), and let
`τ` be a point of the upper half-plane. This file proves that every ring endomorphism `σ` of `ℂ`
fixing `j(τ)` acts on the values at `τ` of the functions in `F_N` finite at `τ` through a single
element of `GL(2, ℤ/Nℤ)`: there is `γ` with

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
This is the specialization of the Galois group of `F_N` over `ℚ(j)` at the point `τ`. A function
of `F_N` finite at `τ` is a quotient `G / H` of functions without poles on `ℍ` with `H(τ) ≠ 0`
(`TauCeti.exists_div_eq_of_apply_ne_infty`), so the law extends to it
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty`).

Where `j(τ) ≠ 0, 1728`, the Fricke values `f_a(τ)`, `a ≠ 0`, determine an element of
`GL(2, ℤ/Nℤ)` up to sign (`TauCeti.forall_frickeFunction_vecMul_apply_eq_iff`). So if `σ` sends
every Fricke value `f_a(τ)` to `f_{aM}(τ)` for some matrix `M`, then `σ(F(τ)) = F^M(τ)` for every
`F ∈ F_N` finite at `τ`
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction`): a law
of this shape for the values at `τ` follows from its case of the Fricke functions, which generate
`F_N` over `ℚ(ζ_N)(j)`. The comparison of `M` with `γ` works for any family of functions without
poles on `ℍ` that the general linear action permutes through their residue indices
(`TauCeti.apply_vecMul_inv_mul_eq_of_forall_map_apply_eq`). At an imaginary quadratic point `τ`
and for `σ` fixing `K(j(τ))`, the reciprocity law of complex multiplication is such a law, with
`M` a multiplication matrix; this file does not prove its Fricke case.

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

/-- The functions of `F_N` without poles on the upper half-plane. -/
private def holomorphicSubring (N : ℕ) [NeZero N] : Subring (modularFunctionField N) :=
  (holomorphicSubalgebra (Set.range ofQuotient)).toSubring.comap (modularFunctionField N).subtype

private theorem mem_holomorphicSubring {F : modularFunctionField N} :
    F ∈ holomorphicSubring N ↔
      ∀ τ : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  rw [holomorphicSubring, Subring.mem_comap, Subalgebra.mem_toSubring,
    mem_holomorphicSubalgebra_range_ofQuotient_iff]
  rfl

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
      γ • F = unop (modularFunctionFieldGLAction N (unop γ)) F := by
    rw [MulAction.compHom_smul_def, glRingAut, MonoidHom.comp_apply, MonoidHom.op_apply_apply]
    simp only [MulEquiv.toMonoidHom_eq_coe, Function.comp_apply, MonoidHom.coe_ofClass,
      MulEquiv.opOp_symm_apply, unop_op, RingAut.smul_def]
  have : IsInvariantSubring G (holomorphicSubring N) := ⟨fun γ F hF ↦ by
    rw [hsmul, mem_holomorphicSubring, forall_ne_infty_unop_modularFunctionFieldGLAction_iff]
    exact mem_holomorphicSubring.mp hF⟩
  let B := holomorphicSubring N
  have hsmulB (γ : G) (F : B) :
      ((γ • F : B) : modularFunctionField N) = unop (modularFunctionFieldGLAction N (unop γ)) F :=
    hsmul γ F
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
acts on `ℚ(ζ_N)` as `ζ_N ↦ ζ_N^(det γ)`, and such that for every `F ∈ F_N` finite at `τ`, `σ`
sends the value `F(τ)` to the value `F^γ(τ)` of the translate of `F`; in particular `F^γ` is
finite at `τ`. The law is first obtained for the functions without poles on the upper half-plane,
and extends to all functions finite at `τ`, which are quotients of those
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty`). -/
theorem exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq {τ : ℍ}
    {σ : ℂ →+* ℂ} (hσ : σ (ModularForm.j τ) = ModularForm.j τ) :
    ∃ γ : GL (Fin 2) (ZMod N),
      σ.comp (Subfield.closure {z : ℂ | z ^ N = 1}).subtype =
          (Subfield.closure {z : ℂ | z ^ N = 1}).subtype.comp (det γ).cyclotomicConjugate ∧
        ∀ F : modularFunctionField N, ∀ z : ℂ,
          (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
              (ofQuotient (Quotient.mk _ τ)) = z →
            (unop (modularFunctionFieldGLAction N γ) F :
                MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
                (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, hγ⟩ := exists_forall_apply_ofQuotient_eq_of_forall_ne_infty (N := N) hσ
  refine ⟨γ, RingHom.ext fun c ↦ ?_, fun F _ ↦
    unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty hγ F⟩
  -- On a constant, `F^γ` is the constant conjugated by `det γ`.
  have hc (c : Subfield.closure {z : ℂ | z ^ N = 1}) (τ' : ℍ) : (modularFunctionFieldConst N c :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) = ((c : ℂ) : OnePoint ℂ) := by
    simp [coe_modularFunctionFieldConst_apply, coe_algebraMap]
  have h := hγ _ (fun τ' ↦ (hc c τ').trans_ne (OnePoint.coe_ne_infty _)) _ (hc c τ)
  rw [unop_modularFunctionFieldGLAction_modularFunctionFieldConst, hc] at h
  exact (OnePoint.coe_injective h).symm

/-- **Two matrices inducing the same action on an equivariant family.** Let `σ` act on the
values at `τ` of the functions of `F_N` without poles on `ℍ` through `γ ∈ GL(2, ℤ/Nℤ)`. Let
`P a b ∈ F_N` be a family without poles on `ℍ`, with values `p a b` at the interior points and
permuted by the general linear action, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy
`σ(p a b (τ)) = p (a M) (b M) (τ)` for all nonzero `a`, `b`. Then `M⁻¹ γ` fixes the values
`p a b (τ)`. The Fricke functions, taken as `P a _ = f_a`, are such a family. -/
theorem apply_vecMul_inv_mul_eq_of_forall_map_apply_eq {τ : ℍ} {σ : ℂ →+* ℂ}
    {M γ : GL (Fin 2) (ZMod N)}
    (hγ : ∀ F : modularFunctionField N,
      (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = z →
        (unop (modularFunctionFieldGLAction N γ) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = σ z)
    (P : (Fin 2 → ZMod N) → (Fin 2 → ZMod N) → modularFunctionField N)
    (p : (Fin 2 → ZMod N) → (Fin 2 → ZMod N) → ℍ → ℂ)
    (hp : ∀ a b τ', (P a b : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ')) = p a b τ')
    (hP : ∀ (g : GL (Fin 2) (ZMod N)) a b, unop (modularFunctionFieldGLAction N g) (P a b) =
      P (a ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))) (b ᵥ* (g : Matrix (Fin 2) (Fin 2) (ZMod N))))
    (hM : ∀ a b : Fin 2 → ZMod N, a ≠ 0 → b ≠ 0 →
      σ (p a b τ) = p (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)))
        (b ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0) :
    p (a ᵥ* ((M⁻¹ * γ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
      (b ᵥ* ((M⁻¹ * γ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) τ = p a b τ := by
  set m : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    ((M⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) with hm
  have h := hγ (P (a ᵥ* m) (b ᵥ* m)) (fun τ' ↦ by simp [hp]) _ (hp _ _ τ)
  rw [hP, hp, hM _ _ ((M⁻¹).vecMul_ne_zero ha) ((M⁻¹).vecMul_ne_zero hb),
    OnePoint.coe_eq_coe] at h
  simpa only [Matrix.vecMul_vecMul, hm, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.vecMul_one] using h

/-- **The value law follows from the Fricke values.** Let `τ` be a point of the upper half-plane
with `j(τ) ≠ 0, 1728`, that is `E₄(τ) E₆(τ) ≠ 0`, let `σ` be a ring endomorphism of `ℂ` fixing
`j(τ)`, and let `M ∈ GL(2, ℤ/Nℤ)` satisfy `σ(f_a(τ)) = f_{aM}(τ)` for every Fricke function `f_a`,
`a ≠ 0`. Then `σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` finite at `τ`. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_frickeFunction {τ : ℍ}
    (h₄ : ModularForm.E₄ τ ≠ 0) (h₆ : ModularForm.E₆ τ ≠ 0) {σ : ℂ →+* ℂ}
    (hσ : σ (ModularForm.j τ) = ModularForm.j τ) {M : GL (Fin 2) (ZMod N)}
    (hM : ∀ a : Fin 2 → ZMod N, a ≠ 0 →
      σ (frickeFunction a τ) = frickeFunction (a ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N))) τ)
    {F : modularFunctionField N} {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨γ, -, hγ⟩ := exists_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
    (N := N) hσ
  -- `M⁻¹ γ` fixes the Fricke values, so it is `± 1`.
  have hpm : M⁻¹ * γ = 1 ∨ M⁻¹ * γ = -1 :=
    (forall_frickeFunction_vecMul_apply_eq_iff h₄ h₆ (M⁻¹ * γ)).mp fun a ha ↦
      apply_vecMul_inv_mul_eq_of_forall_map_apply_eq (fun F _ ↦ hγ F)
        (fun a _ ↦ frickeModularFunction a)
        (fun a _ ↦ frickeFunction a) (by simp) (fun g a _ ↦ by simp)
        (fun a _ ha _ ↦ hM a ha) ha ha
  have hMγ : modularFunctionFieldGLAction N γ = modularFunctionFieldGLAction N M := by
    rcases hpm with h | h
    · rw [inv_mul_eq_one.mp h]
    · rw [inv_mul_eq_iff_eq_mul.mp h, mul_neg_one, modularFunctionFieldGLAction_neg]
  rw [← hMγ]
  exact hγ F z hz

end TauCeti
