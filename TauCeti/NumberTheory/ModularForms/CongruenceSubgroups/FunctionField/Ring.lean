/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.LevelMap

/-!
# The ring of modular functions on `Y(N)` with cyclotomic coefficients

The field `F_N` of modular functions of level `N` with Fourier coefficients in `ℚ(ζ_N)`
(`TauCeti.modularFunctionField`) is the function field of the modular curve `X(N)` over
`ℚ(ζ_N)`. The functions in `F_N` without poles on the open curve `Y(N) = Γ(N) \ ℍ` form a subring
(`TauCeti.modularFunctionRing`), written `𝒪(Y(N))_ℚ` here, whose units are the modular units of
level `N` over `ℚ(ζ_N)`: the functions in `F_N` whose zeros and poles all lie at the cusps
(`TauCeti.isUnit_modularFunctionRing_iff`). For example `j ∈ 𝒪(Y(N))_ℚ` is not a unit, since it
vanishes at the orbit of `exp (2πi / 3)`.

The right action of `GL(2, ℤ/Nℤ)` on `F_N` preserves this ring, and so do the level maps
`F_M → F_N` for `M ∣ N`. The level maps are functorial and equivariant.

## Main declarations

* `TauCeti.modularFunctionRing`: the subring `𝒪(Y(N))_ℚ` of `F_N`.
* `TauCeti.isUnit_modularFunctionRing_iff`: its units are the functions with no zero on `ℍ`.
* `TauCeti.modularFunctionRingGLAction`: the right action of `GL(2, ℤ/Nℤ)`.
* `TauCeti.modularFunctionRingMap`: the level map `𝒪(Y(M))_ℚ → 𝒪(Y(N))_ℚ` for `M ∣ N`.
* `TauCeti.unop_modularFunctionRingGLAction_modularFunctionRingMap`: the level maps are
  equivariant.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §§6.1–6.2.
* D. S. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient UpperHalfPlane
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction OnePoint
open scoped MatrixGroups

namespace TauCeti

variable {M N : ℕ} [NeZero M] [NeZero N]

variable (N) in
/-- **The ring `𝒪(Y(N))_ℚ`** of the modular functions of level `N` which have their Fourier
coefficients at `∞` in `ℚ(ζ_N)` and no pole on the open modular curve `Y(N)`, as a subring of the
field `F_N`. -/
def modularFunctionRing : Subring (modularFunctionField N) :=
  (holomorphicSubalgebra (Set.range ofQuotient)).toSubring.comap (modularFunctionField N).subtype

/-- A function in `F_N` lies in `𝒪(Y(N))_ℚ` exactly when it has no pole on the upper half-plane. -/
theorem mem_modularFunctionRing {F : modularFunctionField N} :
    F ∈ modularFunctionRing N ↔
      ∀ τ : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ :=
  mem_holomorphicSubalgebra_range_ofQuotient_iff

/-- **The units of `𝒪(Y(N))_ℚ`** are the functions with no zero on the upper half-plane. -/
theorem isUnit_modularFunctionRing_iff {F : modularFunctionRing N} :
    IsUnit F ↔ ∀ τ : ℍ,
      ((F : modularFunctionField N) :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) := by
  have hF := mem_modularFunctionRing.mp F.property
  constructor
  · rintro ⟨u, rfl⟩ τ h₀
    -- At a zero of `u` the product `u u⁻¹ = 1` would vanish.
    have h := mul_apply_of_eq_coe h₀
      (coe_finitePart
        (mem_modularFunctionRing.mp (u⁻¹ : (modularFunctionRing N)ˣ).val.property τ)).symm
    have h₁ : ((u : modularFunctionRing N) : modularFunctionField N) *
        ((u⁻¹ : (modularFunctionRing N)ˣ) : modularFunctionRing N) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    rw [← Subfield.coe_mul, h₁] at h
    simp at h
  · intro h₀
    have hinv : (F : modularFunctionField N)⁻¹ ∈ modularFunctionRing N :=
      mem_modularFunctionRing.mpr fun τ ↦ by
        rw [Subfield.coe_inv, inv_apply (hF τ) (h₀ τ)]
        exact coe_ne_infty _
    have hne : (F : modularFunctionField N) ≠ 0 := fun h ↦ h₀ UpperHalfPlane.I (by simp [h])
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hne))

variable (N) in
/-- **The right action of `GL(2, ℤ/Nℤ)` on `𝒪(Y(N))_ℚ`**, the restriction of
`TauCeti.modularFunctionFieldGLAction`. -/
def modularFunctionRingGLAction :
    GL (Fin 2) (ZMod N) →* (modularFunctionRing N ≃+* modularFunctionRing N)ᵐᵒᵖ where
  toFun γ := op <| (unop (modularFunctionFieldGLAction N γ)).restrict _ _ fun F ↦ by
    rw [mem_modularFunctionRing, mem_modularFunctionRing,
      forall_ne_infty_unop_modularFunctionFieldGLAction_iff]
  map_one' := unop_injective <| RingEquiv.ext fun F ↦ Subtype.ext <| by
    simp
  map_mul' γ δ := unop_injective <| RingEquiv.ext fun F ↦ Subtype.ext <| by
    simp [RingAut.mul_apply]

/-- The action of `γ ∈ GL(2, ℤ/Nℤ)` on `𝒪(Y(N))_ℚ` is that on `F_N`. -/
@[simp]
theorem coe_unop_modularFunctionRingGLAction_apply (γ : GL (Fin 2) (ZMod N))
    (F : modularFunctionRing N) :
    (unop (modularFunctionRingGLAction N γ) F : modularFunctionField N) =
      unop (modularFunctionFieldGLAction N γ) F :=
  (rfl)

/-- Opposite matrices act in the same way on `𝒪(Y(N))_ℚ`. -/
@[simp]
theorem modularFunctionRingGLAction_neg (γ : GL (Fin 2) (ZMod N)) :
    modularFunctionRingGLAction N (-γ) = modularFunctionRingGLAction N γ :=
  unop_injective <| RingEquiv.ext fun F ↦ Subtype.ext <| by simp

/-- **The level map** `𝒪(Y(M))_ℚ →+* 𝒪(Y(N))_ℚ` for `M ∣ N`, the pullback along `Y(N) → Y(M)`. -/
def modularFunctionRingMap (h : M ∣ N) : modularFunctionRing M →+* modularFunctionRing N :=
  (modularFunctionFieldMap h).restrict _ _ fun F hF ↦ by
    rw [modularFunctionRing, Subring.mem_comap] at hF ⊢
    simpa using hF

/-- The level map on `𝒪(Y(M))_ℚ` is that on `F_M`. -/
@[simp]
theorem coe_modularFunctionRingMap_apply (h : M ∣ N) (F : modularFunctionRing M) :
    (modularFunctionRingMap h F : modularFunctionField N) = modularFunctionFieldMap h F :=
  (rfl)

/-- The level map `𝒪(Y(M))_ℚ →+* 𝒪(Y(N))_ℚ` is injective. -/
theorem modularFunctionRingMap_injective (h : M ∣ N) :
    Function.Injective (modularFunctionRingMap h) := fun F G hFG ↦
  Subtype.ext <| modularFunctionFieldMap_injective h <| by
    simpa only [coe_modularFunctionRingMap_apply] using congrArg Subtype.val hFG

/-- The level map `𝒪(Y(N))_ℚ →+* 𝒪(Y(N))_ℚ` is the identity. -/
@[simp]
theorem modularFunctionRingMap_refl :
    modularFunctionRingMap (dvd_refl N) = RingHom.id (modularFunctionRing N) :=
  RingHom.ext fun _ ↦ Subtype.ext <| by simp

/-- **Functoriality of the level maps.** For `L ∣ M ∣ N`, the level map from `𝒪(Y(L))_ℚ` to
`𝒪(Y(N))_ℚ` is the composite of the level maps through `𝒪(Y(M))_ℚ`. -/
theorem modularFunctionRingMap_comp {L : ℕ} [NeZero L] (h : L ∣ M) (k : M ∣ N) :
    (modularFunctionRingMap k).comp (modularFunctionRingMap h) =
      modularFunctionRingMap (h.trans k) :=
  RingHom.ext fun F ↦ Subtype.ext <| by
    simpa using RingHom.congr_fun (modularFunctionFieldMap_comp h k) F

/-- **The level map is equivariant.** For `M ∣ N` and `γ ∈ GL(2, ℤ/Nℤ)` with reduction `γ_M`
modulo `M`, the image under `γ` of the image of `F` in `𝒪(Y(N))_ℚ` is the image of `F` under
`γ_M`, mapped to `𝒪(Y(N))_ℚ`. -/
@[simp]
theorem unop_modularFunctionRingGLAction_modularFunctionRingMap (h : M ∣ N)
    (γ : GL (Fin 2) (ZMod N)) (F : modularFunctionRing M) :
    unop (modularFunctionRingGLAction N γ) (modularFunctionRingMap h F) =
      modularFunctionRingMap h (unop (modularFunctionRingGLAction M
        (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) γ)) F) :=
  Subtype.ext <| by simp

end TauCeti
