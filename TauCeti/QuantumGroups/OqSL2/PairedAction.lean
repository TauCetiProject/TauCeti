/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Pairing
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# The paired algebra action on an O_q(SL₂) comodule

The native Hopf pairing and convolution action give an actual algebra map from
U_q(sl₂) to the endomorphisms of any native right O_q(SL₂) comodule. No finite
basis of the comodule or finiteness of either Hopf algebra is required.

Applied to the fundamental right comodule on column vectors, this action is the fundamental
representation of U_q(sl₂) on column vectors (`pairedAction_fundamentalComodule_eq_mulVecLin`),
so matrix coefficients of comodules can be compared with those of representations. Comodule
morphisms intertwine the action (`TauCeti.Comodule.Hom.map_pairedAction`). It does not assert
positivity, unitarity, or an equivalence of categories.
The construction uses the existing pairing equations from OqSL2.Pairing and the
existing native convolution action; it proves no new Hopf pairing laws.

C. Kassel, Quantum Groups, Springer GTM 155 (1995), Definition III.6.1,
p. 62 defines a left comodule. Tensor flip identifies the native right
C-comodule convention with that left convention over the opposite coalgebra.
-/

public noncomputable section
namespace TauCeti.UqSl2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)
  {M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- The native right coaction, paired with U_q(sl₂), gives its algebra action on M. -/
def pairedAction :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    TauCeti.Comodule ℂ (OqSL2 q) M → UqSl2 q →ₐ[ℂ] Module.End ℂ M := by
  letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro σ
  letI := σ
  refine (Comodule.convolutionAction (R := ℂ) (C := OqSL2 q) (M := M)).comp
    (AlgHom.ofLinearMap
      ((WithConv.linearEquiv ℂ (OqSL2 q →ₗ[ℂ] ℂ)).symm.toLinearMap.comp
        (hopfPairing hq β)) ?_ ?_)
  · apply WithConv.ofConv_injective
    ext f
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WithConv.symm_linearEquiv_apply,
      WithConv.ofConv_toConv, LinearMap.ofConv_one_eq_counit]
    exact hopfPairing_one_left hq β f
  · intro x y
    apply WithConv.ofConv_injective
    ext f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      WithConv.symm_linearEquiv_apply, WithConv.ofConv_toConv]
    rw [LinearMap.convMul_apply]
    exact hopfPairing_mul_left hq β x y f

/-- The paired action of `x` is the convolution action of the functional `⟨x, -⟩`. -/
theorem pairedAction_eq_convolutionAction :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (σ : Comodule ℂ (OqSL2 q) M) (x : UqSl2 q),
      letI := σ
      pairedAction hq β σ x =
        Comodule.convolutionAction (R := ℂ) (C := OqSL2 q) (M := M)
          (WithConv.toConv (hopfPairing hq β x)) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro σ x
  let := σ
  simp only [pairedAction, AlgHom.comp_apply, AlgHom.ofLinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, WithConv.symm_linearEquiv_apply]

/-- The paired action contracts the unchanged native coaction against the Hopf pairing. -/
@[simp]
theorem pairedAction_apply :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ (σ : Comodule ℂ (OqSL2 q) M) (x : UqSl2 q) (m : M),
      letI := σ
      pairedAction hq β σ x m =
        LinearMap.tensorComponent (hopfPairing hq β x)
          (Comodule.coact (R := ℂ) (C := OqSL2 q) m) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro σ x m
  let := σ
  rw [pairedAction_eq_convolutionAction, Comodule.convolutionAction_apply,
    WithConv.ofConv_toConv]

end TauCeti.UqSl2

namespace TauCeti.Comodule.Hom

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ)
  {M N : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N] [Module ℂ N]

/-- Comodule morphisms intertwine the paired actions. -/
@[simp↓]
theorem map_pairedAction :
    letI : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
    ∀ [σ : Comodule ℂ (OqSL2 q) M] [τ : Comodule ℂ (OqSL2 q) N]
      (f : Hom ℂ (OqSL2 q) M N) (x : UqSl2 q) (m : M),
      f (UqSl2.pairedAction hq β σ x m) = UqSl2.pairedAction hq β τ x (f m) := by
  let : Fact (q ≠ 0) := ⟨ne_zero_of_sub_inv_ne_zero hq⟩
  intro σ τ f x m
  rw [UqSl2.pairedAction_eq_convolutionAction, UqSl2.pairedAction_eq_convolutionAction,
    f.map_convolutionAction]

end TauCeti.Comodule.Hom

