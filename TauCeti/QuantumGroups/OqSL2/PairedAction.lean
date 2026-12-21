/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.QuantumGroups.OqSL2.Pairing
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic

/-!
# The paired algebra action on an O_q(SL₂) comodule

The native Hopf pairing and convolution action give an actual algebra map from
U_q(sl₂) to the endomorphisms of any native right O_q(SL₂) comodule. No finite
basis of the comodule or finiteness of either Hopf algebra is required.

This is the algebraic action used in QuantumGroups §8.6's coefficient comparison.
It does not assert positivity, unitarity, or an equivalence of categories.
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
    change hopfPairing hq β 1 f = (1 : WithConv (OqSL2 q →ₗ[ℂ] ℂ)).ofConv f
    rw [LinearMap.ofConv_one_eq_counit]
    exact hopfPairing_one_left hq β f
  · intro x y
    apply WithConv.ofConv_injective
    ext f
    change hopfPairing hq β (x * y) f =
      (WithConv.toConv (hopfPairing hq β x) * WithConv.toConv (hopfPairing hq β y)).ofConv f
    rw [LinearMap.convMul_apply]
    exact hopfPairing_mul_left hq β x y f

/-- The paired action contracts the unchanged native coaction against the Hopf pairing. -/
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
  exact Comodule.convolutionAction_apply (WithConv.toConv (hopfPairing hq β x)) m
end TauCeti.UqSl2
