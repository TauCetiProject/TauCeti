/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Recoupling
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.FamilyTensor

/-!
# Complete coordinates for the inner-left-associated fourfold tensor

The existing binary and right triple Clebsch–Gordan equivalences assemble every
finite channel of `(L_m ⊗ (L_n ⊗ L_p)) ⊗ L_r`. The indices are those of
the existing right triple decomposition followed by
the binary decomposition with the fourth factor.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Finite channel coordinates for the inner-left-associated fourfold tensor. -/
abbrev ClebschGordanQuadInnerLeft :=
  ∀ i : Fin (min n p + 1),
    ∀ j : Fin (min m (n + p - 2 * (i : ℕ)) + 1),
      ∀ k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1),
        LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          ((ε * (δ * ζ)) * θ)

variable {q m n p r ε δ ζ θ}

/-- The existing normalized binary and triple decompositions give all fourfold coordinates. -/
def clebschGordanQuadInnerLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadInnerLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) (LadderModule q r θ) :=
  clebschGordanFamilyTensorRightEquiv (fun (i : Fin (min n p + 1))
      (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1)) =>
        m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ))
    (ε * (δ * ζ)) θ r (clebschGordanRightEquiv hq) hq

/-- One coordinate channel is the existing right triple inclusion followed by a binary inclusion. -/
@[simp] theorem clebschGordanQuadInnerLeftEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      ((ε * (δ * ζ)) * θ)) :
    clebschGordanQuadInnerLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) (clebschGordanRightInclusion hq i j) LinearMap.id
        (clebschGordanInclusion hq k x) := by
  rw [clebschGordanQuadInnerLeftEquiv, clebschGordanFamilyTensorRightEquiv_single]
  congr 2
  ext z
  exact (clebschGordanRightInclusion_eq_single hq i j z).symm

/-- The inverse coordinates are the existing triple projection followed by a binary projection. -/
@[simp] theorem clebschGordanQuadInnerLeftEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) (LadderModule q r θ))
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1)) :
    (clebschGordanQuadInnerLeftEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) (clebschGordanRightProjection hq i j) LinearMap.id x) := by
  rw [clebschGordanQuadInnerLeftEquiv, clebschGordanFamilyTensorRightEquiv_symm_apply]
  have hp : (LinearMap.proj j).comp
      ((LinearMap.proj i).comp
        (clebschGordanRightEquiv (ε := ε) (δ := δ) (ζ := ζ) hq).symm.toLinearMap) =
      clebschGordanRightProjection hq i j := by
    apply LinearMap.ext
    intro z
    exact (clebschGordanRightProjection_eq_symm hq i j z).symm
  rw [hp]

end TauCeti.UqSl2
