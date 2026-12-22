/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Pentagon
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.FamilyTensor

/-!
# Complete coordinates for the fully left-associated fourfold tensor

The existing binary and left triple Clebsch–Gordan equivalences assemble every
finite channel of `((L_m ⊗ L_n) ⊗ L_p) ⊗ L_r`. Each channel has exactly the
indices and sign parentheses of `clebschGordanQuadLeftInclusion`.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Finite channel coordinates for the fully left-associated fourfold tensor. -/
abbrev ClebschGordanQuadLeft :=
  ∀ i : Fin (min m n + 1),
    ∀ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
      ∀ k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1),
        LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          (((ε * δ) * ζ) * θ)

variable {q m n p r ε δ ζ θ}

/-- The existing normalized binary and triple decompositions give all fourfold coordinates. -/
def clebschGordanQuadLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
          (LadderModule q p ζ)) (LadderModule q r θ) :=
  clebschGordanFamilyTensorRightEquiv (fun (i : Fin (min m n + 1))
      (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1)) =>
        m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ))
    ((ε * δ) * ζ) θ r (clebschGordanLeftEquiv hq) hq

/-- One coordinate channel is the existing normalized fourfold inclusion. -/
@[simp] theorem clebschGordanQuadLeftEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanQuadLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      clebschGordanQuadLeftInclusion hq i j k x := by
  rw [clebschGordanQuadLeftEquiv, clebschGordanFamilyTensorRightEquiv_single,
    clebschGordanQuadLeftInclusion_def, LinearMap.comp_apply]
  congr 2
  ext z
  exact (clebschGordanLeftInclusion_eq_single hq i j z).symm

/-- The inverse coordinates are the existing triple projection followed by a binary projection. -/
@[simp] theorem clebschGordanQuadLeftEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ)) (LadderModule q r θ))
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1)) :
    (clebschGordanQuadLeftEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) (clebschGordanLeftProjection hq i j) LinearMap.id x) := by
  rw [clebschGordanQuadLeftEquiv, clebschGordanFamilyTensorRightEquiv_symm_apply]
  have hp : (LinearMap.proj j).comp
      ((LinearMap.proj i).comp
        (clebschGordanLeftEquiv (ε := ε) (δ := δ) (ζ := ζ) hq).symm.toLinearMap) =
      clebschGordanLeftProjection hq i j := by
    apply LinearMap.ext
    intro z
    exact (clebschGordanLeftProjection_eq_symm hq i j z).symm
  rw [hp]

end TauCeti.UqSl2
