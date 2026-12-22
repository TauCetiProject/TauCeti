/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Recoupling
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.FamilyTensor

/-!
# Complete coordinates for the inner-right-associated fourfold tensor

The bracketing is A tensor ((B tensor C) tensor D). Binary decomposition of
A with each triple-left channel, followed by the canonical finite Pi tensor
comparisons and the existing triple-left equivalence, gives full coordinates.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule

variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Coordinates for the fourfold bracketing A tensor ((B tensor C) tensor D). -/
abbrev ClebschGordanQuadInnerRight :=
  ∀ i : Fin (min n p + 1),
    ∀ j : Fin (min (n + p - 2 * (i : ℕ)) r + 1),
      ∀ k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1),
        LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
          (ε * ((δ * ζ) * θ))

variable {q m n p r ε δ ζ θ}

/-- The full coordinate equivalence of A tensor ((B tensor C) tensor D). -/
def clebschGordanQuadInnerRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadInnerRight q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
          (LadderModule q r θ)) :=
  clebschGordanFamilyTensorLeftEquiv
    (fun (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1)) =>
      n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) ε ((δ * ζ) * θ) m
    (clebschGordanLeftEquiv (m := n) (n := p) (p := r)
      (ε := δ) (δ := ζ) (ζ := θ) hq) hq

/-- Single coordinates use the existing normalized triple-left and binary inclusions. -/
@[simp] theorem clebschGordanQuadInnerRightEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
      (ε * ((δ * ζ) * θ))) :
    clebschGordanQuadInnerRightEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanLeftInclusion hq i j)
        (clebschGordanInclusion hq k x) := by
  rw [clebschGordanQuadInnerRightEquiv, clebschGordanFamilyTensorLeftEquiv_single]
  apply congrArg (fun f => tensorMap ℂ (UqSl2 q) LinearMap.id f
    (clebschGordanInclusion hq k x))
  apply LinearMap.ext
  intro z
  exact (clebschGordanLeftInclusion_eq_single (m := n) (n := p) (p := r)
    (ε := δ) (δ := ζ) (ζ := θ) hq i j z).symm

/-- Inverse coordinates first extract a triple-left channel and then the outer binary channel. -/
@[simp] theorem clebschGordanQuadInnerRightEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
        (LadderModule q r θ)))
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1)) :
    (clebschGordanQuadInnerRightEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanLeftProjection hq i j) x) := by
  rw [clebschGordanQuadInnerRightEquiv, clebschGordanFamilyTensorLeftEquiv_symm_apply]
  apply congrArg (fun f => clebschGordanProjection hq k
    (tensorMap ℂ (UqSl2 q) LinearMap.id f x))
  apply LinearMap.ext
  intro z
  exact (clebschGordanLeftProjection_eq_symm (m := n) (n := p) (p := r)
    (ε := δ) (δ := ζ) (ζ := θ) hq i j z).symm

end TauCeti.UqSl2
