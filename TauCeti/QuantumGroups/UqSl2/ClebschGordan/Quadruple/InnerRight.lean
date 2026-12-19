/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Recoupling

/-!
# Full coordinates for the inner-left three factors of a fourfold signed tensor

The bracketing is A tensor ((B tensor C) tensor D). Binary decomposition of
A with each triple-left channel, followed by the canonical finite Pi tensor
comparisons and the existing triple-left equivalence, gives full coordinates.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule

variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Coordinates for the fourfold bracketing A tensor ((B tensor C) tensor D). -/
abbrev ClebschGordanFourInnerRight :=
  ∀ i : Fin (min n p + 1),
    ∀ j : Fin (min (n + p - 2 * (i : ℕ)) r + 1),
      ∀ k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1),
        LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
          (ε * ((δ * ζ) * θ))

variable {q m n p r ε δ ζ θ}

/-- The full coordinate equivalence of A tensor ((B tensor C) tensor D). -/
def clebschGordanFourInnerRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourInnerRight q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
          (LadderModule q r θ)) :=
  (LinearEquiv.piCongrRight fun _ =>
    LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      ((LinearEquiv.piCongrRight fun i : Fin (min n p + 1) =>
        (piRight ℂ (UqSl2 q)
          (fun j : Fin (min (n + p - 2 * (i : ℕ)) r + 1) =>
            LadderModule q (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) ((δ * ζ) * θ))
          (LadderModule q m ε)).symm).trans
            ((piRight ℂ (UqSl2 q)
              (fun i : Fin (min n p + 1) =>
                ∀ j : Fin (min (n + p - 2 * (i : ℕ)) r + 1),
                  LadderModule q (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) ((δ * ζ) * θ))
              (LadderModule q m ε)).symm.trans
                (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
                  (clebschGordanLeftEquiv (m := n) (n := p) (p := r)
                    (ε := δ) (δ := ζ) (ζ := θ) hq))))

/-- Single coordinates use the existing normalized triple-left and binary inclusions. -/
@[simp] theorem clebschGordanFourInnerRightEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
      (ε * ((δ * ζ) * θ))) :
    clebschGordanFourInnerRightEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanLeftInclusion hq i j)
        (clebschGordanInclusion hq k x) := by
  let V := fun i : Fin (min n p + 1) =>
    fun j : Fin (min (n + p - 2 * (i : ℕ)) r + 1) =>
      LadderModule q (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) ((δ * ζ) * θ)
  have h (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε) (V i j)) :
      tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (clebschGordanLeftEquiv hq)
        ((piRight ℂ (UqSl2 q) (fun i => ∀ j, V i j) (LadderModule q m ε)).symm
          (Pi.single i ((piRight ℂ (UqSl2 q) (V i) (LadderModule q m ε)).symm
            (Pi.single j z)))) =
      tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanLeftInclusion hq i j) z := by
    induction z using Tensor.inductionOn with
    | htmul a b => simp [clebschGordanLeftInclusion_eq_single]
    | hadd z w hz hw => simp only [Pi.single_add, map_add, hz, hw]
  simpa only [clebschGordanFourInnerRightEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_single, clebschGordanEquiv_single] using
      h (clebschGordanInclusion hq k x)

/-- Inverse coordinates first extract a triple-left channel and then the outer binary channel. -/
@[simp] theorem clebschGordanFourInnerRightEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
        (LadderModule q r θ)))
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1)) :
    (clebschGordanFourInnerRightEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanLeftProjection hq i j) x) := by
  induction x using Tensor.inductionOn with
  | htmul a b =>
    simp [clebschGordanFourInnerRightEquiv, piRight_apply,
      clebschGordanLeftProjection_def, clebschGordanProjection_apply]
  | hadd x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end TauCeti.UqSl2
