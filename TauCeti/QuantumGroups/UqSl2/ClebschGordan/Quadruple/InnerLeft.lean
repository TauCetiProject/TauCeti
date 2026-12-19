/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Pentagon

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
abbrev ClebschGordanFourInnerLeft :=
  ∀ i : Fin (min n p + 1),
    ∀ j : Fin (min m (n + p - 2 * (i : ℕ)) + 1),
      ∀ k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1),
        LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          ((ε * (δ * ζ)) * θ)

variable {q m n p r ε δ ζ θ}

/-- The existing normalized binary and triple decompositions give all fourfold coordinates. -/
def clebschGordanFourInnerLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourInnerLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) (LadderModule q r θ) :=
  (LinearEquiv.piCongrRight fun i : Fin (min n p + 1) =>
    (LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      (piLeft ℂ (UqSl2 q)
        (fun j : Fin (min m (n + p - 2 * (i : ℕ)) + 1) =>
          LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) (ε * (δ * ζ)))
        (LadderModule q r θ)).symm).trans
    ((piLeft ℂ (UqSl2 q)
      (fun i : Fin (min n p + 1) =>
        ∀ j : Fin (min m (n + p - 2 * (i : ℕ)) + 1),
          LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) (ε * (δ * ζ)))
      (LadderModule q r θ)).symm.trans
        (tensorCongr ℂ (UqSl2 q) (clebschGordanRightEquiv hq) (LinearEquiv.refl _ _)))

/-- One coordinate channel is the existing right triple inclusion followed by a binary inclusion. -/
theorem clebschGordanFourInnerLeftEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      ((ε * (δ * ζ)) * θ)) :
    clebschGordanFourInnerLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) (clebschGordanRightInclusion hq i j) LinearMap.id
        (clebschGordanInclusion hq k x) := by
  let ei := piLeft ℂ (UqSl2 q)
    (fun j : Fin (min m (n + p - 2 * (i : ℕ)) + 1) =>
      LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) (ε * (δ * ζ)))
    (LadderModule q r θ)
  let eo := piLeft ℂ (UqSl2 q)
    (fun i : Fin (min n p + 1) =>
      ∀ j : Fin (min m (n + p - 2 * (i : ℕ)) + 1),
        LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) (ε * (δ * ζ)))
    (LadderModule q r θ)
  have hs (z : Tensor ℂ (UqSl2 q)
      (LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) (ε * (δ * ζ)))
      (LadderModule q r θ)) :
      tensorCongr ℂ (UqSl2 q) (clebschGordanRightEquiv hq) (LinearEquiv.refl _ _)
        (eo.symm (Pi.single i (ei.symm (Pi.single j z)))) =
      tensorMap ℂ (UqSl2 q) (clebschGordanRightInclusion hq i j) LinearMap.id z := by
    induction z using Tensor.inductionOn with
    | htmul a b =>
      simp only [ei, eo, piLeft_symm_single_tmul, tensorCongr_tmul,
        LinearEquiv.refl_apply, tensorMap_tmul, LinearMap.id_apply]
      rw [clebschGordanRightInclusion_eq_single]
    | hadd a b ha hb => simp only [map_add, Pi.single_add, ha, hb]
  simp only [clebschGordanFourInnerLeftEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_single, clebschGordanEquiv_single]
  change tensorCongr ℂ (UqSl2 q) (clebschGordanRightEquiv hq) (LinearEquiv.refl _ _)
    (eo.symm (Pi.single i (ei.symm (Pi.single j (clebschGordanInclusion hq k x))))) = _
  exact hs _

/-- The inverse coordinates are the existing triple projection followed by a binary projection. -/
theorem clebschGordanFourInnerLeftEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))) (LadderModule q r θ))
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1)) :
    (clebschGordanFourInnerLeftEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) (clebschGordanRightProjection hq i j) LinearMap.id x) := by
  induction x using Tensor.inductionOn with
  | htmul a b =>
    simp [clebschGordanFourInnerLeftEquiv, piLeft_apply,
      clebschGordanProjection_apply, clebschGordanRightProjection_eq_symm]
  | hadd x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end TauCeti.UqSl2
