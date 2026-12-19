/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Pentagon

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
abbrev ClebschGordanFourLeft :=
  ∀ i : Fin (min m n + 1),
    ∀ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
      ∀ k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1),
        LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
          (((ε * δ) * ζ) * θ)

variable {q m n p r ε δ ζ θ}

/-- The existing normalized binary and triple decompositions give all fourfold coordinates. -/
def clebschGordanFourLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
          (LadderModule q p ζ)) (LadderModule q r θ) :=
  (LinearEquiv.piCongrRight fun i : Fin (min m n + 1) =>
    (LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      (piLeft ℂ (UqSl2 q)
        (fun j : Fin (min (m + n - 2 * (i : ℕ)) p + 1) =>
          LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ))
        (LadderModule q r θ)).symm).trans
    ((piLeft ℂ (UqSl2 q)
      (fun i : Fin (min m n + 1) =>
        ∀ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
          LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ))
      (LadderModule q r θ)).symm.trans
        (tensorCongr ℂ (UqSl2 q) (clebschGordanLeftEquiv hq) (LinearEquiv.refl _ _)))

/-- One coordinate channel is the existing normalized fourfold inclusion. -/
theorem clebschGordanFourLeftEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanFourLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      clebschGordanQuadLeftInclusion hq i j k x := by
  let ei := piLeft ℂ (UqSl2 q)
    (fun j : Fin (min (m + n - 2 * (i : ℕ)) p + 1) =>
      LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ))
    (LadderModule q r θ)
  let eo := piLeft ℂ (UqSl2 q)
    (fun i : Fin (min m n + 1) =>
      ∀ j : Fin (min (m + n - 2 * (i : ℕ)) p + 1),
        LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ))
    (LadderModule q r θ)
  have hs (z : Tensor ℂ (UqSl2 q)
      (LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) ((ε * δ) * ζ))
      (LadderModule q r θ)) :
      tensorCongr ℂ (UqSl2 q) (clebschGordanLeftEquiv hq) (LinearEquiv.refl _ _)
        (eo.symm (Pi.single i (ei.symm (Pi.single j z)))) =
      tensorMap ℂ (UqSl2 q) (clebschGordanLeftInclusion hq i j) LinearMap.id z := by
    induction z using Tensor.inductionOn with
    | htmul a b =>
      simp only [ei, eo, piLeft_symm_single_tmul, tensorCongr_tmul,
        LinearEquiv.refl_apply, tensorMap_tmul, LinearMap.id_apply]
      rw [clebschGordanLeftInclusion_eq_single]
    | hadd a b ha hb => simp only [map_add, Pi.single_add, ha, hb]
  simp only [clebschGordanFourLeftEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_single, clebschGordanEquiv_single]
  change tensorCongr ℂ (UqSl2 q) (clebschGordanLeftEquiv hq) (LinearEquiv.refl _ _)
    (eo.symm (Pi.single i (ei.symm (Pi.single j (clebschGordanInclusion hq k x))))) = _
  rw [hs, clebschGordanQuadLeftInclusion_def, LinearMap.comp_apply]

/-- The inverse coordinates are the existing triple projection followed by a binary projection. -/
theorem clebschGordanFourLeftEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (LadderModule q p ζ)) (LadderModule q r θ))
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1)) :
    (clebschGordanFourLeftEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) (clebschGordanLeftProjection hq i j) LinearMap.id x) := by
  induction x using Tensor.inductionOn with
  | htmul a b =>
    simp [clebschGordanFourLeftEquiv, piLeft_apply,
      clebschGordanProjection_apply, clebschGordanLeftProjection_eq_symm]
  | hadd x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end TauCeti.UqSl2
