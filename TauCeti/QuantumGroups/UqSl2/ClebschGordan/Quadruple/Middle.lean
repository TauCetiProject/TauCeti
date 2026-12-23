/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection
public import TauCeti.Algebra.Bialgebra.Module.Pi
public import TauCeti.LinearAlgebra.Pi

/-! # Two-pair channel coordinates for four signed ladders

The middle bracketing first couples the two pairs independently and then couples
both resulting ladders. Its coordinates retain the existing binary inclusion
normalization, so they can be used between the two associators of the fourfold
recoupling path.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule

variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Channel coordinates for the bracketing `(L_m ⊗ L_n) ⊗ (L_p ⊗ L_r)`. -/
abbrev ClebschGordanQuadMiddle :=
  ∀ i : Fin (min m n + 1), ∀ j : Fin (min p r + 1),
    ∀ k : Fin (min (m + n - 2 * (i : ℕ)) (p + r - 2 * (j : ℕ)) + 1),
      LadderModule q (m + n - 2 * (i : ℕ) + (p + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
        ((ε * δ) * (ζ * θ))

variable {q m n p r ε δ ζ θ}

/-- The normalized decomposition of the tensor product of the two ladder pairs. -/
def clebschGordanQuadMiddleEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadMiddle q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q)
        (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)) :=
  (LinearEquiv.piCongrRight fun _ =>
    LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      ((LinearEquiv.piCongrRight fun i : Fin (min m n + 1) =>
        (piRight ℂ (UqSl2 q)
          (fun j : Fin (min p r + 1) => LadderModule q (p + r - 2 * (j : ℕ)) (ζ * θ))
          (LadderModule q (m + n - 2 * (i : ℕ)) (ε * δ))).symm).trans
        ((piLeft ℂ (UqSl2 q)
          (fun i : Fin (min m n + 1) => LadderModule q (m + n - 2 * (i : ℕ)) (ε * δ))
          (∀ j : Fin (min p r + 1), LadderModule q (p + r - 2 * (j : ℕ)) (ζ * θ))).symm.trans
            (tensorCongr ℂ (UqSl2 q) (clebschGordanEquiv hq) (clebschGordanEquiv hq))))

/-- A single middle channel is the binary inclusion followed by both pair inclusions. -/
@[simp] theorem clebschGordanQuadMiddleEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min p r + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ)) (p + r - 2 * (j : ℕ)) + 1))
    (x : LadderModule q
      (m + n - 2 * (i : ℕ) + (p + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
      ((ε * δ) * (ζ * θ))) :
    clebschGordanQuadMiddleEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq i) (clebschGordanInclusion hq j)
        (clebschGordanInclusion hq k x) := by
  simp only [clebschGordanQuadMiddleEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_single, clebschGordanEquiv_single,
    piRight_symm_single, piLeft_symm_single, tensorCongr_apply]
  rw [← LinearMap.comp_apply, ← tensorMap_comp, clebschGordanEquiv_comp_single]
  rw [← LinearMap.comp_apply, ← tensorMap_comp]
  simp only [LinearMap.comp_id, clebschGordanEquiv_comp_single]

/-- Extraction of a middle coordinate uses the two pair projections and the outer projection. -/
@[simp] theorem clebschGordanQuadMiddleEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q)
      (Tensor ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ))
      (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ)))
    (i : Fin (min m n + 1)) (j : Fin (min p r + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ)) (p + r - 2 * (j : ℕ)) + 1)) :
    (clebschGordanQuadMiddleEquiv hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q) (clebschGordanProjection hq i)
          (clebschGordanProjection hq j) x) := by
  induction x using Tensor.inductionOn with
  | htmul a b =>
    simp [clebschGordanQuadMiddleEquiv, piLeft_apply, piRight_apply,
      clebschGordanProjection_apply]
  | hadd x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end TauCeti.UqSl2
