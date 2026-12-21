/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Pentagon

/-!
# Full coordinates for the right-associated fourfold signed ladder tensor

The three finite channel indices agree with the existing fourfold right projection.
Binary Clebsch–Gordan decomposition, the existing right-associated triple decomposition,
and the canonical tensor/Pi equivalences give an actual Uq-linear equivalence.
This supplies a complete coordinate model for the existing fourfold projection.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule

variable (q : ℂ) [Fact (q ≠ 0)] (m n p r : ℕ) (ε δ ζ θ : ℤˣ)

/-- Coordinates for the fully right-associated fourfold signed ladder tensor. -/
abbrev ClebschGordanQuadRight :=
  ∀ i : Fin (min p r + 1),
    ∀ j : Fin (min n (p + r - 2 * (i : ℕ)) + 1),
      ∀ k : Fin (min m (n + (p + r - 2 * (i : ℕ)) - 2 * (j : ℕ)) + 1),
        LadderModule q (m + (n + (p + r - 2 * (i : ℕ)) - 2 * (j : ℕ)) - 2 * (k : ℕ))
          (ε * (δ * (ζ * θ)))

variable {q m n p r ε δ ζ θ}

/-- The full right-associated fourfold decomposition, using canonical finite Pi tensors. -/
def clebschGordanQuadRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadRight q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ)
          (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))) :=
  (LinearEquiv.piCongrRight fun i : Fin (min p r + 1) =>
    clebschGordanRightEquiv (m := m) (n := n) (p := p + r - 2 * (i : ℕ))
      (ε := ε) (δ := δ) (ζ := ζ * θ) hq).trans
    ((piRight ℂ (UqSl2 q)
      (fun i : Fin (min p r + 1) => Tensor ℂ (UqSl2 q) (LadderModule q n δ)
        (LadderModule q (p + r - 2 * (i : ℕ)) (ζ * θ)))
      (LadderModule q m ε)).symm.trans
        ((tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
          (piRight ℂ (UqSl2 q)
            (fun i : Fin (min p r + 1) =>
              LadderModule q (p + r - 2 * (i : ℕ)) (ζ * θ))
            (LadderModule q n δ)).symm).trans
              (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
                (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
                  (clebschGordanEquiv (m := p) (n := r) (ε := ζ) (δ := θ) hq)))))

/-- A single fourfold coordinate is included by the existing normalized binary and triple maps. -/
@[simp] theorem clebschGordanQuadRightEquiv_single (hq : IsGenericQuantumParameter q)
    (i : Fin (min p r + 1)) (j : Fin (min n (p + r - 2 * (i : ℕ)) + 1))
    (k : Fin (min m (n + (p + r - 2 * (i : ℕ)) - 2 * (j : ℕ)) + 1))
    (x : LadderModule q
      (m + (n + (p + r - 2 * (i : ℕ)) - 2 * (j : ℕ)) - 2 * (k : ℕ))
      (ε * (δ * (ζ * θ)))) :
    clebschGordanQuadRightEquiv hq (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        (tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanInclusion hq i))
          (clebschGordanRightInclusion hq j k x) := by
  let V := fun t : Fin (min p r + 1) =>
    LadderModule q (p + r - 2 * (t : ℕ)) (ζ * θ)
  have h (z : Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (V i))) :
      tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
        (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) (clebschGordanEquiv hq))
          (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _)
            (piRight ℂ (UqSl2 q) V (LadderModule q n δ)).symm
              ((piRight ℂ (UqSl2 q)
                (fun t => Tensor ℂ (UqSl2 q) (LadderModule q n δ) (V t))
                (LadderModule q m ε)).symm (Pi.single i z))) =
        tensorMap ℂ (UqSl2 q) LinearMap.id
          (tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanInclusion hq i)) z := by
    induction z using Tensor.inductionOn with
    | htmul a b =>
      induction b using Tensor.inductionOn with
      | htmul c d => simp [clebschGordanEquiv_single]
      | hadd b c hb hc => simp only [tmul_add, Pi.single_add, map_add, hb, hc]
    | hadd z w hz hw => simp only [Pi.single_add, map_add, hz, hw]
  simpa only [clebschGordanQuadRightEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_single, ← clebschGordanRightInclusion_eq_single] using
      h (clebschGordanRightInclusion hq j k x)

/-- Inverse coordinates are exactly the existing normalized fourfold right projections. -/
@[simp] theorem clebschGordanQuadRightEquiv_symm_apply (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ)
        (Tensor ℂ (UqSl2 q) (LadderModule q p ζ) (LadderModule q r θ))))
    (i : Fin (min p r + 1)) (j : Fin (min n (p + r - 2 * (i : ℕ)) + 1))
    (k : Fin (min m (n + (p + r - 2 * (i : ℕ)) - 2 * (j : ℕ)) + 1)) :
    (clebschGordanQuadRightEquiv hq).symm x i j k =
      clebschGordanQuadRightProjection hq i j k x := by
  induction x using Tensor.inductionOn with
  | htmul a b =>
    induction b using Tensor.inductionOn with
    | htmul c d =>
      simp [clebschGordanQuadRightEquiv, piRight_apply,
        clebschGordanQuadRightProjection_def, clebschGordanRightProjection_def,
        clebschGordanProjection_apply]
    | hadd b c hb hc => simp only [tmul_add, map_add, Pi.add_apply, hb, hc]
  | hadd x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end TauCeti.UqSl2
