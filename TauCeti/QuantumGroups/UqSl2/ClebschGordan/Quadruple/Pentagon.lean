/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.Recoupling
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.InnerLeft
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Quadruple.InnerRight

/-! # Pentagon between the five complete channel spaces

Each edge is the actual coproduct tensor associator expressed in the normalized
channel coordinates of its two bracketings. The existing associator pentagon
therefore identifies the two complete coordinate maps. This statement retains
all channel components rather than choosing a highest-weight matrix entry.
The three edges on the longer path act through the existing normalized triple
recoupling maps, including preservation of the middle inner channel.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

/-- The first edge of the three-step path, reassociating the first three factors. -/
def clebschGordanFourLeftInnerLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourInnerLeft q m n p r ε δ ζ θ :=
  (clebschGordanFourLeftEquiv hq).trans
    ((tensorCongr ℂ (UqSl2 q)
      (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ))
      (LinearEquiv.refl _ (LadderModule q r θ))).trans
        (clebschGordanFourInnerLeftEquiv hq).symm)

/-- The middle edge of the three-step path, reassociating the outer factors. -/
def clebschGordanFourInnerLeftInnerRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourInnerLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourInnerRight q m n p r ε δ ζ θ :=
  (clebschGordanFourInnerLeftEquiv hq).trans
    ((assoc ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
      (LadderModule q r θ)).trans (clebschGordanFourInnerRightEquiv hq).symm)

/-- The final edge of the three-step path, reassociating the last three factors. -/
def clebschGordanFourInnerRightRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanFourInnerRight q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanFourRight q m n p r ε δ ζ θ :=
  (clebschGordanFourInnerRightEquiv hq).trans
    ((tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ (LadderModule q m ε))
      (assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ) (LadderModule q r θ))).trans
        (clebschGordanFourRightEquiv hq).symm)

/-- The first three-step edge computes the actual reassociation of the first three factors. -/
@[simp] theorem clebschGordanFourInnerLeftEquiv_leftInnerLeft
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanFourLeft q m n p r ε δ ζ θ) :
    clebschGordanFourInnerLeftEquiv hq (clebschGordanFourLeftInnerLeftEquiv hq x) =
      tensorMap ℂ (UqSl2 q)
        (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
          (LadderModule q p ζ)).toLinearMap LinearMap.id (clebschGordanFourLeftEquiv hq x) := by
  simp [clebschGordanFourLeftInnerLeftEquiv, tensorCongr_apply]

/-- The middle three-step edge computes the actual outer reassociation. -/
@[simp] theorem clebschGordanFourInnerRightEquiv_innerLeftInnerRight
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanFourInnerLeft q m n p r ε δ ζ θ) :
    clebschGordanFourInnerRightEquiv hq (clebschGordanFourInnerLeftInnerRightEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)) (LadderModule q r θ)
        (clebschGordanFourInnerLeftEquiv hq x) := by
  simp [clebschGordanFourInnerLeftInnerRightEquiv]

/-- The last three-step edge computes the actual reassociation of the last three factors. -/
@[simp] theorem clebschGordanFourRightEquiv_innerRightRight
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanFourInnerRight q m n p r ε δ ζ θ) :
    clebschGordanFourRightEquiv hq (clebschGordanFourInnerRightRightEquiv hq x) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        (assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)
          (LadderModule q r θ)).toLinearMap (clebschGordanFourInnerRightEquiv hq x) := by
  simp [clebschGordanFourInnerRightRightEquiv, tensorCongr_apply]

/-- The pentagon commutes on the five complete normalized channel spaces. -/
theorem clebschGordanFourRecouplingEquiv_pentagon (hq : IsGenericQuantumParameter q) :
    ((clebschGordanFourLeftInnerLeftEquiv
      (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).trans
        (clebschGordanFourInnerLeftInnerRightEquiv hq)).trans
          (clebschGordanFourInnerRightRightEquiv hq) =
      (clebschGordanFourLeftMiddleEquiv hq).trans (clebschGordanFourMiddleRightEquiv hq) := by
  rw [clebschGordanFourRecouplingEquiv_factorization]
  apply LinearEquiv.ext
  intro x
  apply (clebschGordanFourRightEquiv hq).injective
  simp only [clebschGordanFourLeftInnerLeftEquiv,
    clebschGordanFourInnerLeftInnerRightEquiv, clebschGordanFourInnerRightRightEquiv,
    clebschGordanFourRightEquiv_recoupling,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, tensorCongr_apply,
    ]
  rw [assoc_pentagon_apply]
  rfl




/-- The first three-step edge applies the existing triple recoupling to its inner channel. -/
theorem clebschGordanFourLeftInnerLeftEquiv_single_apply
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (a : Fin (min n p + 1)) (b : Fin (min m (n + p - 2 * (a : ℕ)) + 1))
    (c : Fin (min (m + (n + p - 2 * (a : ℕ)) - 2 * (b : ℕ)) r + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanFourLeftInnerLeftEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      clebschGordanProjection hq c
        (tensorMap ℂ (UqSl2 q) (recouplingHom hq i j a b) LinearMap.id
          (clebschGordanInclusion hq k x)) := by
  calc
    _ = (clebschGordanFourInnerLeftEquiv hq).symm
        (clebschGordanFourInnerLeftEquiv hq
          (clebschGordanFourLeftInnerLeftEquiv hq
            (Pi.single i (Pi.single j (Pi.single k x))))) a b c := by
      rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [clebschGordanFourInnerLeftEquiv_leftInnerLeft,
        clebschGordanFourInnerLeftEquiv_symm_apply, clebschGordanFourLeftEquiv_single,
        clebschGordanQuadLeftInclusion_def, LinearMap.comp_apply, recouplingHom_def]
      apply congrArg (clebschGordanProjection hq c)
      generalize clebschGordanInclusion hq k x = z
      have h₁ := congrArg (fun f => f z)
        (tensorMap_comp ℂ (UqSl2 q) (clebschGordanLeftInclusion hq i j)
          (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
            (LadderModule q p ζ)).toLinearMap
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q r θ)) LinearMap.id)
      simp only [LinearMap.id_comp, LinearMap.comp_apply] at h₁
      rw [← h₁]
      have h₂ := congrArg (fun f => f z)
        (tensorMap_comp ℂ (UqSl2 q)
          ((assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
            (LadderModule q p ζ)).toLinearMap.comp (clebschGordanLeftInclusion hq i j))
          (clebschGordanRightProjection hq a b)
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q r θ)) LinearMap.id)
      simpa only [LinearMap.id_comp, LinearMap.comp_apply] using h₂.symm

/-- The final three-step edge applies the existing triple recoupling to its right channel. -/
theorem clebschGordanFourInnerRightRightEquiv_single_apply
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1))
    (a : Fin (min p r + 1)) (b : Fin (min n (p + r - 2 * (a : ℕ)) + 1))
    (c : Fin (min m (n + (p + r - 2 * (a : ℕ)) - 2 * (b : ℕ)) + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
      (ε * ((δ * ζ) * θ))) :
    clebschGordanFourInnerRightRightEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      clebschGordanProjection hq c
        (tensorMap ℂ (UqSl2 q) LinearMap.id (recouplingHom hq i j a b)
          (clebschGordanInclusion hq k x)) := by
  calc
    _ = (clebschGordanFourRightEquiv hq).symm
        (clebschGordanFourRightEquiv hq
          (clebschGordanFourInnerRightRightEquiv hq
            (Pi.single i (Pi.single j (Pi.single k x))))) a b c := by
      rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [clebschGordanFourRightEquiv_innerRightRight,
        clebschGordanFourRightEquiv_symm_apply, clebschGordanFourInnerRightEquiv_single,
        clebschGordanQuadRightProjection_def, LinearMap.comp_apply,
        clebschGordanRightProjection_def, LinearMap.comp_apply, recouplingHom_def,
        clebschGordanRightProjection_def]
      apply congrArg (clebschGordanProjection hq c)
      generalize clebschGordanInclusion hq k x = z
      have h₁ := congrArg (fun f => f z)
        (tensorMap_comp ℂ (UqSl2 q)
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q m ε)) LinearMap.id
          (clebschGordanLeftInclusion hq i j)
          (assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)
            (LadderModule q r θ)).toLinearMap)
      simp only [LinearMap.id_comp, LinearMap.comp_apply] at h₁
      rw [← h₁]
      have h₂ := congrArg (fun f => f z)
        (tensorMap_comp ℂ (UqSl2 q)
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q m ε)) LinearMap.id
          ((assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)
            (LadderModule q r θ)).toLinearMap.comp (clebschGordanLeftInclusion hq i j))
          (tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanProjection hq a)))
      simp only [LinearMap.id_comp, LinearMap.comp_apply] at h₂
      rw [← h₂]
      have h₃ := congrArg (fun f => f z)
        (tensorMap_comp ℂ (UqSl2 q)
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q m ε)) LinearMap.id
          ((tensorMap ℂ (UqSl2 q) LinearMap.id (clebschGordanProjection hq a)).comp
            ((assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)
              (LadderModule q r θ)).toLinearMap.comp (clebschGordanLeftInclusion hq i j)))
          (clebschGordanProjection hq b))
      simpa only [LinearMap.id_comp, LinearMap.comp_apply,
        clebschGordanRightProjection_def, LinearMap.comp_assoc] using h₃.symm




private theorem innerRight_fixed_channel (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1))
    (g : ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ) :
    clebschGordanFourInnerRightEquiv hq (Pi.single i g) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq i) LinearMap.id)
        (clebschGordanRightEquiv hq g) := by
  let L : ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ →ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
          (LadderModule q r θ)) :=
    (clebschGordanFourInnerRightEquiv hq).toLinearMap.comp
      (LinearMap.single (UqSl2 q)
        (fun i : Fin (min n p + 1) =>
          ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ) i)
  let R : ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ →ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
          (LadderModule q r θ)) :=
    (tensorMap ℂ (UqSl2 q) LinearMap.id
      (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq i) LinearMap.id)).comp
        (clebschGordanRightEquiv hq).toLinearMap
  have h : L = R := by
    apply LinearMap.pi_ext
    intro j y
    have hj : L.comp (LinearMap.single (UqSl2 q) _ j) =
        R.comp (LinearMap.single (UqSl2 q) _ j) := by
      apply LinearMap.pi_ext
      intro k x
      simp only [L, R, LinearMap.comp_apply, LinearMap.single_apply,
        LinearEquiv.coe_toLinearMap, clebschGordanFourInnerRightEquiv_single,
        clebschGordanRightEquiv_single, clebschGordanLeftInclusion_def]
      have ht := congrArg (fun f => f (clebschGordanInclusion hq k x))
        (tensorMap_comp ℂ (UqSl2 q)
          (LinearMap.id (R := UqSl2 q) (M := LadderModule q m ε)) LinearMap.id
          (clebschGordanInclusion hq j)
          (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq i) LinearMap.id))
      simpa only [LinearMap.id_comp, LinearMap.comp_apply] using ht
    exact LinearMap.congr_fun hj y
  exact LinearMap.congr_fun h g

/-- The middle edge changes only the outer triple coordinates, preserving the inner channel. -/
theorem clebschGordanFourInnerLeftInnerRightEquiv_single
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      ((ε * (δ * ζ)) * θ)) :
    clebschGordanFourInnerLeftInnerRightEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) =
      Pi.single i
        (clebschGordanRecouplingEquiv (m := m) (n := n + p - 2 * (i : ℕ)) (p := r)
          (ε := ε) (δ := δ * ζ) (ζ := θ) hq (Pi.single j (Pi.single k x))) := by
  apply (clebschGordanFourInnerRightEquiv hq).injective
  rw [clebschGordanFourInnerRightEquiv_innerLeftInnerRight,
    clebschGordanFourInnerLeftEquiv_single, innerRight_fixed_channel,
    clebschGordanRightEquiv_recoupling, clebschGordanLeftEquiv_single,
    clebschGordanRightInclusion_def]
  have ht := tensorMap_comp ℂ (UqSl2 q)
    (clebschGordanInclusion (ε := ε) (δ := δ * ζ) hq j)
    (tensorMap ℂ (UqSl2 q) LinearMap.id
      (clebschGordanInclusion (ε := δ) (δ := ζ) hq i))
    (LinearMap.id (R := UqSl2 q) (M := LadderModule q r θ)) LinearMap.id
  simp only [LinearMap.id_comp] at ht
  rw [ht, LinearMap.comp_apply]
  exact (tensorMap_tensorMap_assoc ℂ (UqSl2 q) LinearMap.id
    (clebschGordanInclusion hq i) LinearMap.id
    (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq j) LinearMap.id
      (clebschGordanInclusion hq k x))).symm


end TauCeti.UqSl2
