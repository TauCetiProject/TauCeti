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

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapters VII and XII.
* A. N. Kirillov and N. Yu. Reshetikhin, *Representations of the algebra `U_q(sl(2))`,
  `q`-orthogonal polynomials and invariants of links*, World Scientific, 1989, pp. 285--339
  (for the quantum recoupling pentagon relation, up to basis rescaling).

-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule
variable {q : ℂ} [Fact (q ≠ 0)] {m n p r : ℕ} {ε δ ζ θ : ℤˣ}

/-- The first edge of the three-step path, reassociating the first three factors. -/
def clebschGordanQuadLeftInnerLeftEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadInnerLeft q m n p r ε δ ζ θ :=
  (clebschGordanQuadLeftEquiv hq).trans
    ((tensorCongr ℂ (UqSl2 q)
      (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ) (LadderModule q p ζ))
      (LinearEquiv.refl _ (LadderModule q r θ))).trans
        (clebschGordanQuadInnerLeftEquiv hq).symm)

/-- The middle edge of the three-step path, reassociating the outer factors. -/
def clebschGordanQuadInnerLeftInnerRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadInnerLeft q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadInnerRight q m n p r ε δ ζ θ :=
  (clebschGordanQuadInnerLeftEquiv hq).trans
    ((assoc ℂ (UqSl2 q) (LadderModule q m ε)
      (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
      (LadderModule q r θ)).trans (clebschGordanQuadInnerRightEquiv hq).symm)

/-- The final edge of the three-step path, reassociating the last three factors. -/
def clebschGordanQuadInnerRightRightEquiv (hq : IsGenericQuantumParameter q) :
    ClebschGordanQuadInnerRight q m n p r ε δ ζ θ ≃ₗ[UqSl2 q]
      ClebschGordanQuadRight q m n p r ε δ ζ θ :=
  (clebschGordanQuadInnerRightEquiv hq).trans
    ((tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ (LadderModule q m ε))
      (assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ) (LadderModule q r θ))).trans
        (clebschGordanQuadRightEquiv hq).symm)

/-- The first three-step edge computes the actual reassociation of the first three factors. -/
@[simp] theorem clebschGordanQuadInnerLeftEquiv_leftInnerLeft
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanQuadLeft q m n p r ε δ ζ θ) :
    clebschGordanQuadInnerLeftEquiv hq (clebschGordanQuadLeftInnerLeftEquiv hq x) =
      tensorMap ℂ (UqSl2 q)
        (assoc ℂ (UqSl2 q) (LadderModule q m ε) (LadderModule q n δ)
          (LadderModule q p ζ)).toLinearMap LinearMap.id (clebschGordanQuadLeftEquiv hq x) := by
  simp [clebschGordanQuadLeftInnerLeftEquiv, tensorCongr_apply]

/-- The middle three-step edge computes the actual outer reassociation. -/
@[simp] theorem clebschGordanQuadInnerRightEquiv_innerLeftInnerRight
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanQuadInnerLeft q m n p r ε δ ζ θ) :
    clebschGordanQuadInnerRightEquiv hq (clebschGordanQuadInnerLeftInnerRightEquiv hq x) =
      assoc ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)) (LadderModule q r θ)
        (clebschGordanQuadInnerLeftEquiv hq x) := by
  simp [clebschGordanQuadInnerLeftInnerRightEquiv]

/-- The last three-step edge computes the actual reassociation of the last three factors. -/
@[simp] theorem clebschGordanQuadRightEquiv_innerRightRight
    (hq : IsGenericQuantumParameter q) (x : ClebschGordanQuadInnerRight q m n p r ε δ ζ θ) :
    clebschGordanQuadRightEquiv hq (clebschGordanQuadInnerRightRightEquiv hq x) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        (assoc ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ)
          (LadderModule q r θ)).toLinearMap (clebschGordanQuadInnerRightEquiv hq x) := by
  simp [clebschGordanQuadInnerRightRightEquiv, tensorCongr_apply]

/-- The pentagon commutes on the five complete normalized channel spaces. -/
theorem clebschGordanQuadRecouplingEquiv_pentagon (hq : IsGenericQuantumParameter q) :
    ((clebschGordanQuadLeftInnerLeftEquiv
      (m := m) (n := n) (p := p) (r := r) (ε := ε) (δ := δ) (ζ := ζ) (θ := θ) hq).trans
        (clebschGordanQuadInnerLeftInnerRightEquiv hq)).trans
          (clebschGordanQuadInnerRightRightEquiv hq) =
      (clebschGordanQuadLeftMiddleEquiv hq).trans (clebschGordanQuadMiddleRightEquiv hq) := by
  rw [clebschGordanQuadRecouplingEquiv_factorization]
  apply LinearEquiv.ext
  intro x
  apply (clebschGordanQuadRightEquiv hq).injective
  simp only [clebschGordanQuadLeftInnerLeftEquiv,
    clebschGordanQuadInnerLeftInnerRightEquiv, clebschGordanQuadInnerRightRightEquiv,
    clebschGordanQuadRightEquiv_recoupling,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, tensorCongr_apply]
  rw [assoc_pentagon_apply]
  -- tensorCongr with LinearEquiv.refl evaluates to tensorMap with LinearMap.id.
  rfl

/-- The first three-step edge applies the existing triple recoupling to its inner channel. -/
theorem clebschGordanQuadLeftInnerLeftEquiv_single_apply
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min m n + 1)) (j : Fin (min (m + n - 2 * (i : ℕ)) p + 1))
    (k : Fin (min (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ)) r + 1))
    (a : Fin (min n p + 1)) (b : Fin (min m (n + p - 2 * (a : ℕ)) + 1))
    (c : Fin (min (m + (n + p - 2 * (a : ℕ)) - 2 * (b : ℕ)) r + 1))
    (x : LadderModule q (m + n - 2 * (i : ℕ) + p - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      (((ε * δ) * ζ) * θ)) :
    clebschGordanQuadLeftInnerLeftEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      clebschGordanProjection hq c
        (tensorMap ℂ (UqSl2 q) (recouplingHom hq i j a b) LinearMap.id
          (clebschGordanInclusion hq k x)) := by
  rw [← (clebschGordanQuadInnerLeftEquiv hq).symm_apply_apply
    (clebschGordanQuadLeftInnerLeftEquiv hq (Pi.single i (Pi.single j (Pi.single k x))))]
  rw [clebschGordanQuadInnerLeftEquiv_leftInnerLeft,
    clebschGordanQuadInnerLeftEquiv_symm_apply, clebschGordanQuadLeftEquiv_single,
    clebschGordanQuadLeftInclusion_def, LinearMap.comp_apply, recouplingHom_def]
  apply congrArg (clebschGordanProjection hq c)
  simp only [tensorMap_tensorMap_apply, LinearMap.id_comp]

/-- The final three-step edge applies the existing triple recoupling to its right channel. -/
theorem clebschGordanQuadInnerRightRightEquiv_single_apply
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min (n + p - 2 * (i : ℕ)) r + 1))
    (k : Fin (min m (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) + 1))
    (a : Fin (min p r + 1)) (b : Fin (min n (p + r - 2 * (a : ℕ)) + 1))
    (c : Fin (min m (n + (p + r - 2 * (a : ℕ)) - 2 * (b : ℕ)) + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ) + r - 2 * (j : ℕ)) - 2 * (k : ℕ))
      (ε * ((δ * ζ) * θ))) :
    clebschGordanQuadInnerRightRightEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) a b c =
      clebschGordanProjection hq c
        (tensorMap ℂ (UqSl2 q) LinearMap.id (recouplingHom hq i j a b)
          (clebschGordanInclusion hq k x)) := by
  rw [← (clebschGordanQuadRightEquiv hq).symm_apply_apply
    (clebschGordanQuadInnerRightRightEquiv hq (Pi.single i (Pi.single j (Pi.single k x))))]
  rw [clebschGordanQuadRightEquiv_innerRightRight,
    clebschGordanQuadRightEquiv_symm_apply, clebschGordanQuadInnerRightEquiv_single,
    clebschGordanQuadRightProjection_def, LinearMap.comp_apply,
    clebschGordanRightProjection_def, LinearMap.comp_apply, recouplingHom_def,
    clebschGordanRightProjection_def]
  apply congrArg (clebschGordanProjection hq c)
  simp only [tensorMap_tensorMap_apply, LinearMap.id_comp, LinearMap.comp_assoc]

private theorem innerRight_fixed_channel (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1))
    (g : ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ) :
    clebschGordanQuadInnerRightEquiv hq (Pi.single i g) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq i) LinearMap.id)
        (clebschGordanRightEquiv hq g) := by
  let L : ClebschGordanRight q m (n + p - 2 * (i : ℕ)) r ε (δ * ζ) θ →ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m ε)
        (Tensor ℂ (UqSl2 q)
          (Tensor ℂ (UqSl2 q) (LadderModule q n δ) (LadderModule q p ζ))
          (LadderModule q r θ)) :=
    (clebschGordanQuadInnerRightEquiv hq).toLinearMap.comp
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
        LinearEquiv.coe_toLinearMap, clebschGordanQuadInnerRightEquiv_single,
        clebschGordanRightEquiv_single, clebschGordanLeftInclusion_def]
      simp only [tensorMap_tensorMap_apply, LinearMap.id_comp]
    exact LinearMap.congr_fun hj y
  exact LinearMap.congr_fun h g

/-- The middle edge changes only the outer triple coordinates, preserving the inner channel. -/
theorem clebschGordanQuadInnerLeftInnerRightEquiv_single
    (hq : IsGenericQuantumParameter q)
    (i : Fin (min n p + 1)) (j : Fin (min m (n + p - 2 * (i : ℕ)) + 1))
    (k : Fin (min (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ)) r + 1))
    (x : LadderModule q (m + (n + p - 2 * (i : ℕ)) - 2 * (j : ℕ) + r - 2 * (k : ℕ))
      ((ε * (δ * ζ)) * θ)) :
    clebschGordanQuadInnerLeftInnerRightEquiv hq
      (Pi.single i (Pi.single j (Pi.single k x))) =
      Pi.single i
        (clebschGordanRecouplingEquiv (m := m) (n := n + p - 2 * (i : ℕ)) (p := r)
          (ε := ε) (δ := δ * ζ) (ζ := θ) hq (Pi.single j (Pi.single k x))) := by
  apply (clebschGordanQuadInnerRightEquiv hq).injective
  rw [clebschGordanQuadInnerRightEquiv_innerLeftInnerRight,
    clebschGordanQuadInnerLeftEquiv_single, innerRight_fixed_channel,
    clebschGordanRightEquiv_recoupling, clebschGordanLeftEquiv_single,
    clebschGordanRightInclusion_def]
  simpa only [tensorMap_tensorMap_apply, LinearMap.id_comp] using
    (tensorMap_tensorMap_assoc ℂ (UqSl2 q) LinearMap.id
      (clebschGordanInclusion hq i) LinearMap.id
      (tensorMap ℂ (UqSl2 q) (clebschGordanInclusion hq j) LinearMap.id
        (clebschGordanInclusion hq k x))).symm

end TauCeti.UqSl2
