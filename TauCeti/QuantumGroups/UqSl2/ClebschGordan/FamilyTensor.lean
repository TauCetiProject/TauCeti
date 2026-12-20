/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Basic
public import TauCeti.Algebra.Bialgebra.Module.Pi
public import TauCeti.QuantumGroups.UqSl2.ClebschGordan.Projection

/-!
# Tensoring a finite family of signed ladder channels

Any finite two-index ladder decomposition can be extended by one signed ladder factor.
The binary Clebsch–Gordan decomposition and the finite Pi tensor comparisons give the
complete channel equivalence, independently of the bracketing used to construct the family.
-/

public noncomputable section
namespace TauCeti.UqSl2
open BialgebraModule LadderModule

variable {q : ℂ} [Fact (q ≠ 0)] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [Module (UqSl2 q) X]
  [IsScalarTower ℂ (UqSl2 q) X]

/-- Appending a signed ladder factor extends any finite family channel equivalence. -/
def clebschGordanFamilyTensorRightEquiv (d : ∀ i, κ i → ℕ) (σ θ : ℤˣ) (r : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q) :
    (∀ i j, ∀ k : Fin (min (d i j) r + 1),
      LadderModule q (d i j + r - 2 * (k : ℕ)) (σ * θ)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) X (LadderModule q r θ) :=
  (LinearEquiv.piCongrRight fun i =>
    (LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      (piLeft ℂ (UqSl2 q) (fun j => LadderModule q (d i j) σ)
        (LadderModule q r θ)).symm).trans
    ((piLeft ℂ (UqSl2 q) (fun i => ∀ j, LadderModule q (d i j) σ)
      (LadderModule q r θ)).symm.trans
        (tensorCongr ℂ (UqSl2 q) e (LinearEquiv.refl _ _)))

/-- Prepending a signed ladder factor extends any finite family channel equivalence. -/
def clebschGordanFamilyTensorLeftEquiv (d : ∀ i, κ i → ℕ) (θ σ : ℤˣ) (m : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q) :
    (∀ i j, ∀ k : Fin (min m (d i j) + 1),
      LadderModule q (m + d i j - 2 * (k : ℕ)) (θ * σ)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q m θ) X :=
  (LinearEquiv.piCongrRight fun _ =>
    LinearEquiv.piCongrRight fun _ => clebschGordanEquiv hq).trans
      ((LinearEquiv.piCongrRight fun i =>
        (piRight ℂ (UqSl2 q) (fun j => LadderModule q (d i j) σ)
          (LadderModule q m θ)).symm).trans
            ((piRight ℂ (UqSl2 q) (fun i => ∀ j, LadderModule q (d i j) σ)
              (LadderModule q m θ)).symm.trans
                (tensorCongr ℂ (UqSl2 q) (LinearEquiv.refl _ _) e)))

/-- One extended family channel is its binary inclusion followed by the family inclusion. -/
@[simp] theorem clebschGordanFamilyTensorRightEquiv_single
    (d : ∀ i, κ i → ℕ) (σ θ : ℤˣ) (r : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q) (i : ι) (j : κ i)
    (k : Fin (min (d i j) r + 1))
    (x : LadderModule q (d i j + r - 2 * (k : ℕ)) (σ * θ)) :
    clebschGordanFamilyTensorRightEquiv d σ θ r e hq
        (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q)
        ((e.toLinearMap.comp (LinearMap.single (UqSl2 q)
          (fun i => ∀ j, LadderModule q (d i j) σ) i)).comp
            (LinearMap.single (UqSl2 q) (fun j => LadderModule q (d i j) σ) j))
        LinearMap.id (clebschGordanInclusion hq k x) := by
  have hc : (LinearEquiv.piCongrRight fun b =>
      clebschGordanEquiv (m := d i b) (n := r) (ε := σ) (δ := θ) hq)
      (Pi.single j (Pi.single k x)) = Pi.single j (clebschGordanInclusion hq k x) := by
    funext b
    by_cases hb : b = j
    · subst b; simp [LinearEquiv.piCongrRight_apply, clebschGordanEquiv_single]
    · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne hb]
  have hp : (LinearEquiv.piCongrRight fun a =>
      (LinearEquiv.piCongrRight fun b =>
        clebschGordanEquiv (m := d a b) (n := r) (ε := σ) (δ := θ) hq).trans
          (piLeft ℂ (UqSl2 q) (fun b => LadderModule q (d a b) σ)
            (LadderModule q r θ)).symm)
      (Pi.single i (Pi.single j (Pi.single k x))) = Pi.single i
        ((piLeft ℂ (UqSl2 q) (fun b => LadderModule q (d i b) σ)
          (LadderModule q r θ)).symm (Pi.single j (clebschGordanInclusion hq k x))) := by
    funext a
    by_cases ha : a = i
    · subst a; simp [LinearEquiv.piCongrRight_apply, LinearEquiv.trans_apply, hc]
    · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne ha]
  simp only [clebschGordanFamilyTensorRightEquiv, LinearEquiv.trans_apply]
  rw [hp, piLeft_symm_single, piLeft_symm_single, tensorCongr_apply]
  simp only [tensorMap_tensorMap_apply, LinearEquiv.refl_toLinearMap,
    LinearMap.comp_id, LinearMap.comp_assoc]

/-- Inverse family coordinates apply its inverse projection, then the binary projection. -/
@[simp] theorem clebschGordanFamilyTensorRightEquiv_symm_apply
    (d : ∀ i, κ i → ℕ) (σ θ : ℤˣ) (r : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q) (x : Tensor ℂ (UqSl2 q) X (LadderModule q r θ))
    (i : ι) (j : κ i) (k : Fin (min (d i j) r + 1)) :
    (clebschGordanFamilyTensorRightEquiv d σ θ r e hq).symm x i j k =
      clebschGordanProjection hq k
        (tensorMap ℂ (UqSl2 q)
          ((LinearMap.proj j).comp ((LinearMap.proj i).comp e.symm.toLinearMap))
          LinearMap.id x) := by
  simp only [clebschGordanFamilyTensorRightEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
    LinearEquiv.symm_symm, LinearEquiv.refl_symm, tensorCongr_symm, tensorCongr_apply,
    piLeft_apply, clebschGordanProjection_apply, tensorMap_tensorMap_apply,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id]


/-- A single left-family channel is its binary inclusion followed by the family inclusion. -/
@[simp] theorem clebschGordanFamilyTensorLeftEquiv_single (d : ∀ i, κ i → ℕ) (θ σ : ℤˣ) (m : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q) (i : ι) (j : κ i) (k : Fin (min m (d i j) + 1))
    (x : LadderModule q (m + d i j - 2 * (k : ℕ)) (θ * σ)) :
    clebschGordanFamilyTensorLeftEquiv d θ σ m e hq
        (Pi.single i (Pi.single j (Pi.single k x))) =
      tensorMap ℂ (UqSl2 q) LinearMap.id
        ((e.toLinearMap.comp (LinearMap.single _ (fun a => ∀ b, LadderModule q (d a b) σ) i)).comp
          (LinearMap.single _ (fun b => LadderModule q (d i b) σ) j))
        (clebschGordanInclusion (ε := θ) (δ := σ) hq k x) := by
  have hc : (LinearEquiv.piCongrRight fun a =>
      LinearEquiv.piCongrRight fun b =>
        clebschGordanEquiv (m := m) (n := d a b) (ε := θ) (δ := σ) hq)
      (Pi.single i (Pi.single j (Pi.single k x))) =
      Pi.single i (Pi.single j (clebschGordanInclusion (ε := θ) (δ := σ) hq k x)) := by
    funext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b; simp [LinearEquiv.piCongrRight_apply, clebschGordanEquiv_single]
      · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne hb]
    · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne ha]
  have hp (z : Tensor ℂ (UqSl2 q) (LadderModule q m θ) (LadderModule q (d i j) σ)) :
      (LinearEquiv.piCongrRight fun a =>
        (piRight ℂ (UqSl2 q) (fun b => LadderModule q (d a b) σ)
          (LadderModule q m θ)).symm) (Pi.single i (Pi.single j z)) =
        Pi.single i (tensorMap ℂ (UqSl2 q) LinearMap.id (LinearMap.single _ _ j) z) := by
    funext a
    by_cases ha : a = i
    · subst a; simp [LinearEquiv.piCongrRight_apply, piRight_symm_single]
    · simp [LinearEquiv.piCongrRight_apply, Pi.single_eq_of_ne ha]
  simp only [clebschGordanFamilyTensorLeftEquiv, LinearEquiv.trans_apply]
  rw [hc, hp, piRight_symm_single, tensorCongr_apply]
  simp only [tensorMap_tensorMap_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
  -- The remaining equality is associativity of component linear-map composition.
  rfl

/-- The inverse left-family equivalence projects the family, then the binary channel. -/
@[simp] theorem clebschGordanFamilyTensorLeftEquiv_symm_apply (d : ∀ i, κ i → ℕ) (θ σ : ℤˣ) (m : ℕ)
    (e : (∀ i j, LadderModule q (d i j) σ) ≃ₗ[UqSl2 q] X)
    (hq : IsGenericQuantumParameter q)
    (x : Tensor ℂ (UqSl2 q) (LadderModule q m θ) X)
    (i : ι) (j : κ i) (k : Fin (min m (d i j) + 1)) :
    (clebschGordanFamilyTensorLeftEquiv d θ σ m e hq).symm x i j k =
      clebschGordanProjection (ε := θ) (δ := σ) hq k
        (tensorMap ℂ (UqSl2 q) LinearMap.id
          ((LinearMap.proj j).comp ((LinearMap.proj i).comp e.symm.toLinearMap)) x) := by
  simp only [clebschGordanFamilyTensorLeftEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
    LinearEquiv.symm_symm, LinearEquiv.refl_symm,
    tensorCongr_symm, tensorCongr_apply, piRight_apply,
    clebschGordanProjection_apply, tensorMap_tensorMap_apply,
    LinearEquiv.refl_toLinearMap, LinearMap.id_comp]


end TauCeti.UqSl2
