/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumericalAnalysis.Symplectic.Physics.Classical.Hamiltonian

/-! # Symplectic Basics

Establishes canonical symplectic 2-form bilinearity and polarization on real inner-product phase
spaces Q x.

## Implementation Notes

In 1D phase space any differentiable kick (q, p - h F(q)) is automatically area-preserving.
-/

@[expose] public section

namespace PhysProof.Symplectic

open scoped Matrix

/-- Defines `PhaseSpace` (Phase Space) in Symplectic Basics. -/
abbrev PhaseSpace (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Defines `PreservesSymplecticForm` (Preserves Symplectic Form) in Symplectic Basics. -/
def PreservesSymplecticForm {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (L : (Q × Q) →L[ℝ] (Q × Q)) : Prop :=
  ∀ u v : Q × Q, canonicalSymplecticForm (L u) (L v) = canonicalSymplecticForm u v

/-- Defines `IsSymplecticAt` (Is Symplectic At) in Symplectic Basics. -/
def IsSymplecticAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Φ : Q × Q → Q × Q) (z : Q × Q) : Prop :=
  DifferentiableAt ℝ Φ z ∧ PreservesSymplecticForm (fderiv ℝ Φ z)

/-- Defines `IsSymplecticMap` (Is Symplectic Map) in Symplectic Basics. -/
def IsSymplecticMap {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (Φ : Q × Q → Q × Q) : Prop :=
  ∀ z : Q × Q, IsSymplecticAt Φ z

/-- Defines `IsSymmetricCLM` (Is Symmetric CLM) in Symplectic Basics. -/
def IsSymmetricCLM {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (A : Q →L[ℝ] Q) : Prop :=
  ∀ u v : Q, inner (𝕜 := ℝ) (A u) v = inner (𝕜 := ℝ) u (A v)

/-- Defines `HasSymmetricJacobian` (Has Symmetric Jacobian) in Symplectic Basics. -/
def HasSymmetricJacobian {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (F : Q → Q) : Prop :=
  ∀ x : Q, DifferentiableAt ℝ F x ∧ IsSymmetricCLM (fderiv ℝ F x)

/-- Establishes `canonicalSymplecticForm_skew` (canonical Symplectic Form skew) in Symplectic
Basics. -/
theorem canonicalSymplecticForm_skew {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u v : Q × Q) :
    canonicalSymplecticForm u v = -canonicalSymplecticForm v u := by
  rcases u with ⟨dq₁, dp₁⟩
  rcases v with ⟨dq₂, dp₂⟩
  simp only [canonicalSymplecticForm]
  ring

/-- Establishes `canonicalSymplecticForm_self` (canonical Symplectic Form self) in Symplectic
Basics. -/
theorem canonicalSymplecticForm_self {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u : Q × Q) :
    canonicalSymplecticForm u u = 0 := by
  rcases u with ⟨dq, dp⟩
  simp only [canonicalSymplecticForm, sub_self]

/-- Establishes `canonicalSymplecticForm_add_left` (canonical Symplectic Form add left) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_add_left {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u₁ u₂ v : Q × Q) :
    canonicalSymplecticForm (u₁ + u₂) v =
      canonicalSymplecticForm u₁ v + canonicalSymplecticForm u₂ v := by
  rcases u₁ with ⟨q₁, p₁⟩
  rcases u₂ with ⟨q₂, p₂⟩
  rcases v with ⟨q₃, p₃⟩
  simp only [canonicalSymplecticForm, inner_add_left, inner_add_right]
  ring

/-- Establishes `canonicalSymplecticForm_add_right` (canonical Symplectic Form add right) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_add_right {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u v₁ v₂ : Q × Q) :
    canonicalSymplecticForm u (v₁ + v₂) =
      canonicalSymplecticForm u v₁ + canonicalSymplecticForm u v₂ := by
  rcases u with ⟨q₁, p₁⟩
  rcases v₁ with ⟨q₂, p₂⟩
  rcases v₂ with ⟨q₃, p₃⟩
  simp only [canonicalSymplecticForm, inner_add_left, inner_add_right]
  ring

/-- Establishes `canonicalSymplecticForm_sub_left` (canonical Symplectic Form sub left) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_sub_left {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u₁ u₂ v : Q × Q) :
    canonicalSymplecticForm (u₁ - u₂) v =
      canonicalSymplecticForm u₁ v - canonicalSymplecticForm u₂ v := by
  rcases u₁ with ⟨q₁, p₁⟩
  rcases u₂ with ⟨q₂, p₂⟩
  rcases v with ⟨q₃, p₃⟩
  change inner (𝕜 := ℝ) (p₁ - p₂) q₃ - inner (𝕜 := ℝ) p₃ (q₁ - q₂) =
    (inner (𝕜 := ℝ) p₁ q₃ - inner (𝕜 := ℝ) p₃ q₁) -
      (inner (𝕜 := ℝ) p₂ q₃ - inner (𝕜 := ℝ) p₃ q₂)
  rw [inner_sub_left, inner_sub_right]
  ring

/-- Establishes `canonicalSymplecticForm_sub_right` (canonical Symplectic Form sub right) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_sub_right {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (u v₁ v₂ : Q × Q) :
    canonicalSymplecticForm u (v₁ - v₂) =
      canonicalSymplecticForm u v₁ - canonicalSymplecticForm u v₂ := by
  rcases u with ⟨q₁, p₁⟩
  rcases v₁ with ⟨q₂, p₂⟩
  rcases v₂ with ⟨q₃, p₃⟩
  change inner (𝕜 := ℝ) p₁ (q₂ - q₃) - inner (𝕜 := ℝ) (p₂ - p₃) q₁ =
    (inner (𝕜 := ℝ) p₁ q₂ - inner (𝕜 := ℝ) p₂ q₁) -
      (inner (𝕜 := ℝ) p₁ q₃ - inner (𝕜 := ℝ) p₃ q₁)
  rw [inner_sub_left, inner_sub_right]
  ring

/-- Establishes `canonicalSymplecticForm_smul_left` (canonical Symplectic Form smul left) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_smul_left {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (c : ℝ) (u v : Q × Q) :
    canonicalSymplecticForm (c • u) v = c * canonicalSymplecticForm u v := by
  rcases u with ⟨q₁, p₁⟩
  rcases v with ⟨q₂, p₂⟩
  change inner (𝕜 := ℝ) (c • p₁) q₂ - inner (𝕜 := ℝ) p₂ (c • q₁) =
    c * (inner (𝕜 := ℝ) p₁ q₂ - inner (𝕜 := ℝ) p₂ q₁)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Establishes `canonicalSymplecticForm_smul_right` (canonical Symplectic Form smul right) in
Symplectic Basics. -/
theorem canonicalSymplecticForm_smul_right {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (c : ℝ) (u v : Q × Q) :
    canonicalSymplecticForm u (c • v) = c * canonicalSymplecticForm u v := by
  rcases u with ⟨q₁, p₁⟩
  rcases v with ⟨q₂, p₂⟩
  change inner (𝕜 := ℝ) p₁ (c • q₂) - inner (𝕜 := ℝ) (c • p₂) q₁ =
    c * (inner (𝕜 := ℝ) p₁ q₂ - inner (𝕜 := ℝ) p₂ q₁)
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Establishes `canonicalSymplecticForm_polarization` (canonical Symplectic Form polarization)
in Symplectic Basics. -/
theorem canonicalSymplecticForm_polarization {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (a b c d : Q × Q) :
    2 * (canonicalSymplecticForm a c - canonicalSymplecticForm b d) =
      canonicalSymplecticForm (a - b) (c + d) + canonicalSymplecticForm (a + b) (c - d) := by
  rw [canonicalSymplecticForm_sub_left, canonicalSymplecticForm_add_right,
    canonicalSymplecticForm_add_right, canonicalSymplecticForm_add_left,
    canonicalSymplecticForm_sub_right, canonicalSymplecticForm_sub_right]
  ring

/-- Establishes `preservesSymplecticForm_id` (preserves Symplectic Form id) in Symplectic Basics. -/
theorem preservesSymplecticForm_id {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :
    PreservesSymplecticForm (ContinuousLinearMap.id ℝ (Q × Q)) :=
  fun _ _ => rfl

/-- Establishes `preservesSymplecticForm_comp` (preserves Symplectic Form comp) in Symplectic
Basics. -/
theorem preservesSymplecticForm_comp {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {L₁ L₂ : (Q × Q) →L[ℝ] (Q × Q)}
    (h₁ : PreservesSymplecticForm L₁) (h₂ : PreservesSymplecticForm L₂) :
    PreservesSymplecticForm (L₁.comp L₂) := by
  intro u v
  simp only [ContinuousLinearMap.comp_apply]
  rw [h₁ (L₂ u) (L₂ v), h₂ u v]

/-- Establishes `isSymplecticAt_of_hasFDerivAt` (is Symplectic At of has FDeriv At) in
Symplectic Basics. -/
theorem isSymplecticAt_of_hasFDerivAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Φ : Q × Q → Q × Q} {D : (Q × Q) →L[ℝ] (Q × Q)}
    {z : Q × Q} (hderiv : HasFDerivAt Φ D z) (hpres : PreservesSymplecticForm D) :
    IsSymplecticAt Φ z :=
  ⟨hderiv.differentiableAt, by rwa [hderiv.fderiv]⟩

/-- Establishes `isSymplecticMap_id` (is Symplectic Map id) in Symplectic Basics. -/
theorem isSymplecticMap_id {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :
    IsSymplecticMap (id : Q × Q → Q × Q) := by
  intro z
  exact isSymplecticAt_of_hasFDerivAt (hasFDerivAt_id z) preservesSymplecticForm_id

/-- Establishes `isSymplecticMap_comp` (is Symplectic Map comp) in Symplectic Basics. -/
theorem isSymplecticMap_comp {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Φ Ψ : Q × Q → Q × Q}
    (hΦ : IsSymplecticMap Φ) (hΨ : IsSymplecticMap Ψ) :
    IsSymplecticMap (Φ ∘ Ψ) := by
  intro z
  obtain ⟨hΨ_diff, hΨ_symp⟩ := hΨ z
  obtain ⟨hΦ_diff, hΦ_symp⟩ := hΦ (Ψ z)
  refine ⟨hΦ_diff.comp z hΨ_diff, ?_⟩
  rw [fderiv_comp z hΦ_diff hΨ_diff]
  exact preservesSymplecticForm_comp hΦ_symp hΨ_symp

/-- Establishes `isSymplecticMap_iterate` (is Symplectic Map iterate) in Symplectic Basics. -/
theorem isSymplecticMap_iterate {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] {Φ : Q × Q → Q × Q}
    (hΦ : IsSymplecticMap Φ) :
    ∀ k : ℕ, IsSymplecticMap (Φ^[k])
  | 0 => isSymplecticMap_id
  | k + 1 => by
      rw [Function.iterate_succ']
      exact isSymplecticMap_comp hΦ (isSymplecticMap_iterate hΦ k)

/-- Defines `rieszGrad` (riesz Grad) in Symplectic Basics. -/
noncomputable def rieszGrad {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (V : Q → ℝ) (q : Q) : Q :=
  (InnerProductSpace.toDual ℝ Q).symm (fderiv ℝ V q)

/-- Establishes `rieszGrad_inner` (riesz Grad inner) in Symplectic Basics. -/
theorem rieszGrad_inner {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (V : Q → ℝ) (q v : Q) :
    inner (𝕜 := ℝ) (rieszGrad V q) v = fderiv ℝ V q v := by
  unfold rieszGrad
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
  simp [LinearIsometryEquiv.apply_symm_apply]

/-- Establishes `hasSymmetricJacobian_rieszGrad` (has Symmetric Jacobian riesz Grad) in
Symplectic Basics. -/
theorem hasSymmetricJacobian_rieszGrad {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (V : Q → ℝ) (hV : ContDiff ℝ 2 V) :
    HasSymmetricJacobian (rieszGrad V) := by
  intro x
  set τ : (Q →L[ℝ] ℝ) →L[ℝ] Q :=
    (InnerProductSpace.toDual ℝ Q).symm.toLinearIsometry.toContinuousLinearMap
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hcomp : HasFDerivAt (rieszGrad V) (τ.comp (fderiv ℝ (fderiv ℝ V) x)) x :=
    τ.hasFDerivAt.comp x hf_diff.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  intro u v
  have hτ_inner : ∀ (L : Q →L[ℝ] ℝ) (w : Q), inner (𝕜 := ℝ) (τ L) w = L w := by
    intro L w
    change inner (𝕜 := ℝ) ((InnerProductSpace.toDual ℝ Q).symm L) w = L w
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    simp
  have h1 : inner (𝕜 := ℝ) ((τ.comp (fderiv ℝ (fderiv ℝ V) x)) u) v =
      fderiv ℝ (fderiv ℝ V) x u v := hτ_inner _ v
  have h2 : inner (𝕜 := ℝ) u ((τ.comp (fderiv ℝ (fderiv ℝ V) x)) v) =
      fderiv ℝ (fderiv ℝ V) x v u := by
    rw [real_inner_comm]
    exact hτ_inner _ u
  rw [h1, h2]
  exact (hV.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

/-- Establishes `hasSymmetricJacobian_const_smul` (has Symmetric Jacobian const smul) in
Symplectic Basics. -/
theorem hasSymmetricJacobian_const_smul {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (c : ℝ) :
    HasSymmetricJacobian (fun x : Q => c • x) := by
  intro x
  have hd : HasFDerivAt (fun x : Q => c • x) (c • ContinuousLinearMap.id ℝ Q) x :=
    (hasFDerivAt_id x).const_smul c
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  intro u v
  simp [real_inner_smul_left, real_inner_smul_right]

/-- Establishes `hasSymmetricJacobian_id` (has Symmetric Jacobian id) in Symplectic Basics. -/
theorem hasSymmetricJacobian_id {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] :
    HasSymmetricJacobian (id : Q → Q) := by
  intro x
  refine ⟨(hasFDerivAt_id x).differentiableAt, ?_⟩
  rw [(hasFDerivAt_id x).fderiv]
  intro u v
  rfl

/-- Defines `driftMap` (drift Map) in Symplectic Basics. -/
def driftMap {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad : Q → Q) : Q × Q → Q × Q :=
  fun z => (z.1 + h • Tgrad z.2, z.2)

/-- Defines `kickMap` (kick Map) in Symplectic Basics. -/
def kickMap {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Vgrad : Q → Q) : Q × Q → Q × Q :=
  fun z => (z.1, z.2 - h • Vgrad z.1)

/-- Establishes `driftMap_isSymplectic` (drift Map is Symplectic) in Symplectic Basics. -/
theorem driftMap_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) :
    IsSymplecticMap (driftMap h Tgrad) := by
  intro ⟨q, p⟩
  obtain ⟨hT_diff, hT_symm⟩ := hT p
  set A : Q →L[ℝ] Q := fderiv ℝ Tgrad p
  have h1 : HasFDerivAt (fun z : Q × Q => z.1 + h • Tgrad z.2)
      (ContinuousLinearMap.fst ℝ Q Q +
        h • (A.comp (ContinuousLinearMap.snd ℝ Q Q))) (q, p) := by
    have hfst : HasFDerivAt (fun z : Q × Q => z.1) (ContinuousLinearMap.fst ℝ Q Q) (q, p) :=
      hasFDerivAt_fst
    have hcomp : HasFDerivAt (fun z : Q × Q => Tgrad z.2)
        (A.comp (ContinuousLinearMap.snd ℝ Q Q)) (q, p) :=
      hT_diff.hasFDerivAt.comp (q, p) hasFDerivAt_snd
    exact hfst.add (hcomp.const_smul h)
  have hd : HasFDerivAt (driftMap h Tgrad)
      ((ContinuousLinearMap.fst ℝ Q Q +
        h • (A.comp (ContinuousLinearMap.snd ℝ Q Q))).prod
        (ContinuousLinearMap.snd ℝ Q Q)) (q, p) :=
    h1.prodMk hasFDerivAt_snd
  refine isSymplecticAt_of_hasFDerivAt hd ?_
  rintro ⟨dq₁, dp₁⟩ ⟨dq₂, dp₂⟩
  change inner (𝕜 := ℝ) dp₁ (dq₂ + h • A dp₂) - inner (𝕜 := ℝ) dp₂ (dq₁ + h • A dp₁) =
    inner (𝕜 := ℝ) dp₁ dq₂ - inner (𝕜 := ℝ) dp₂ dq₁
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsym : inner (𝕜 := ℝ) dp₂ (A dp₁) = inner (𝕜 := ℝ) dp₁ (A dp₂) := by
    rw [real_inner_comm, hT_symm dp₁ dp₂]
  rw [hsym]
  ring

/-- Establishes `kickMap_isSymplectic` (kick Map is Symplectic) in Symplectic Basics. -/
theorem kickMap_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Vgrad : Q → Q}
    (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (kickMap h Vgrad) := by
  intro ⟨q, p⟩
  obtain ⟨hV_diff, hV_symm⟩ := hV q
  set B : Q →L[ℝ] Q := fderiv ℝ Vgrad q
  have h2 : HasFDerivAt (fun z : Q × Q => z.2 - h • Vgrad z.1)
      (ContinuousLinearMap.snd ℝ Q Q -
        h • (B.comp (ContinuousLinearMap.fst ℝ Q Q))) (q, p) := by
    have hsnd : HasFDerivAt (fun z : Q × Q => z.2) (ContinuousLinearMap.snd ℝ Q Q) (q, p) :=
      hasFDerivAt_snd
    have hcomp : HasFDerivAt (fun z : Q × Q => Vgrad z.1)
        (B.comp (ContinuousLinearMap.fst ℝ Q Q)) (q, p) :=
      hV_diff.hasFDerivAt.comp (q, p) hasFDerivAt_fst
    exact hsnd.sub (hcomp.const_smul h)
  have hd : HasFDerivAt (kickMap h Vgrad)
      ((ContinuousLinearMap.fst ℝ Q Q).prod
        (ContinuousLinearMap.snd ℝ Q Q -
          h • (B.comp (ContinuousLinearMap.fst ℝ Q Q)))) (q, p) :=
    hasFDerivAt_fst.prodMk h2
  refine isSymplecticAt_of_hasFDerivAt hd ?_
  rintro ⟨dq₁, dp₁⟩ ⟨dq₂, dp₂⟩
  change inner (𝕜 := ℝ) (dp₁ - h • B dq₁) dq₂ - inner (𝕜 := ℝ) (dp₂ - h • B dq₂) dq₁ =
    inner (𝕜 := ℝ) dp₁ dq₂ - inner (𝕜 := ℝ) dp₂ dq₁
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hsym : inner (𝕜 := ℝ) (B dq₁) dq₂ = inner (𝕜 := ℝ) (B dq₂) dq₁ := by
    rw [hV_symm dq₁ dq₂, real_inner_comm]
  rw [hsym]
  ring

/-- Defines `canonicalJ` (canonical J) in Symplectic Basics. -/
def canonicalJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Defines `IsSymplecticMatrix` (Is Symplectic Matrix) in Symplectic Basics. -/
def IsSymplecticMatrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * canonicalJ n * M = canonicalJ n

/-- Establishes `canonicalJ_transpose` (canonical J transpose) in Symplectic Basics. -/
theorem canonicalJ_transpose (n : ℕ) : (canonicalJ n)ᵀ = -canonicalJ n := by
  simp [canonicalJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Establishes `canonicalJ_sq` (canonical J sq) in Symplectic Basics. -/
theorem canonicalJ_sq (n : ℕ) : canonicalJ n * canonicalJ n = -1 := by
  rw [canonicalJ, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Establishes `isSymplecticMatrix_one` (is Symplectic Matrix one) in Symplectic Basics. -/
theorem isSymplecticMatrix_one (n : ℕ) :
    IsSymplecticMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  simp [IsSymplecticMatrix]

/-- Establishes `isSymplecticMatrix_mul` (is Symplectic Matrix mul) in Symplectic Basics. -/
theorem isSymplecticMatrix_mul {n : ℕ}
    {A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsSymplecticMatrix A) (hB : IsSymplecticMatrix B) :
    IsSymplecticMatrix (A * B) := by
  unfold IsSymplecticMatrix at *
  calc (A * B)ᵀ * canonicalJ n * (A * B)
      = Bᵀ * (Aᵀ * canonicalJ n * A) * B := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Bᵀ * canonicalJ n * B := by rw [hA]
    _ = canonicalJ n := hB

/-- Establishes `canonicalJ_det_sq` (canonical J det sq) in Symplectic Basics. -/
theorem canonicalJ_det_sq (n : ℕ) : (canonicalJ n).det ^ 2 = 1 := by
  have hsq :
      (canonicalJ n * canonicalJ n).det =
        (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det :=
    congrArg Matrix.det (canonicalJ_sq n)
  rw [Matrix.det_mul, ← sq, Matrix.det_neg, Matrix.det_one, mul_one] at hsq
  rw [hsq]
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    simp [Fintype.card_sum, two_mul]
  rw [hcard, pow_mul]
  norm_num

/-- Establishes `isSymplecticMatrix_det_sq_eq_one` (is Symplectic Matrix det sq eq one) in
Symplectic Basics. -/
theorem isSymplecticMatrix_det_sq_eq_one {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : IsSymplecticMatrix M) :
    M.det ^ 2 = 1 := by
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hJne : (canonicalJ n).det ≠ 0 := by
    intro h0
    have h1 := canonicalJ_det_sq n
    rw [h0] at h1
    norm_num at h1
  have hmul : M.det ^ 2 * (canonicalJ n).det = 1 * (canonicalJ n).det := by
    linarith
  exact mul_right_cancel₀ hJne hmul

/-- Defines `phaseToSum` (phase To Sum) in Symplectic Basics. -/
def phaseToSum {n : ℕ} (z : PhaseSpace n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => z.1.ofLp i) (fun i => z.2.ofLp i)

/-- Defines `sumToPhase` (sum To Phase) in Symplectic Basics. -/
def sumToPhase {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) : PhaseSpace n :=
  (WithLp.toLp 2 (fun i => v (Sum.inl i)), WithLp.toLp 2 (fun i => v (Sum.inr i)))

/-- Establishes `sumToPhase_phaseToSum` (sum To Phase phase To Sum) in Symplectic Basics. -/
theorem sumToPhase_phaseToSum {n : ℕ} (z : PhaseSpace n) :
    sumToPhase (phaseToSum z) = z := by
  rcases z with ⟨q, p⟩
  ext i <;> rfl

/-- Establishes `phaseToSum_sumToPhase` (phase To Sum sum To Phase) in Symplectic Basics. -/
theorem phaseToSum_sumToPhase {n : ℕ} (v : Fin n ⊕ Fin n → ℝ) :
    phaseToSum (sumToPhase v) = v := by
  funext x
  cases x <;> rfl

/-- Establishes `canonicalSymplecticForm_eq_dotProduct_canonicalJ` (canonical Symplectic Form eq
dot Product canonical J) in Symplectic Basics. -/
theorem canonicalSymplecticForm_eq_dotProduct_canonicalJ {n : ℕ} (u v : PhaseSpace n) :
    canonicalSymplecticForm u v =
      dotProduct (phaseToSum u) (canonicalJ n *ᵥ phaseToSum v) := by
  rcases u with ⟨q₁, p₁⟩
  rcases v with ⟨q₂, p₂⟩
  simp only [canonicalSymplecticForm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    phaseToSum, canonicalJ, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.neg_mulVec,
    Matrix.one_mulVec, zero_add, add_zero, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have h1 : ∑ x : Fin n, p₁.ofLp x * q₂.ofLp x = ∑ x : Fin n, q₂.ofLp x * p₁.ofLp x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  have h2 : ∑ x : Fin n, q₁.ofLp x * p₂.ofLp x = ∑ x : Fin n, p₂.ofLp x * q₁.ofLp x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  linarith [h1, h2]

/-- Defines `matrixToPhaseCLM` (matrix To Phase CLM) in Symplectic Basics. -/
noncomputable def matrixToPhaseCLM {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    PhaseSpace n →L[ℝ] PhaseSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => sumToPhase (M *ᵥ phaseToSum z)
      map_add' := fun x y => by
        have hadd : phaseToSum (x + y) = phaseToSum x + phaseToSum y := by
          funext s; cases s <;> rfl
        rw [hadd, Matrix.mulVec_add]
        ext i <;> rfl
      map_smul' := fun c x => by
        have hsmul : phaseToSum (c • x) = c • phaseToSum x := by
          funext s; cases s <;> rfl
        rw [hsmul, Matrix.mulVec_smul]
        ext i <;> rfl }

/-- Establishes `preservesSymplecticForm_matrixToPhaseCLM_iff` (preserves Symplectic Form matrix
To Phase CLM iff) in Symplectic Basics. -/
theorem preservesSymplecticForm_matrixToPhaseCLM_iff {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    PreservesSymplecticForm (matrixToPhaseCLM M) ↔ IsSymplecticMatrix M := by
  have hquad : ∀ u v : Fin n ⊕ Fin n → ℝ,
      dotProduct (M *ᵥ u) (canonicalJ n *ᵥ (M *ᵥ v)) =
        dotProduct u ((Mᵀ * canonicalJ n * M) *ᵥ v) := by
    intro u v
    calc dotProduct (M *ᵥ u) (canonicalJ n *ᵥ (M *ᵥ v))
        = dotProduct (u ᵥ* Mᵀ) (canonicalJ n *ᵥ (M *ᵥ v)) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct u (Mᵀ *ᵥ (canonicalJ n *ᵥ (M *ᵥ v))) :=
            (Matrix.dotProduct_mulVec u Mᵀ _).symm
      _ = dotProduct u ((Mᵀ * canonicalJ n * M) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hpres
    ext i j
    have h := hpres (sumToPhase (Pi.single i 1)) (sumToPhase (Pi.single j 1))
    rw [canonicalSymplecticForm_eq_dotProduct_canonicalJ,
      canonicalSymplecticForm_eq_dotProduct_canonicalJ] at h
    change dotProduct (phaseToSum (sumToPhase (M *ᵥ phaseToSum (sumToPhase (Pi.single i 1)))))
        (canonicalJ n *ᵥ phaseToSum (sumToPhase (M *ᵥ phaseToSum (sumToPhase (Pi.single j 1))))) =
      dotProduct (phaseToSum (sumToPhase (Pi.single i 1)))
        (canonicalJ n *ᵥ phaseToSum (sumToPhase (Pi.single j 1))) at h
    rw [phaseToSum_sumToPhase, phaseToSum_sumToPhase,
      phaseToSum_sumToPhase, phaseToSum_sumToPhase, hquad] at h
    simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using h
  · intro hM u v
    rw [canonicalSymplecticForm_eq_dotProduct_canonicalJ,
      canonicalSymplecticForm_eq_dotProduct_canonicalJ]
    change dotProduct (phaseToSum (sumToPhase (M *ᵥ phaseToSum u)))
        (canonicalJ n *ᵥ phaseToSum (sumToPhase (M *ᵥ phaseToSum v))) =
      dotProduct (phaseToSum u) (canonicalJ n *ᵥ phaseToSum v)
    rw [phaseToSum_sumToPhase, phaseToSum_sumToPhase, hquad, hM]

end PhysProof.Symplectic

namespace PhysProof.Symplectic
end PhysProof.Symplectic

end
