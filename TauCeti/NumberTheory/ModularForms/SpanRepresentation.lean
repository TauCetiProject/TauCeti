/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The representation on a slash-stable span

Let `F = (f_i)` be a finite family of functions on the upper half-plane. A matrix `A` is a
*slash matrix* of `F` for `γ ∈ SL(2, ℤ)` in weight `k` when `f_i ∣[k] γ = ∑ₗ A i l • f_l` for
all `i`. When the family is linearly independent, these matrices define a representation of the
group of those `γ` whose slash preserves the span of `F`. That group need not be all of
`SL(2, ℤ)`.

* The slash action is a right action, `f ∣[k] (γ * δ) = (f ∣[k] γ) ∣[k] δ`. A slash matrix of
  `γ * δ` is therefore the product `A * B` in this order, with `A` for `γ` and `B` for `δ`
  (`IsSlashMatrix.mul`). The identity has slash matrix `1`.
* For a linearly independent family the slash matrix is unique (`IsSlashMatrix.unique`) and
  invertible (`IsSlashMatrix.isUnit`), and `A⁻¹` is a slash matrix of `γ⁻¹`
  (`IsSlashMatrix.inv`).
* So the elements with a slash matrix form a subgroup `slashStabilizer k hF` of `SL(2, ℤ)`, and
  `slashRep k hF : slashStabilizer k hF →* Matrix ι ι ℂ` is a monoid homomorphism with
  invertible values.
* Under a constant change of basis `g_i = ∑ⱼ P i j • f_j` with `P` invertible, slash matrices
  are conjugated: `A` becomes `P * A * P⁻¹` (`IsSlashMatrix.conj`). In particular the stabilizer
  does not depend on the basis (`slashStabilizer_sum_smul`), and the representation changes by
  conjugation (`slashRep_sum_smul`).

Nothing here requires the family to solve an equation. Applied to a basis of the holomorphic
solutions of a modular differential equation, these statements describe the action of the
subgroup that actually preserves the solution space, and only of that subgroup.
-/

public noncomputable section

open Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace TauCeti

variable {ι : Type*} [Fintype ι] {k : ℤ} {F : ι → ℍ → ℂ}

/-- The weight-`k` slash of a constant linear combination. -/
theorem sum_smul_slash (c : ι → ℂ) (f : ι → ℍ → ℂ) (γ : SL(2, ℤ)) :
    (∑ j, c j • f j) ∣[k] γ = ∑ j, c j • f j ∣[k] γ := by
  rw [SlashAction.sum_slash]
  exact Finset.sum_congr rfl fun j _ ↦ ModularForm.SL_smul_slash _ _ _ _

/-- The weight-`k` slash by `γ` is injective. -/
theorem slash_injective (γ : SL(2, ℤ)) : Function.Injective fun f : ℍ → ℂ ↦ f ∣[k] γ := by
  intro f g h
  have h' := congrArg (fun f : ℍ → ℂ ↦ f ∣[k] γ⁻¹) h
  simpa [← SlashAction.slash_mul] using h'

/-- `A` is a weight-`k` slash matrix of the family `F` for `γ`: `F i ∣[k] γ = ∑ₗ A i l • F l`. -/
def IsSlashMatrix (k : ℤ) (F : ι → ℍ → ℂ) (γ : SL(2, ℤ)) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i, F i ∣[k] γ = ∑ l, A i l • F l

theorem isSlashMatrix_iff {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ} :
    IsSlashMatrix k F γ A ↔ ∀ i, F i ∣[k] γ = ∑ l, A i l • F l :=
  Iff.rfl

/-- **Composition order.** Since the slash action is a right action, if `A` is a slash matrix
for `γ` and `B` one for `δ`, then `A * B` is a slash matrix for `γ * δ`. -/
theorem IsSlashMatrix.mul {γ δ : SL(2, ℤ)} {A B : Matrix ι ι ℂ} (hA : IsSlashMatrix k F γ A)
    (hB : IsSlashMatrix k F δ B) : IsSlashMatrix k F (γ * δ) (A * B) := fun i ↦ by
  rw [SlashAction.slash_mul, hA i, sum_smul_slash, Matrix.sum_mul_apply_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hB l]

/-- A slash matrix of a linearly independent family is unique. -/
theorem IsSlashMatrix.unique (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)} {A B : Matrix ι ι ℂ}
    (hA : IsSlashMatrix k F γ A) (hB : IsSlashMatrix k F γ B) : A = B := by
  ext i l
  have h := Fintype.linearIndependent_iff.mp hF (fun l ↦ A i l - B i l) (by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← hA i, ← hB i, sub_self])
  exact sub_eq_zero.mp (h l)

variable [DecidableEq ι]

/-- The identity has slash matrix `1`. -/
theorem isSlashMatrix_one : IsSlashMatrix k F 1 1 := fun i ↦ by
  simp [Matrix.one_apply]

/-- A slash matrix of a linearly independent family is invertible. -/
theorem IsSlashMatrix.isUnit (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hA : IsSlashMatrix k F γ A) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc, hcA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hsum : (∑ i, c i • F i) ∣[k] γ = 0 := by
    rw [sum_smul_slash]
    conv_lhs => enter [2, i]; rw [hA i]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_smul]
    have := congrFun hcA l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have h0 : ∑ i, c i • F i = 0 :=
    slash_injective (k := k) γ (by beta_reduce; rw [hsum, SlashAction.zero_slash])
  exact hc (funext (Fintype.linearIndependent_iff.mp hF c h0))

/-- If `A` is a slash matrix of a linearly independent family for `γ`, then `A⁻¹` is one for
`γ⁻¹`. -/
theorem IsSlashMatrix.inv (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)} {A : Matrix ι ι ℂ}
    (hA : IsSlashMatrix k F γ A) : IsSlashMatrix k F γ⁻¹ A⁻¹ := fun j ↦ by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (hA.isUnit hF)
  have hF' : ∀ i, F i = ∑ l, A i l • F l ∣[k] γ⁻¹ := fun i ↦ by
    rw [← sum_smul_slash, ← hA i, ← SlashAction.slash_mul, mul_inv_cancel,
      SlashAction.slash_one]
  conv_rhs => enter [2, l]; rw [hF' l]
  rw [← Matrix.sum_mul_apply_smul, Matrix.nonsing_inv_mul A hdet]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- **Change of basis.** If `G i = ∑ⱼ P i j • F j` with `P` invertible and `A` is a slash matrix
of `F` for `γ`, then `P * A * P⁻¹` is a slash matrix of `G` for `γ`. -/
theorem IsSlashMatrix.conj {γ : SL(2, ℤ)} {A P : Matrix ι ι ℂ} (hP : IsUnit P)
    (hA : IsSlashMatrix k F γ A) :
    IsSlashMatrix k (fun i ↦ ∑ j, P i j • F j) γ (P * A * P⁻¹) := fun i ↦ by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hFG : ∀ l, F l = ∑ m, P⁻¹ l m • ∑ j, P m j • F j := fun l ↦ by
    rw [← Matrix.sum_mul_apply_smul, Matrix.nonsing_inv_mul P hdet]
    simp [Matrix.one_apply]
  rw [sum_smul_slash]
  conv_lhs => enter [2, j]; rw [hA j]
  rw [← Matrix.sum_mul_apply_smul]
  conv_lhs => enter [2, l]; rw [hFG l]
  rw [← Matrix.sum_mul_apply_smul]

/-- The elements of `SL(2, ℤ)` whose weight-`k` slash maps a linearly independent family `F` into
its span: the group acting on that span. -/
def slashStabilizer (k : ℤ) (hF : LinearIndependent ℂ F) : Subgroup SL(2, ℤ) where
  carrier := {γ | ∃ A, IsSlashMatrix k F γ A}
  one_mem' := ⟨1, isSlashMatrix_one⟩
  mul_mem' := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨A * B, hA.mul hB⟩
  inv_mem' := fun ⟨A, hA⟩ ↦ ⟨A⁻¹, hA.inv hF⟩

theorem mem_slashStabilizer (hF : LinearIndependent ℂ F) {γ : SL(2, ℤ)} :
    γ ∈ slashStabilizer k hF ↔ ∃ A, IsSlashMatrix k F γ A :=
  Iff.rfl

/-- The representation of the slash stabilizer of a linearly independent family on its span, by
the unique slash matrices. -/
def slashRep (k : ℤ) (hF : LinearIndependent ℂ F) : slashStabilizer k hF →* Matrix ι ι ℂ where
  toFun γ := Classical.choose γ.property
  map_one' := (Classical.choose_spec (slashStabilizer k hF).one_mem).unique hF isSlashMatrix_one
  map_mul' γ δ := (Classical.choose_spec (γ * δ).property).unique hF
    ((Classical.choose_spec γ.property).mul (Classical.choose_spec δ.property))

/-- The value of `slashRep` at `γ` is a slash matrix for `γ`. -/
theorem isSlashMatrix_slashRep (hF : LinearIndependent ℂ F) (γ : slashStabilizer k hF) :
    IsSlashMatrix k F γ (slashRep k hF γ) :=
  Classical.choose_spec γ.property

/-- `slashRep` is characterized by its slash-matrix property. -/
theorem slashRep_eq_iff (hF : LinearIndependent ℂ F) (γ : slashStabilizer k hF)
    (A : Matrix ι ι ℂ) : slashRep k hF γ = A ↔ IsSlashMatrix k F γ A :=
  ⟨fun h ↦ h ▸ isSlashMatrix_slashRep hF γ, (isSlashMatrix_slashRep hF γ).unique hF⟩

/-- The values of `slashRep` are invertible. -/
theorem isUnit_slashRep (hF : LinearIndependent ℂ F) (γ : slashStabilizer k hF) :
    IsUnit (slashRep k hF γ) :=
  (isSlashMatrix_slashRep hF γ).isUnit hF

/-- A constant invertible change of basis does not change the slash stabilizer. -/
theorem slashStabilizer_sum_smul {P : Matrix ι ι ℂ} (hP : IsUnit P) (hF : LinearIndependent ℂ F)
    (hG : LinearIndependent ℂ fun i ↦ ∑ j, P i j • F j) :
    slashStabilizer k hG = slashStabilizer k hF := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : IsUnit P⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hP
  have hback : (fun l ↦ ∑ m, P⁻¹ l m • ∑ j, P m j • F j) = F := funext fun l ↦ by
    rw [← Matrix.sum_mul_apply_smul, Matrix.nonsing_inv_mul P hdet]
    simp [Matrix.one_apply]
  ext γ
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨P⁻¹ * B * P⁻¹⁻¹, ?_⟩, fun ⟨A, hA⟩ ↦ ⟨P * A * P⁻¹, hA.conj hP⟩⟩
  have := hB.conj hPinv
  rwa [hback] at this

/-- Under a constant invertible change of basis `G = P F`, the representation is conjugated by
`P`. -/
theorem slashRep_sum_smul {P : Matrix ι ι ℂ} (hP : IsUnit P) (hF : LinearIndependent ℂ F)
    (hG : LinearIndependent ℂ fun i ↦ ∑ j, P i j • F j) (γ : slashStabilizer k hG) :
    slashRep k hG γ =
      P * slashRep k hF ⟨γ, by rw [← slashStabilizer_sum_smul hP hF hG]; exact γ.property⟩ * P⁻¹ :=
  (slashRep_eq_iff hG γ _).mpr ((isSlashMatrix_slashRep (k := k) hF
    ⟨γ, by rw [← slashStabilizer_sum_smul hP hF hG]; exact γ.property⟩).conj hP)

end TauCeti
