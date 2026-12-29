/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.LinearAlgebra.Pi.SignChange
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Alternating.Conormal.Basic
import TauCeti.LinearAlgebra.Alternating.Contraction
import TauCeti.LinearAlgebra.Alternating.Curry
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Unimodular.Basis

/-!
# The projective residue determinant for three quadrics

The ordered equations determine the order of the three normal vectors. The
ambient orientation uses the standard coordinate order on six complex coordinates.

This is the pointwise algebraic construction for FourManifolds §7.3. It follows
the order of the local equations in Lian–Yau, arXiv:1105.4872v6, Lemma 5.10,
and the radial contraction used in Theorem 6.6.

The derivative is multiplication by the Jacobian matrix of the ordered equations. With a normal
frame in the last three columns, the ambient determinant is a conormal form in those columns for
the derivative kernel, so it does not depend on the frame. Contracting it with the radial vector
gives a form conormal to the radial line. The residue is its descent to the tangent quotient
(`Submodule.conormalFormsEquiv`), evaluated through the radial vector.
-/

public section

namespace TauCeti.AlgebraicGeometry.EnriquesSurface

open Function _root_.Submodule Module
open scoped Matrix

/-- An ordered system of three homogeneous quadratic equations in six variables. -/
structure QuadricSystem where
  /-- The three defining polynomials, indexed in the order that fixes the sign convention. -/
  equation : Fin 3 → MvPolynomial (Fin 6) ℂ
  /-- Each defining polynomial is homogeneous of degree two. -/
  homogeneous : ∀ j, (equation j).IsHomogeneous 2

namespace QuadricSystem

/-- Affine simultaneous evaluation in the specified equation order. -/
def eval (Q : QuadricSystem) (v : Fin 6 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ (Q.equation j).eval v

theorem differentiable_eval (Q : QuadricSystem) : Differentiable ℂ Q.eval :=
  fun v ↦ (hasFDerivAt_eval_family Q.equation v).differentiableAt

theorem eval_smul (Q : QuadricSystem) (c : ℂ) (v : Fin 6 → ℂ) :
    Q.eval (c • v) = c ^ 2 • Q.eval v :=
  funext fun j ↦ (Q.homogeneous j).eval_smul c v

/-- The actual Fréchet derivative of simultaneous evaluation. -/
noncomputable def derivative (Q : QuadricSystem) (v : Fin 6 → ℂ) :
    (Fin 6 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  fderiv ℂ Q.eval v

theorem hasFDerivAt_eval (Q : QuadricSystem) (v : Fin 6 → ℂ) :
    HasFDerivAt Q.eval (Q.derivative v) v :=
  (Q.differentiable_eval v).hasFDerivAt

/-- The actual derivative is multiplication by the Jacobian matrix of the ordered equations. -/
theorem derivative_apply (Q : QuadricSystem) (v w : Fin 6 → ℂ) :
    Q.derivative v w = jacobiMatrixAt Q.equation v *ᵥ w :=
  LinearMap.congr_fun (fderiv_eval_family Q.equation v) w

theorem derivative_apply_self (Q : QuadricSystem) {v : Fin 6 → ℂ} (hv : Q.eval v = 0) :
    Q.derivative v v = 0 := by
  rw [derivative_apply]
  exact jacobiMatrixAt_mulVec_self_eq_zero Q.homogeneous fun i ↦ congrFun hv i

theorem derivative_equiv (Q Q' : QuadricSystem)
    (A : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ)) (C : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    (h : ∀ z, Q'.eval (A z) = C (Q.eval z)) (v : Fin 6 → ℂ) :
    (Q'.derivative (A v)).comp A.toContinuousLinearEquiv.toContinuousLinearMap =
      C.toContinuousLinearEquiv.toContinuousLinearMap.comp (Q.derivative v) := by
  let A' := A.toContinuousLinearEquiv.toContinuousLinearMap
  let C' := C.toContinuousLinearEquiv.toContinuousLinearMap
  have hl := (Q'.hasFDerivAt_eval (A' v)).comp v A'.hasFDerivAt
  have hr := C'.hasFDerivAt.comp v (Q.hasFDerivAt_eval v)
  rw [show Q'.eval ∘ A' = C' ∘ Q.eval from funext h] at hl
  exact hl.unique hr

/-- The actual derivative has degree one in the affine representative. -/
theorem derivative_smul (Q : QuadricSystem) (c : ℂ) (v : Fin 6 → ℂ) :
    Q.derivative (c • v) = c • Q.derivative v := by
  refine ContinuousLinearMap.ext fun w ↦ funext fun i ↦ ?_
  change Q.derivative (c • v) w i = c * Q.derivative v w i
  simp only [derivative_apply, Matrix.mulVec, dotProduct,
    jacobiMatrixAt_smul_apply Q.homogeneous, Finset.mul_sum, Nat.add_one_sub_one, pow_one,
    mul_assoc]

end QuadricSystem

/-- A nonzero affine representative of a regular projective common zero. -/
structure RegularPoint (Q : QuadricSystem) where
  /-- The chosen affine representative in `ℂ⁶` of the projective point. -/
  vector : Fin 6 → ℂ
  /-- The representative is nonzero, so it does define a projective point. -/
  ne_zero : vector ≠ 0
  /-- The representative is a common zero of the three equations. -/
  zero : Q.eval vector = 0
  /-- The simultaneous derivative is surjective there, which is the regularity condition. -/
  surjective : Function.Surjective (Q.derivative vector)

namespace RegularPoint

variable {Q : QuadricSystem} (p : RegularPoint Q)

/-- The kernel of the simultaneous derivative in affine coordinates. -/
noncomputable def kernel : Submodule ℂ (Fin 6 → ℂ) :=
  LinearMap.ker (Q.derivative p.vector).toLinearMap

/-- The underlying native projective point. -/
noncomputable def projectivePoint : Projectivization ℂ (Fin 6 → ℂ) :=
  Projectivization.mk ℂ p.vector p.ne_zero

/-- The radial line inside the ambient affine derivative kernel. -/
noncomputable def radialLine : Submodule ℂ p.kernel :=
  p.projectivePoint.submodule.comap p.kernel.subtype

theorem projectivePoint_le_kernel : p.projectivePoint.submodule ≤ p.kernel := by
  rw [projectivePoint, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  exact Q.derivative_apply_self p.zero

/-- The chosen representative, regarded as a vector of the radial line in the kernel. -/
noncomputable def radialVector : p.radialLine :=
  ⟨⟨p.vector, Q.derivative_apply_self p.zero⟩,
    by
      change p.vector ∈ (Projectivization.mk ℂ p.vector p.ne_zero).submodule
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _⟩

theorem radialLine_eq_span :
    p.radialLine = ℂ ∙ (p.radialVector : p.kernel) := by
  ext x
  change (x : Fin 6 → ℂ) ∈ p.projectivePoint.submodule ↔
    x ∈ ℂ ∙ (p.radialVector : p.kernel)
  rw [projectivePoint, Projectivization.submodule_mk]
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩

private theorem radialVector_ne_zero : (p.radialVector : p.kernel) ≠ 0 :=
  fun h ↦ p.ne_zero (congrArg Subtype.val h)

/-- The intrinsic algebraic tangent of the regular common zero in projective space. -/
abbrev Tangent :=
  p.radialLine →ₗ[ℂ] (p.kernel ⧸ p.radialLine)

theorem finrank_kernel : Module.finrank ℂ p.kernel = 3 := by
  have h := (Q.derivative p.vector).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr p.surjective, finrank_top] at h
  simp at h
  unfold kernel
  omega

/-- The three ordered standard normal vectors in the equation space. -/
noncomputable def normalBasis : Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
  Pi.basisFun ℂ (Fin 3)

/-- An ordered lift of the standard basis under the actual derivative. -/
structure NormalFrame where
  /-- The three ordered ambient vectors lifting the standard basis of the equation space. -/
  vector : Fin 3 → Fin 6 → ℂ
  /-- Each ordered vector is sent to the matching standard normal by the actual derivative. -/
  derivative_vector : ∀ j, Q.derivative p.vector (vector j) = normalBasis j

theorem exists_normalFrame : Nonempty p.NormalFrame := by
  choose n hn using fun j ↦ p.surjective (normalBasis j)
  exact ⟨⟨n, hn⟩⟩

/-- The ambient coordinate matrix with radial, tangent and then ordered normal columns. -/
def coordinateMatrix (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j ↦ (Fin.append ![v, x, y] n j) i

@[simp]
theorem coordinateMatrix_left (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ)
    (i : Fin 6) (j : Fin 3) :
    coordinateMatrix v x y n i (Fin.castAdd 3 j) = (![v, x, y] : Fin 3 → _) j i :=
  congrFun (Fin.append_left _ _ _) i

@[simp]
theorem coordinateMatrix_right (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ)
    (i : Fin 6) (j : Fin 3) :
    coordinateMatrix v x y n i (j.addNat 3) = n j i := by
  rw [← Fin.natAdd_eq_addNat]
  exact congrFun (Fin.append_right _ _ _) i

/-- The columns of the coordinate matrix are the radial, tangent and normal vectors. -/
private theorem col_coordinateMatrix (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ) :
    (coordinateMatrix v x y n).col = Fin.append ![v, x, y] n :=
  (rfl)

/-- The determinant of the coordinate matrix is the standard determinant of its columns. -/
private theorem det_coordinateMatrix (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ) :
    (coordinateMatrix v x y n).det = (Pi.basisFun ℂ (Fin 6)).det (Fin.append ![v, x, y] n) := by
  rw [Basis.det_apply]
  congr 1

/-- The standard determinant of `ℂ⁶`, with its columns split into the first and last three. -/
private noncomputable def ambientDet : (Fin 6 → ℂ) [⋀^Fin 3 ⊕ Fin 3]→ₗ[ℂ] ℂ :=
  (Pi.basisFun ℂ (Fin 6)).det.domDomCongr finSumFinEquiv.symm

private theorem ambientDet_currySum_apply (u w : Fin 3 → Fin 6 → ℂ) :
    ambientDet.currySum u w = (Pi.basisFun ℂ (Fin 6)).det (Fin.append u w) := by
  rw [AlternatingMap.currySum_apply, ambientDet, AlternatingMap.domDomCongr_apply,
    Fin.sumElim_comp_finSumFinEquiv_symm]

/-- The determinant after a change of the last three columns by an endomorphism of `ℂ³`. -/
private theorem det_append_comp (u : Fin 3 → Fin 6 → ℂ) (N : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :
    (Pi.basisFun ℂ (Fin 6)).det (Fin.append u (N ∘ B ∘ normalBasis)) =
      LinearMap.det B * (Pi.basisFun ℂ (Fin 6)).det (Fin.append u (N ∘ normalBasis)) := by
  rw [← ambientDet_currySum_apply, ← ambientDet_currySum_apply]
  exact AlternatingMap.congr_fun (AlternatingMap.compLinearMap_eq_det_smul normalBasis
    ((ambientDet.currySum u).compLinearMap N) B) normalBasis

/-- Four columns in the three-dimensional kernel force the determinant to vanish. -/
private theorem det_append_eq_zero {u w : Fin 3 → Fin 6 → ℂ} (hu : ∀ k, u k ∈ p.kernel)
    (j : Fin 3) (hw : w j ∈ p.kernel) : (Pi.basisFun ℂ (Fin 6)).det (Fin.append u w) = 0 := by
  by_contra hne
  have hLI := ((Pi.basisFun ℂ (Fin 6)).is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hne)).1
  let e : Fin 4 → Fin 6 := Fin.lastCases (Fin.natAdd 3 j) (Fin.castAdd 3)
  have he : Injective e := by
    fin_cases j <;> decide
  have hsub : ∀ k : Fin 4, Fin.append u w (e k) ∈ p.kernel := by
    intro k
    refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simpa only [e, Fin.lastCases_last, Fin.append_right] using hw
    · simpa only [e, Fin.lastCases_castSucc, Fin.append_left] using hu l
  let cols : Fin 4 → p.kernel := fun k ↦ ⟨_, hsub k⟩
  have hcols : LinearIndependent ℂ cols :=
    LinearIndependent.of_comp p.kernel.subtype (hLI.comp e he)
  simpa [p.finrank_kernel] using hcols.fintype_card_le_finrank

/-- With the first three columns in the kernel, the determinant is conormal in the normal
columns. -/
private theorem currySum_mem_conormalForms {u : Fin 3 → Fin 6 → ℂ} (hu : ∀ k, u k ∈ p.kernel) :
    ambientDet.currySum u ∈ p.kernel.conormalForms (Fin 3) ℂ :=
  mem_conormalForms.mpr fun w j hw ↦ by
    rw [ambientDet_currySum_apply]
    exact p.det_append_eq_zero hu j hw

private theorem radial_tangent_mem_kernel (x y : p.kernel) :
    ∀ k, (![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)] : Fin 3 → _) k ∈ p.kernel := by
  intro k
  fin_cases k
  · exact Q.derivative_apply_self p.zero
  · exact x.property
  · exact y.property

theorem det_independent_of_normalFrame (x y : p.kernel) (n m : p.NormalFrame) :
    (coordinateMatrix p.vector x y n.vector).det =
      (coordinateMatrix p.vector x y m.vector).det := by
  rw [det_coordinateMatrix, det_coordinateMatrix, ← ambientDet_currySum_apply,
    ← ambientDet_currySum_apply]
  refine conormalForms_apply_eq_of_sub_mem
    (p.currySum_mem_conormalForms (p.radial_tangent_mem_kernel x y)) fun j ↦ ?_
  change Q.derivative p.vector (n.vector j - m.vector j) = 0
  rw [map_sub, n.derivative_vector, m.derivative_vector, sub_self]

private noncomputable def chosenNormalFrame : p.NormalFrame :=
  Classical.choice p.exists_normalFrame

/-- The determinant with the chosen normal frame, as an alternating form in the first three
columns, restricted to the derivative kernel. -/
private noncomputable def kernelForm : p.kernel [⋀^Fin 3]→ₗ[ℂ] ℂ :=
  ((ambientDet.domDomCongr (Equiv.sumComm (Fin 3) (Fin 3))).currySum
    p.chosenNormalFrame.vector).compLinearMap p.kernel.subtype

private theorem kernelForm_apply (u : Fin 3 → p.kernel) :
    p.kernelForm u =
      (Pi.basisFun ℂ (Fin 6)).det (Fin.append (fun k ↦ (u k : Fin 6 → ℂ))
        p.chosenNormalFrame.vector) := by
  rw [← ambientDet_currySum_apply, kernelForm, AlternatingMap.compLinearMap_apply,
    AlternatingMap.currySum_apply, AlternatingMap.domDomCongr_apply, AlternatingMap.currySum_apply]
  congr 1
  ext (k | k) <;> rfl

/-- The contraction of `kernelForm` with the radial vector vanishes on the radial line. -/
private theorem curryLeft_kernelForm_mem :
    p.kernelForm.curryLeft (p.radialVector : p.kernel) ∈
      p.radialLine.conormalForms (Fin 2) ℂ := by
  have hα : p.kernelForm ∈ (⊥ : Submodule ℂ p.kernel).conormalForms (Fin 3) ℂ := by
    rw [conormalForms_bot]
    exact Submodule.mem_top
  have h := curryLeft_mem_conormalForms hα (p.radialVector : p.kernel)
  rwa [bot_sup_eq, ← p.radialLine_eq_span] at h

/-- Evaluation on the chosen radial vector identifies tangent homomorphisms with the quotient. -/
noncomputable def tangentEvaluation : p.Tangent ≃ₗ[ℂ] (p.kernel ⧸ p.radialLine) :=
  (LinearEquiv.congrLeft _ ℂ (LinearEquiv.ofEq _ _ p.radialLine_eq_span)).trans
    (Submodule.spanSingletonHomEquiv ℂ (smul_left_injective ℂ p.radialVector_ne_zero))

@[simp]
theorem tangentEvaluation_apply (t : p.Tangent) :
    p.tangentEvaluation t = t p.radialVector := by
  rw [tangentEvaluation, LinearEquiv.trans_apply, Submodule.spanSingletonHomEquiv_apply,
    LinearEquiv.congrLeft_apply]
  rfl

/-- The alternating projective residue in the ambient coordinate and equation orders: the
determinant contracted with the radial vector, descended to the tangent quotient and evaluated
on the radial vector. -/
noncomputable def residue : p.Tangent [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  (p.radialLine.conormalFormsEquiv.symm ⟨_, p.curryLeft_kernelForm_mem⟩).compLinearMap
    p.tangentEvaluation.toLinearMap

/-- The residue can be evaluated with any two quotient lifts and any ordered normal lift. -/
theorem residue_eq_coordinateMatrix_det (t : Fin 2 → p.Tangent) (x y : p.kernel)
    (hx : p.radialLine.mkQ x = t 0 p.radialVector)
    (hy : p.radialLine.mkQ y = t 1 p.radialVector) (n : p.NormalFrame) :
    p.residue t = (coordinateMatrix p.vector x y n.vector).det := by
  have ht : (fun i ↦ p.tangentEvaluation (t i)) =
      fun i ↦ Submodule.Quotient.mk ((![x, y] : Fin 2 → p.kernel) i) := by
    funext i
    fin_cases i
    · exact (p.tangentEvaluation_apply _).trans hx.symm
    · exact (p.tangentEvaluation_apply _).trans hy.symm
  rw [residue, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap, ht,
    conormalFormsEquiv_symm_apply_mk, AlternatingMap.curryLeft_apply_apply, kernelForm_apply,
    ← p.det_independent_of_normalFrame x y p.chosenNormalFrame n, det_coordinateMatrix]
  congr 2
  funext k
  fin_cases k <;> rfl

/-- Inserting an ordered pivot vector into the last three slots of a chart's row order. -/
def pivotInclusion (rows : Equiv.Perm (Fin 6)) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ rows.symm).toLinearMap ∘ₗ
    (LinearEquiv.piFinAppend ℂ ℂ 3 3).symm.toLinearMap ∘ₗ
      LinearMap.inr ℂ (Fin 3 → ℂ) (Fin 3 → ℂ)

private theorem pivotInclusion_apply (rows : Equiv.Perm (Fin 6)) (z : Fin 3 → ℂ) :
    pivotInclusion rows z = Fin.append 0 z ∘ rows.symm := by
  change LinearEquiv.funCongrLeft ℂ ℂ rows.symm ((LinearEquiv.piFinAppend ℂ ℂ 3 3).symm (0, z)) = _
  rw [LinearEquiv.piFinAppend_symm_apply, LinearEquiv.funCongrLeft_apply]
  rfl

@[simp]
theorem pivotInclusion_left (rows : Equiv.Perm (Fin 6)) (z : Fin 3 → ℂ) (j : Fin 3) :
    pivotInclusion rows z (rows (Fin.castAdd 3 j)) = 0 := by
  rw [pivotInclusion_apply, Function.comp_apply, Equiv.symm_apply_apply, Fin.append_left,
    Pi.zero_apply]

@[simp]
theorem pivotInclusion_right (rows : Equiv.Perm (Fin 6)) (z : Fin 3 → ℂ) (j : Fin 3) :
    pivotInclusion rows z (rows (j.addNat 3)) = z j := by
  rw [pivotInclusion_apply, Function.comp_apply, Equiv.symm_apply_apply, ← Fin.natAdd_eq_addNat,
    Fin.append_right]

/-- The actual derivative's ordered three-column pivot minor. -/
noncomputable def pivotMatrix (rows : Equiv.Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Q.derivative p.vector).toLinearMap.comp (pivotInclusion rows)).toMatrix'

theorem pivotMatrix_apply (rows : Equiv.Perm (Fin 6)) (i j : Fin 3) :
    p.pivotMatrix rows i j = Q.derivative p.vector (Pi.single (rows (j.addNat 3)) 1) i := by
  have hs : Pi.single (j.addNat 3) (1 : ℂ) ∘ rows.symm = Pi.single (rows (j.addNat 3)) 1 := by
    funext k
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  rw [pivotMatrix, LinearMap.toMatrix'_apply, LinearMap.comp_apply, pivotInclusion_apply,
    Fin.append_zero_single, Fin.natAdd_eq_addNat, hs]
  rfl

private noncomputable def pivotNormalFrame (rows : Equiv.Perm (Fin 6))
    (h : (p.pivotMatrix rows).det ≠ 0) : p.NormalFrame where
  vector j := pivotInclusion rows ((p.pivotMatrix rows)⁻¹ *ᵥ normalBasis j)
  derivative_vector j := by
    change ((Q.derivative p.vector).toLinearMap.comp (pivotInclusion rows)) _ = _
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec]
    change (p.pivotMatrix rows * (p.pivotMatrix rows)⁻¹) *ᵥ normalBasis j = normalBasis j
    rw [(p.pivotMatrix rows).mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

/-- A quotient class admits a lift with zero radial chart coordinate at a normalized point. -/
theorem exists_normalized_tangent_lift (r : Fin 6) (hr : p.vector r = 1)
    (u : p.kernel ⧸ p.radialLine) :
    ∃ x : p.kernel, p.radialLine.mkQ x = u ∧ (x : Fin 6 → ℂ) r = 0 := by
  let f : p.kernel →ₗ[ℂ] ℂ := (LinearMap.proj r).comp p.kernel.subtype
  have hf : f p.radialVector = 1 := hr
  let e := LinearMap.quotientSpanSingletonEquivKer hf
  let q := Submodule.quotEquivOfEq _ _ p.radialLine_eq_span
  refine ⟨e (q u), q.injective ?_, LinearMap.mem_ker.mp (e (q u)).property⟩
  rw [Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.mk_quotientSpanSingletonEquivKer_apply]

/-- The ordered free-coordinate minor and the signed reciprocal pivot minor compute the residue.
The first three slots of the row permutation are the radial coordinate and two free coordinates. -/
theorem residue_eq_signed_pivot_minor
    (rows : Equiv.Perm (Fin 6)) (hr : p.vector (rows 0) = 1)
    (hpivot : (p.pivotMatrix rows).det ≠ 0)
    (t : Fin 2 → p.Tangent) (x y : p.kernel)
    (hx : p.radialLine.mkQ x = t 0 p.radialVector)
    (hy : p.radialLine.mkQ y = t 1 p.radialVector)
    (hxr : (x : Fin 6 → ℂ) (rows 0) = 0) (hyr : (y : Fin 6 → ℂ) (rows 0) = 0) :
    p.residue t = (Equiv.Perm.sign rows : ℤ) *
      ((x : Fin 6 → ℂ) (rows 1) * (y : Fin 6 → ℂ) (rows 2) -
        (x : Fin 6 → ℂ) (rows 2) * (y : Fin 6 → ℂ) (rows 1)) / (p.pivotMatrix rows).det := by
  classical
  let n := p.pivotNormalFrame rows hpivot
  let M := coordinateMatrix p.vector x y n.vector
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j ↦ (![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)] : Fin 3 → _) j
      (rows (Fin.castAdd 3 i))
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j ↦ (![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)] : Fin 3 → _) j
      (rows (Fin.natAdd 3 i))
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hblock : (M.submatrix rows id).submatrix e e =
      Matrix.fromBlocks B 0 L (p.pivotMatrix rows)⁻¹ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change M (rows (Fin.castAdd 3 i)) (Fin.castAdd 3 j) = B i j
      exact coordinateMatrix_left _ _ _ _ _ _
    · change M (rows (Fin.castAdd 3 i)) (Fin.natAdd 3 j) = 0
      dsimp only [M]
      rw [Fin.natAdd_eq_addNat, coordinateMatrix_right]
      exact pivotInclusion_left _ _ _
    · change M (rows (Fin.natAdd 3 i)) (Fin.castAdd 3 j) = L i j
      exact coordinateMatrix_left _ _ _ _ _ _
    · change M (rows (Fin.natAdd 3 i)) (Fin.natAdd 3 j) = (p.pivotMatrix rows)⁻¹ i j
      dsimp only [M]
      rw [Fin.natAdd_eq_addNat (i := j), coordinateMatrix_right]
      change pivotInclusion rows ((p.pivotMatrix rows)⁻¹ *ᵥ normalBasis j)
        (rows (Fin.natAdd 3 i)) = _
      rw [Fin.natAdd_eq_addNat]
      simp only [pivotInclusion_right, normalBasis, Pi.basisFun_apply, Matrix.mulVec_single_one,
        Matrix.col_apply]
  have hB :
      B.det = (x : Fin 6 → ℂ) (rows 1) * (y : Fin 6 → ℂ) (rows 2) -
        (x : Fin 6 → ℂ) (rows 2) * (y : Fin 6 → ℂ) (rows 1) := by
    rw [Matrix.det_fin_three]
    simp [B, mul_comm, hr, hxr, hyr]
  have hdet : (M.submatrix rows id).det = B.det / (p.pivotMatrix rows).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]
  rw [p.residue_eq_coordinateMatrix_det t x y hx hy n]
  change M.det = _
  rw [← hB]
  have hsgn : ((Equiv.Perm.sign rows : ℤ) : ℂ) * ((Equiv.Perm.sign rows : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign rows) with h | h <;> simp [h]
  rw [Matrix.det_permute] at hdet
  rw [mul_div_assoc, ← hdet, ← mul_assoc, hsgn, one_mul]

/-- The chosen radial line and the derivative kernel give a two-dimensional tangent quotient. -/
theorem finrank_tangentQuotient : Module.finrank ℂ (p.kernel ⧸ p.radialLine) = 2 := by
  have h := p.radialLine.finrank_quotient_add_finrank
  have hl : Module.finrank ℂ p.radialLine = 1 := by
    rw [p.radialLine_eq_span]
    exact finrank_span_singleton p.radialVector_ne_zero
  rw [p.finrank_kernel, hl] at h
  omega

/-- The residue evaluates nontrivially on a basis of the intrinsic two-dimensional tangent. -/
theorem exists_basis_residue_ne_zero : ∃ b : Basis (Fin 2) ℂ p.Tangent, p.residue b ≠ 0 := by
  let q := Module.finBasisOfFinrankEq ℂ (p.kernel ⧸ p.radialLine) p.finrank_tangentQuotient
  let b := q.map p.tangentEvaluation.symm
  obtain ⟨x, hx⟩ := p.radialLine.mkQ_surjective (q 0)
  obtain ⟨y, hy⟩ := p.radialLine.mkQ_surjective (q 1)
  let n := p.chosenNormalFrame
  refine ⟨b, ?_⟩
  have hb (j : Fin 2) : b j p.radialVector = q j := by
    rw [← p.tangentEvaluation_apply]
    exact p.tangentEvaluation.apply_symm_apply (q j)
  rw [p.residue_eq_coordinateMatrix_det b x y (hx.trans (hb 0).symm) (hy.trans (hb 1).symm) n]
  -- The radial vector and the two lifts are independent in the kernel.
  have hK : LinearIndependent ℂ
      (Fin.append ![(p.radialVector : p.kernel)] ![x, y] : Fin 3 → p.kernel) := by
    refine LinearIndependent.fin_append_of_linearIndependent_comp
      (linearIndependent_unique_iff.mpr p.radialVector_ne_zero) p.radialLine.mkQ
      (fun _ ↦ (Submodule.Quotient.mk_eq_zero _).mpr
        (by simpa only [Matrix.cons_val_fin_one] using p.radialVector.property)) ?_
    convert q.linearIndependent using 1
    funext j
    fin_cases j
    · exact hx
    · exact hy
  have hK' : LinearIndependent ℂ (![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)]) := by
    convert hK.map' p.kernel.subtype p.kernel.ker_subtype using 1
    funext k
    fin_cases k <;> rfl
  -- The normal frame is independent modulo the kernel.
  have hLI : LinearIndependent ℂ (coordinateMatrix p.vector x y n.vector).col := by
    rw [col_coordinateMatrix]
    refine LinearIndependent.fin_append_of_linearIndependent_comp hK'
      (Q.derivative p.vector).toLinearMap (p.radial_tangent_mem_kernel x y) ?_
    convert normalBasis.linearIndependent using 1
    funext k
    exact n.derivative_vector k
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hLI)).ne_zero

section CoordinateChange

variable {Q' : QuadricSystem} (A : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ))
  (C : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (h : ∀ z, Q'.eval (A z) = C (Q.eval z))

include h in
private theorem derivative_map_apply (z : Fin 6 → ℂ) :
    Q'.derivative (A p.vector) (A z) = C (Q.derivative p.vector z) :=
  DFunLike.congr_fun (Q.derivative_equiv Q' A C h p.vector) z

/-- The corresponding regular representative after simultaneous coordinate and equation changes. -/
noncomputable def map : RegularPoint Q' where
  vector := A p.vector
  ne_zero := by simpa using p.ne_zero
  zero := by rw [h, p.zero, map_zero]
  surjective w := by
    obtain ⟨z, hz⟩ := p.surjective (C.symm w)
    exact ⟨A z, by rw [p.derivative_map_apply A C h, hz, C.apply_symm_apply]⟩

@[simp]
theorem map_vector : (p.map A C h).vector = A p.vector := by rfl

private theorem kernel_map :
    p.kernel.map (A : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) = (p.map A C h).kernel :=
  LinearMap.map_ker_eq_ker_of_comp_eq _ A.surjective C.injective
    (congrArg ContinuousLinearMap.toLinearMap (Q.derivative_equiv Q' A C h p.vector))

/-- The induced equivalence on the kernels of the derivatives. -/
noncomputable def mapKernel :
    p.kernel ≃ₗ[ℂ] (p.map A C h).kernel :=
  A.ofSubmodules _ _ (p.kernel_map A C h)

@[simp]
theorem mapKernel_apply (x : p.kernel) :
    (p.mapKernel A C h x : Fin 6 → ℂ) = A (x : Fin 6 → ℂ) := by rfl

private theorem radialLine_map :
    p.radialLine.map (p.mapKernel A C h : p.kernel →ₗ[ℂ] (p.map A C h).kernel) =
      (p.map A C h).radialLine := by
  rw [p.radialLine_eq_span, (p.map A C h).radialLine_eq_span, Submodule.map_span,
    Set.image_singleton]
  congr 2

/-- The natural conjugation on the projective tangent homomorphisms. -/
noncomputable def mapTangent : p.Tangent ≃ₗ[ℂ] (p.map A C h).Tangent :=
  let e := p.mapKernel A C h
  let he := p.radialLine_map A C h
  (e.ofSubmodules _ _ he).arrowCongr (Submodule.Quotient.equiv _ _ e he)

theorem mapTangent_lift (t : p.Tangent) (x : p.kernel)
    (hx : p.radialLine.mkQ x = t p.radialVector) :
    (p.map A C h).radialLine.mkQ (p.mapKernel A C h x) =
      p.mapTangent A C h t (p.map A C h).radialVector := by
  let e := p.mapKernel A C h
  let he := p.radialLine_map A C h
  let eL := e.ofSubmodules _ _ he
  let eQ := Submodule.Quotient.equiv p.radialLine (p.map A C h).radialLine e he
  have hL : eL p.radialVector = (p.map A C h).radialVector := Subtype.ext (Subtype.ext rfl)
  change (p.map A C h).radialLine.mkQ (e x) = eQ (t (eL.symm (p.map A C h).radialVector))
  rw [← hL, LinearEquiv.symm_apply_apply, ← hx]
  rfl

/-- Pulling back the pointwise residue along the induced tangent map scales it by
the ambient determinant divided by the equation determinant. -/
theorem map_residue (t : Fin 2 → p.Tangent) :
    (p.map A C h).residue (fun i ↦ p.mapTangent A C h (t i)) =
      (↑(LinearEquiv.det A) : ℂ) / (↑(LinearEquiv.det C) : ℂ) * p.residue t := by
  let n := p.chosenNormalFrame
  let N : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) := normalBasis.constr ℂ n.vector
  have hN (j : Fin 3) : N (normalBasis j) = n.vector j := normalBasis.constr_basis ℂ n.vector j
  have hNC (z : Fin 3 → ℂ) : Q.derivative p.vector (N z) = z := by
    have hc : (Q.derivative p.vector).toLinearMap.comp N = LinearMap.id :=
      normalBasis.ext fun j ↦ by
        change Q.derivative p.vector (N (normalBasis j)) = normalBasis j
        rw [hN, n.derivative_vector]
    exact LinearMap.congr_fun hc z
  let n' : (p.map A C h).NormalFrame := {
    vector := fun j ↦ A (N (C.symm (normalBasis j)))
    derivative_vector := fun j ↦ by
      change Q'.derivative (A p.vector) (A (N (C.symm (normalBasis j)))) = _
      rw [p.derivative_map_apply A C h, hNC, C.apply_symm_apply] }
  obtain ⟨x, hx⟩ := p.radialLine.mkQ_surjective (t 0 p.radialVector)
  obtain ⟨y, hy⟩ := p.radialLine.mkQ_surjective (t 1 p.radialVector)
  rw [(p.map A C h).residue_eq_coordinateMatrix_det _
    (p.mapKernel A C h x) (p.mapKernel A C h y)
    (p.mapTangent_lift A C h _ _ hx) (p.mapTangent_lift A C h _ _ hy) n',
    p.residue_eq_coordinateMatrix_det t x y hx hy n, det_coordinateMatrix, det_coordinateMatrix]
  have hcols : Fin.append ![(p.map A C h).vector, (p.mapKernel A C h x : Fin 6 → ℂ),
      (p.mapKernel A C h y : Fin 6 → ℂ)] n'.vector =
      (A : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) ∘
        Fin.append ![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)]
          (N ∘ (C.symm : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) ∘ normalBasis) := by
    rw [Fin.comp_append]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hn : N ∘ normalBasis = n.vector := funext hN
  rw [hcols, Basis.det_comp, det_append_comp, hn, ← LinearEquiv.coe_det,
    ← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val]
  ring

end CoordinateChange

section Rescale

variable (c : ℂ) (hc : c ≠ 0)

private theorem eval_rescale (z : Fin 6 → ℂ) :
    Q.eval ((LinearEquiv.smulOfNeZero ℂ _ c hc) z) =
      (LinearEquiv.smulOfNeZero ℂ _ (c ^ 2) (pow_ne_zero _ hc)) (Q.eval z) :=
  Q.eval_smul c z

/-- Change the affine representative by a nonzero scalar. -/
noncomputable def rescale : RegularPoint Q :=
  p.map (LinearEquiv.smulOfNeZero ℂ _ c hc)
    (LinearEquiv.smulOfNeZero ℂ _ (c ^ 2) (pow_ne_zero _ hc)) (eval_rescale c hc)

@[simp]
theorem rescale_vector : (p.rescale c hc).vector = c • p.vector := by rfl

@[simp]
theorem rescale_projectivePoint : (p.rescale c hc).projectivePoint = p.projectivePoint :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, rfl⟩

/-- The induced identification of tangent homomorphisms under rescaling. -/
noncomputable def rescaleTangent : p.Tangent ≃ₗ[ℂ] (p.rescale c hc).Tangent :=
  p.mapTangent (LinearEquiv.smulOfNeZero ℂ _ c hc)
    (LinearEquiv.smulOfNeZero ℂ _ (c ^ 2) (pow_ne_zero _ hc)) (eval_rescale c hc)

/-- A source tangent lift, scaled by the representative factor, lifts the transported tangent. -/
theorem rescaleTangent_lift (t : p.Tangent) (x : p.kernel)
    (hx : p.radialLine.mkQ x = t p.radialVector) :
    ∃ y : (p.rescale c hc).kernel, (y : Fin 6 → ℂ) = c • (x : Fin 6 → ℂ) ∧
      (p.rescale c hc).radialLine.mkQ y =
        p.rescaleTangent c hc t (p.rescale c hc).radialVector := by
  let A := LinearEquiv.smulOfNeZero ℂ (Fin 6 → ℂ) c hc
  let C := LinearEquiv.smulOfNeZero ℂ (Fin 3 → ℂ) (c ^ 2) (pow_ne_zero _ hc)
  exact ⟨p.mapKernel A C (eval_rescale c hc) x, rfl,
    p.mapTangent_lift A C (eval_rescale c hc) t x hx⟩

/-- The three normal vectors scale by the reciprocal of the representative factor. -/
noncomputable def NormalFrame.rescale (n : p.NormalFrame) :
    (p.rescale c hc).NormalFrame where
  vector j := c⁻¹ • n.vector j
  derivative_vector j := by
    rw [p.rescale_vector, Q.derivative_smul c, map_smul]
    change c⁻¹ • (c • Q.derivative p.vector (n.vector j)) = _
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, n.derivative_vector]

private theorem det_scalar {n : ℕ} (a : ℂ) (ha : a ≠ 0) :
    ((LinearEquiv.det (LinearEquiv.smulOfNeZero ℂ (Fin n → ℂ) a ha)) : ℂ) = a ^ n := by
  rw [LinearEquiv.coe_det]
  change (a • (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)).det = _
  simp

/-- The residue is unchanged by the canonical identification for a new representative.
The ambient factor is the sixth power of the scaling and the equation factor is
the cube of its square. -/
theorem rescale_residue (t : Fin 2 → p.Tangent) :
    (p.rescale c hc).residue (fun i ↦ p.rescaleTangent c hc (t i)) = p.residue t := by
  unfold rescale rescaleTangent
  rw [p.map_residue, det_scalar, det_scalar, ← pow_mul]
  change c ^ 6 / c ^ 6 * p.residue t = _
  rw [div_self (pow_ne_zero _ hc), one_mul]

end Rescale

/-- A normalized projective chart with two ordered free coordinates and a nonsingular pivot. -/
structure ResidueChart where
  /-- The ambient row order: the radial coordinate, the two free coordinates, then the pivot. -/
  rows : Equiv.Perm (Fin 6)
  /-- The representative is normalized to `1` in its radial coordinate. -/
  normalized : p.vector (rows 0) = 1
  /-- The ordered three-column pivot minor of the derivative is nonsingular. -/
  pivot_ne_zero : (p.pivotMatrix rows).det ≠ 0

variable {p}

/-- The signed local residue coefficient computed on the two normalized tangent lifts. -/
noncomputable def ResidueChart.formula (chart : p.ResidueChart) (t : Fin 2 → p.Tangent) : ℂ :=
  let x := (p.exists_normalized_tangent_lift _ chart.normalized (t 0 p.radialVector)).choose
  let y := (p.exists_normalized_tangent_lift _ chart.normalized (t 1 p.radialVector)).choose
  (Equiv.Perm.sign chart.rows : ℤ) *
    ((x : Fin 6 → ℂ) (chart.rows 1) * (y : Fin 6 → ℂ) (chart.rows 2) -
      (x : Fin 6 → ℂ) (chart.rows 2) * (y : Fin 6 → ℂ) (chart.rows 1)) /
    (p.pivotMatrix chart.rows).det

theorem ResidueChart.formula_eq_residue (chart : p.ResidueChart) (t : Fin 2 → p.Tangent) :
    chart.formula t = p.residue t := by
  unfold formula
  have hx := (p.exists_normalized_tangent_lift _ chart.normalized (t 0 p.radialVector)).choose_spec
  have hy := (p.exists_normalized_tangent_lift _ chart.normalized (t 1 p.radialVector)).choose_spec
  exact (p.residue_eq_signed_pivot_minor chart.rows chart.normalized chart.pivot_ne_zero t _ _
    hx.1 hy.1 hx.2 hy.2).symm

/-- The two chart expressions agree through the intrinsic projective tangent, including
when the normalized representatives differ by a scalar. -/
theorem ResidueChart.formula_eq_on_overlap (c : ℂ) (hc : c ≠ 0)
    (chart : p.ResidueChart) (chart' : (p.rescale c hc).ResidueChart)
    (t : Fin 2 → p.Tangent) :
    chart'.formula (fun i ↦ p.rescaleTangent c hc (t i)) = chart.formula t := by
  rw [chart'.formula_eq_residue, chart.formula_eq_residue, p.rescale_residue]

end RegularPoint

namespace QuadricSystem

/-- Diagonal quadrics, ordered by their equation index. -/
noncomputable def diagonal (a : Fin 3 → Fin 6 → ℂ) : QuadricSystem where
  equation j := ∑ k, MvPolynomial.C (a j k) * MvPolynomial.X k ^ 2
  homogeneous j := MvPolynomial.IsHomogeneous.sum Finset.univ _ 2
    (fun k _ ↦ MvPolynomial.isHomogeneous_C_mul_X_pow (a j k) k 2)

@[simp]
theorem diagonal_eval (a : Fin 3 → Fin 6 → ℂ) (z : Fin 6 → ℂ) (j : Fin 3) :
    (diagonal a).eval z j = ∑ k, a j k * z k ^ 2 := by
  simp [eval, diagonal]

theorem diagonal_derivative_apply (a : Fin 3 → Fin 6 → ℂ) (z w : Fin 6 → ℂ) (j : Fin 3) :
    (diagonal a).derivative z w j = ∑ k, a j k * (2 * z k * w k) := by
  rw [derivative_apply]
  simp [diagonal, Matrix.mulVec, dotProduct, MvPolynomial.pderiv_X, Pi.single_apply,
    mul_comm, mul_left_comm]

end QuadricSystem

/-- Negating the coordinates in `s` has determinant `(-1) ^ s.card`. -/
theorem det_piSignChange (s : Finset (Fin 6)) :
    ((LinearEquiv.det (piSignChange ℂ (A := ℂ) (· ∈ s))) : ℂ) = (-1) ^ s.card := by
  have he : (piSignChange ℂ (A := ℂ) (· ∈ s) : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) =
      LinearMap.pi fun k ↦ (if k ∈ s then -LinearMap.id else LinearMap.id).comp
        (LinearMap.proj k) := by
    ext z k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [LinearEquiv.coe_det, he, LinearMap.det_pi]
  simp [LinearMap.det_ring, apply_ite]

theorem diagonal_eval_piSignChange (a : Fin 3 → Fin 6 → ℂ)
    (s : Finset (Fin 6)) (z : Fin 6 → ℂ) :
    (QuadricSystem.diagonal a).eval (piSignChange ℂ (A := ℂ) (· ∈ s) z) =
      (LinearEquiv.refl ℂ (Fin 3 → ℂ)) ((QuadricSystem.diagonal a).eval z) := by
  funext j
  simp only [LinearEquiv.refl_apply, QuadricSystem.diagonal_eval, piSignChange_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

/-- Negating any three ambient coordinates of diagonal quadrics negates the
residue on the induced projective tangent. -/
theorem diagonal_sign_residue (a : Fin 3 → Fin 6 → ℂ) (s : Finset (Fin 6)) (hs : s.card = 3)
    (p : RegularPoint (QuadricSystem.diagonal a)) (t : Fin 2 → p.Tangent) :
    (p.map (piSignChange ℂ (· ∈ s)) (LinearEquiv.refl ℂ _)
        (diagonal_eval_piSignChange a s)).residue
      (fun i ↦ p.mapTangent (piSignChange ℂ (· ∈ s)) (LinearEquiv.refl ℂ _)
        (diagonal_eval_piSignChange a s) (t i)) = -p.residue t := by
  rw [p.map_residue, det_piSignChange, hs, LinearEquiv.det_refl]
  norm_num

end TauCeti.AlgebraicGeometry.EnriquesSurface
