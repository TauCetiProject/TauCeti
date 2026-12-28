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

/-!
# The projective residue determinant for three quadrics

The ordered equations determine the order of the three normal vectors. The
ambient orientation uses the standard coordinate order on six complex coordinates.

This is the pointwise algebraic construction for FourManifolds §7.3. It follows
the order of the local equations in Lian–Yau, arXiv:1105.4872v6, Lemma 5.10,
and the radial contraction used in Theorem 6.6.
-/

public section

namespace TauCeti.AlgebraicGeometry.EnriquesSurface

open Function Submodule Module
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

private theorem differentiable_polynomial (p : MvPolynomial (Fin 6) ℂ) :
    Differentiable ℂ (fun v : Fin 6 → ℂ ↦ p.eval v) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using differentiable_const a
  | add p q hp hq =>
    have h : (fun v : Fin 6 → ℂ ↦ (p + q).eval v) =
        (fun v ↦ p.eval v) + (fun v ↦ q.eval v) :=
      funext fun v ↦ map_add (MvPolynomial.eval v) p q
    rw [h]
    exact hp.add hq
  | mul_X p j hp =>
    let e : (Fin 6 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have h : (fun v : Fin 6 → ℂ ↦ (p * MvPolynomial.X j).eval v) =
        (fun v ↦ p.eval v) * (e : (Fin 6 → ℂ) → ℂ) := by
      funext v
      change (p * MvPolynomial.X j).eval v = p.eval v * v j
      simp only [map_mul, MvPolynomial.eval_X]
    rw [h]
    exact hp.mul e.differentiable

theorem differentiable_eval (Q : QuadricSystem) : Differentiable ℂ Q.eval :=
  differentiable_pi.mpr fun j ↦ differentiable_polynomial (Q.equation j)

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

theorem derivative_apply_self (Q : QuadricSystem) {v : Fin 6 → ℂ} (hv : Q.eval v = 0) :
    Q.derivative v v = 0 := by
  let line : ℂ →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  have hzero : Q.eval ∘ line = fun _ ↦ 0 := by
    funext c
    change Q.eval (c • v) = 0
    rw [Q.eval_smul, hv, smul_zero]
  have h := (Q.hasFDerivAt_eval (line 1)).comp (1 : ℂ) line.hasFDerivAt
  rw [hzero] at h
  have h' := h.unique (hasFDerivAt_const (0 : Fin 3 → ℂ) (1 : ℂ))
  have ha := congrArg (fun d : ℂ →L[ℂ] (Fin 3 → ℂ) ↦ d 1) h'
  have hline : line 1 = v := one_smul ℂ v
  simpa only [ContinuousLinearMap.comp_apply, hline, zero_apply] using ha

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

private theorem derivative_smul_of_ne_zero (Q : QuadricSystem) (c : ℂ) (hc : c ≠ 0)
    (v : Fin 6 → ℂ) :
    Q.derivative (c • v) = c • Q.derivative v := by
  let A := LinearEquiv.smulOfNeZero ℂ (Fin 6 → ℂ) c hc
  let C := LinearEquiv.smulOfNeZero ℂ (Fin 3 → ℂ) (c ^ 2) (pow_ne_zero _ hc)
  have h := Q.derivative_equiv Q A C (Q.eval_smul c) v
  ext x : 1
  have hx := DFunLike.congr_fun h x
  change Q.derivative (c • v) (c • x) = c ^ 2 • Q.derivative v x at hx
  rw [map_smul, pow_two, mul_smul] at hx
  exact (smul_right_injective _ hc) hx

/-- The actual derivative has degree one in the affine representative. -/
theorem derivative_smul (Q : QuadricSystem) (c : ℂ) (v : Fin 6 → ℂ) :
    Q.derivative (c • v) = c • Q.derivative v := by
  by_cases hc : c = 0
  · subst c
    ext x : 1
    change Q.derivative ((0 : ℂ) • v) x = (0 : ℂ) • Q.derivative v x
    have h := Q.derivative_smul_of_ne_zero 2 two_ne_zero 0
    rw [smul_zero] at h
    have hx := DFunLike.congr_fun h x
    change Q.derivative 0 x = (2 : ℂ) • Q.derivative 0 x at hx
    rw [two_smul] at hx
    have hx' : Q.derivative 0 x + Q.derivative 0 x = Q.derivative 0 x + 0 :=
      hx.symm.trans (add_zero _).symm
    simpa only [zero_smul] using add_left_cancel hx'
  · exact Q.derivative_smul_of_ne_zero c hc v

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

private theorem det_zero_of_four_kernel_columns {M : Matrix (Fin 6) (Fin 6) ℂ}
    (j : Fin 3) (h : ∀ k : Fin 3, (fun i ↦ M i (Fin.castAdd 3 k)) ∈ p.kernel)
    (hj : (fun i ↦ M i (Fin.natAdd 3 j)) ∈ p.kernel) : M.det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hLI
  let e : Fin 4 → Fin 6 := Fin.lastCases (Fin.natAdd 3 j) (Fin.castAdd 3)
  have he : Injective e := by
    fin_cases j <;> decide
  have hsub : ∀ k : Fin 4, (fun i ↦ M i (e k)) ∈ p.kernel := by
    intro k
    refine Fin.lastCases ?_ (fun l ↦ ?_) k
    · simpa only [e, Fin.lastCases_last] using hj
    · simpa [e] using h l
  let cols : Fin 4 → p.kernel := fun k ↦ ⟨_, hsub k⟩
  have hcols : LinearIndependent ℂ cols :=
    LinearIndependent.of_comp p.kernel.subtype (hLI.comp e he)
  simpa [p.finrank_kernel] using hcols.fintype_card_le_finrank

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

private theorem coordinateMatrix_update_normal (v x y : Fin 6 → ℂ)
    (n : Fin 3 → Fin 6 → ℂ) (j : Fin 3) (z : Fin 6 → ℂ) :
    (coordinateMatrix v x y n).updateCol (Fin.natAdd 3 j) z =
      coordinateMatrix v x y (Function.update n j z) := by
  ext a b
  refine Fin.addCases (m := 3) (n := 3) (fun l ↦ ?_) (fun l ↦ ?_) b
  · have hne : Fin.castAdd 3 l ≠ Fin.natAdd 3 j := by
      intro he
      have hval := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp only [Matrix.updateCol_ne hne, coordinateMatrix_left]
  · by_cases hl : l = j
    · subst l
      simp only [Fin.natAdd_eq_addNat, Matrix.updateCol_self, coordinateMatrix_right,
        Function.update_self]
    · have hne : l.addNat 3 ≠ j.addNat 3 := by
        simp only [← Fin.natAdd_eq_addNat]
        exact fun he ↦ hl (Fin.natAdd_injective 3 3 he)
      simp only [Fin.natAdd_eq_addNat, Matrix.updateCol_ne hne, coordinateMatrix_right,
        Function.update_of_ne hl]

theorem det_independent_of_normalFrame (x y : p.kernel) (n m : p.NormalFrame) :
    (coordinateMatrix p.vector x y n.vector).det =
      (coordinateMatrix p.vector x y m.vector).det := by
  classical
  let N (s : Finset (Fin 3)) (j : Fin 3) := if j ∈ s then m.vector j else n.vector j
  let M (s : Finset (Fin 3)) := coordinateMatrix p.vector x y (N s)
  have h (s : Finset (Fin 3)) : (M s).det = (M ∅).det := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      let k := Fin.natAdd 3 j
      have hdiff : m.vector j - n.vector j ∈ p.kernel := by
        change Q.derivative p.vector (m.vector j - n.vector j) = 0
        rw [map_sub, m.derivative_vector, n.derivative_vector, sub_self]
      have hupdate (z : Fin 6 → ℂ) : (M s).updateCol k z =
          coordinateMatrix p.vector x y (Function.update (N s) j z) :=
        coordinateMatrix_update_normal _ _ _ _ _ _
      have hinsert : Function.update (N s) j (m.vector j) = N (insert j s) := by
        funext l
        by_cases hl : l = j <;> simp [N, hl]
      have hcurrent : Function.update (N s) j (n.vector j) = N s :=
        by rw [show n.vector j = N s j by simp [N, hj], Function.update_eq_self]
      have hz := p.det_zero_of_four_kernel_columns (M := (M s).updateCol k
        (m.vector j - n.vector j)) j
      have hz' : ((M s).updateCol k (m.vector j - n.vector j)).det = 0 := by
        apply hz
        · intro l
          rw [hupdate]
          simp only [coordinateMatrix_left]
          fin_cases l
          · exact Q.derivative_apply_self p.zero
          · exact x.property
          · exact y.property
        · rw [hupdate]
          simpa only [Fin.natAdd_eq_addNat, coordinateMatrix_right, Function.update_self]
            using hdiff
      have hm : m.vector j = n.vector j + (m.vector j - n.vector j) := by abel
      calc
        (M (insert j s)).det = ((M s).updateCol k (m.vector j)).det := by
          rw [hupdate, hinsert]
        _ = ((M s).updateCol k (n.vector j)).det := by
          rw [hm, Matrix.det_updateCol_add, hz', add_zero]
        _ = (M s).det := by rw [hupdate, hcurrent]
        _ = (M ∅).det := ih
  simpa [M, N] using (h Finset.univ).symm

private def tangentMatrix (v : Fin 6 → ℂ) (x : Fin 2 → Fin 6 → ℂ)
    (n : Fin 3 → Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  coordinateMatrix v (x 0) (x 1) n

private theorem tangentMatrix_update [DecidableEq (Fin 2)] (v : Fin 6 → ℂ) (x : Fin 2 → Fin 6 → ℂ)
    (n : Fin 3 → Fin 6 → ℂ) (i : Fin 2) (z : Fin 6 → ℂ) :
    tangentMatrix v (Function.update x i z) n =
      (tangentMatrix v x n).updateCol (Fin.castAdd 3 i.succ) z := by
  ext a b
  refine Fin.addCases (m := 3) (n := 3) (fun j ↦ ?_) (fun j ↦ ?_) b
  · fin_cases i <;> fin_cases j <;> simp [tangentMatrix] <;> rfl
  · have h : j.addNat 3 ≠ Fin.castAdd 3 i.succ := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_addNat, Fin.val_castAdd, Fin.val_succ] at this
      omega
    simp only [Fin.natAdd_eq_addNat, tangentMatrix, Matrix.updateCol_ne h,
      coordinateMatrix_right]

private theorem exists_linearTangentLift :
    ∃ s : p.Tangent →ₗ[ℂ] p.kernel, ∀ t, p.radialLine.mkQ (s t) = t p.radialVector := by
  obtain ⟨f, hf⟩ := p.radialLine.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.radialLine.mkQ_surjective)
  refine ⟨f.comp (LinearMap.applyₗ p.radialVector), fun t ↦ ?_⟩
  exact DFunLike.congr_fun hf (t p.radialVector)

private noncomputable def tangentLift : p.Tangent →ₗ[ℂ] p.kernel :=
  p.exists_linearTangentLift.choose

private theorem mkQ_tangentLift (t : p.Tangent) :
    p.radialLine.mkQ (p.tangentLift t) = t p.radialVector :=
  p.exists_linearTangentLift.choose_spec t

private noncomputable def chosenNormalFrame : p.NormalFrame :=
  Classical.choice p.exists_normalFrame

private theorem tangentLift_update [DecidableEq (Fin 2)] (t : Fin 2 → p.Tangent) (i : Fin 2)
    (z : p.Tangent) :
    (fun j ↦ (↑(p.tangentLift (Function.update t i z j)) : Fin 6 → ℂ)) =
      Function.update (fun j ↦ (↑(p.tangentLift (t j)) : Fin 6 → ℂ)) i (p.tangentLift z) := by
  funext j
  by_cases h : j = i <;> simp [h]

/-- The alternating projective residue in the ambient coordinate and equation orders. -/
noncomputable def residue : p.Tangent [⋀^Fin 2]→ₗ[ℂ] ℂ where
  toFun t :=
    (tangentMatrix p.vector (fun i ↦ ↑(p.tangentLift (t i))) p.chosenNormalFrame.vector).det
  map_update_add' {_} t i x y := by
    simp only [p.tangentLift_update, map_add, Submodule.coe_add, tangentMatrix_update]
    exact Matrix.det_updateCol_add _ _ _ _
  map_update_smul' {_} t i c x := by
    simp only [p.tangentLift_update, map_smul, Submodule.coe_smul, tangentMatrix_update]
    exact Matrix.det_updateCol_smul _ _ _ _
  map_eq_zero_of_eq' t i j h hij := by
    apply Matrix.det_zero_of_column_eq (i := Fin.castAdd 3 i.succ) (j := Fin.castAdd 3 j.succ)
    · exact fun h ↦ hij (Fin.succ_inj.mp (Fin.castAdd_inj.mp h))
    · intro k
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact congrArg (fun u : p.Tangent ↦ p.tangentLift u |>.val k) h
      · exact congrArg (fun u : p.Tangent ↦ p.tangentLift u |>.val k) h
      · exact (hij rfl).elim

private theorem lift_sub_eq_smul {x y : p.kernel}
    (h : p.radialLine.mkQ x = p.radialLine.mkQ y) :
    ∃ c : ℂ, (x : Fin 6 → ℂ) - (y : Fin 6 → ℂ) = c • p.vector := by
  have hmem := (Submodule.Quotient.eq p.radialLine).mp h
  change (x : Fin 6 → ℂ) - (y : Fin 6 → ℂ) ∈ p.projectivePoint.submodule at hmem
  rw [projectivePoint, Projectivization.submodule_mk] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩

private theorem det_tangentMatrix_update_radial (v : Fin 6 → ℂ) (x : Fin 2 → Fin 6 → ℂ)
    (n : Fin 3 → Fin 6 → ℂ) (i : Fin 2) (c : ℂ) :
    (tangentMatrix v (Function.update x i (x i + c • v)) n).det =
      (tangentMatrix v x n).det := by
  classical
  rw [tangentMatrix_update]
  have hne : (0 : Fin 6) ≠ Fin.castAdd 3 i.succ := by
    fin_cases i <;> decide
  have he : (fun k ↦ tangentMatrix v x n k (Fin.castAdd 3 i.succ)) = x i := by
    fin_cases i <;> rfl
  have hv : (fun k ↦ tangentMatrix v x n k 0) = v := rfl
  have he' : (fun k ↦ tangentMatrix v x n k (Fin.castAdd 3 i.succ) +
      c • tangentMatrix v x n k 0) = x i + c • v := by
    change (fun k ↦ tangentMatrix v x n k (Fin.castAdd 3 i.succ)) +
      c • (fun k ↦ tangentMatrix v x n k 0) = x i + c • v
    rw [he, hv]
  simpa only [he'] using Matrix.det_updateCol_add_smul_self (tangentMatrix v x n) hne.symm c

/-- The residue can be evaluated with any two quotient lifts and any ordered normal lift. -/
theorem residue_eq_coordinateMatrix_det (t : Fin 2 → p.Tangent) (x y : p.kernel)
    (hx : p.radialLine.mkQ x = t 0 p.radialVector)
    (hy : p.radialLine.mkQ y = t 1 p.radialVector) (n : p.NormalFrame) :
    p.residue t = (coordinateMatrix p.vector x y n.vector).det := by
  classical
  obtain ⟨a, ha⟩ := p.lift_sub_eq_smul (hx.trans (p.mkQ_tangentLift (t 0)).symm)
  obtain ⟨b, hb⟩ := p.lift_sub_eq_smul (hy.trans (p.mkQ_tangentLift (t 1)).symm)
  let w : Fin 2 → Fin 6 → ℂ := fun i ↦ ↑(p.tangentLift (t i))
  have hxa : (x : Fin 6 → ℂ) = w 0 + a • p.vector := by
    dsimp [w]
    rw [← ha]
    abel
  have hyb : (y : Fin 6 → ℂ) = w 1 + b • p.vector := by
    dsimp [w]
    rw [← hb]
    abel
  let w' := Function.update w 0 (w 0 + a • p.vector)
  let w'' := Function.update w' 1 (w' 1 + b • p.vector)
  have hfirst : w'' 0 = x := by simp [w'', w', hxa]
  have hsecond : w'' 1 = y := by simp [w'', w', hyb]
  calc
    p.residue t = (tangentMatrix p.vector w p.chosenNormalFrame.vector).det := by
      simp only [residue, AlternatingMap.coe_mk, MultilinearMap.coe_mk, w]
    _ = (tangentMatrix p.vector w' p.chosenNormalFrame.vector).det :=
      (det_tangentMatrix_update_radial _ _ _ _ _).symm
    _ = (tangentMatrix p.vector w'' p.chosenNormalFrame.vector).det :=
      (det_tangentMatrix_update_radial _ _ _ _ _).symm
    _ = (coordinateMatrix p.vector x y p.chosenNormalFrame.vector).det := by
      rw [tangentMatrix, hfirst, hsecond]
    _ = (coordinateMatrix p.vector x y n.vector).det :=
      p.det_independent_of_normalFrame x y _ n

/-- Inserting an ordered pivot vector into the last three slots of a chart's row order. -/
def pivotInclusion (rows : Equiv.Perm (Fin 6)) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun z i := Fin.addCases (fun _ : Fin 3 ↦ 0) z (rows.symm i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    generalize rows.symm i = j
    refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) j
    · simp only [Fin.addCases_left, add_zero]
    · simp only [Fin.addCases_right, Pi.add_apply]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    generalize rows.symm i = j
    refine Fin.addCases (m := 3) (n := 3) (fun b ↦ ?_) (fun b ↦ ?_) j
    · simp only [Fin.addCases_left, smul_zero]
    · simp only [Fin.addCases_right, Pi.smul_apply]

@[simp]
theorem pivotInclusion_left (rows : Equiv.Perm (Fin 6)) (z : Fin 3 → ℂ) (j : Fin 3) :
    pivotInclusion rows z (rows (Fin.castAdd 3 j)) = 0 := by
  simp only [pivotInclusion, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    Fin.addCases_left]

@[simp]
theorem pivotInclusion_right (rows : Equiv.Perm (Fin 6)) (z : Fin 3 → ℂ) (j : Fin 3) :
    pivotInclusion rows z (rows (j.addNat 3)) = z j := by
  rw [← Fin.natAdd_eq_addNat]
  simp only [pivotInclusion, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    Fin.addCases_right]

/-- The actual derivative's ordered three-column pivot minor. -/
noncomputable def pivotMatrix (rows : Equiv.Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Q.derivative p.vector).toLinearMap.comp (pivotInclusion rows)).toMatrix'

theorem pivotMatrix_apply (rows : Equiv.Perm (Fin 6)) (i j : Fin 3) :
    p.pivotMatrix rows i j = Q.derivative p.vector (Pi.single (rows (j.addNat 3)) 1) i := by
  rw [pivotMatrix, LinearMap.toMatrix'_apply]
  change Q.derivative p.vector (pivotInclusion rows (Pi.single j 1)) i = _
  apply congrArg (fun v ↦ Q.derivative p.vector v i)
  funext k
  obtain ⟨k, rfl⟩ := rows.surjective k
  refine Fin.addCases (m := 3) (n := 3) (fun a ↦ ?_) (fun a ↦ ?_) k
  · have hne : Fin.castAdd 3 a ≠ j.addNat 3 := by
      intro he
      have hval := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_addNat] at hval
      omega
    rw [pivotInclusion_left, Pi.single_eq_of_ne (fun he ↦ hne (rows.injective he))]
  · rw [Fin.natAdd_eq_addNat, pivotInclusion_right]
    by_cases he : a = j
    · subst a
      simp only [Pi.single_eq_same]
    · have hne : rows (a.addNat 3) ≠ rows (j.addNat 3) := by
        simp only [← Fin.natAdd_eq_addNat]
        exact fun h ↦ he (Fin.natAdd_injective 3 3 (rows.injective h))
      rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne hne]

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
  obtain ⟨x, hx⟩ := p.radialLine.mkQ_surjective u
  have hrad : p.radialLine.mkQ (p.radialVector : p.kernel) = 0 :=
    (LinearMap.mem_ker.mp (by simpa only [Submodule.ker_mkQ] using p.radialVector.property))
  refine ⟨x - (x : Fin 6 → ℂ) r • (p.radialVector : p.kernel), ?_, ?_⟩
  · rw [map_sub, map_smul, hrad, smul_zero, sub_zero, hx]
  · change (x : Fin 6 → ℂ) r - (x : Fin 6 → ℂ) r * p.vector r = 0
    rw [hr, mul_one, sub_self]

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

private noncomputable def radialEquiv : ℂ ≃ₗ[ℂ] p.radialLine :=
  (LinearEquiv.toSpanNonzeroSingleton ℂ p.kernel _ p.radialVector_ne_zero).trans
    (LinearEquiv.ofEq _ _ p.radialLine_eq_span.symm)

private theorem radialEquiv_one : p.radialEquiv 1 = p.radialVector := by
  refine Subtype.ext ?_
  simp [radialEquiv]

/-- Evaluation on the chosen radial vector identifies tangent homomorphisms with the quotient. -/
noncomputable def tangentEvaluation : p.Tangent ≃ₗ[ℂ] (p.kernel ⧸ p.radialLine) :=
  (p.radialEquiv.symm.arrowCongr (LinearEquiv.refl ℂ _)).trans
    (LinearMap.ringLmapEquivSelf ℂ ℂ _)

@[simp]
theorem tangentEvaluation_apply (t : p.Tangent) :
    p.tangentEvaluation t = t p.radialVector := by
  change t (p.radialEquiv 1) = _
  rw [p.radialEquiv_one]

/-- The chosen radial line and the derivative kernel give a two-dimensional tangent quotient. -/
theorem finrank_tangentQuotient : Module.finrank ℂ (p.kernel ⧸ p.radialLine) = 2 := by
  have h := p.radialLine.finrank_quotient_add_finrank
  have hline := p.radialEquiv.finrank_eq
  rw [p.finrank_kernel] at h
  simp at hline
  omega

private theorem det_coordinateMatrix_ne_zero (x y : p.kernel)
    (n : Fin 3 → Fin 6 → ℂ) (hK : LinearIndependent ℂ (![↑p.radialVector, x, y] : Fin 3 → p.kernel))
    (hn : LinearIndependent ℂ (Submodule.Quotient.mk (p := p.kernel) ∘ n)) :
    (coordinateMatrix p.vector x y n).det ≠ 0 := by
  let cols := Fin.append ![p.vector, (x : Fin 6 → ℂ), (y : Fin 6 → ℂ)] n
  have hLI : LinearIndependent ℂ cols := by
    have hLI' := hK.sumElim_of_quotient n hn
    convert hLI'.comp ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm)
      (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm.injective using 1
    funext k
    refine Fin.addCases (m := 3) (n := 3) (fun i ↦ ?_) (fun i ↦ ?_) k
    · fin_cases i <;> rfl
    · rw [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd]
      exact Fin.append_right _ _ _
  let e := Pi.basisFun ℂ (Fin 6)
  have hdet : IsUnit (e.det cols) :=
    e.is_basis_iff_det.mp ⟨hLI, hLI.span_eq_top_of_card_eq_finrank (by simp)⟩
  rw [e.det_apply] at hdet
  have he : e.toMatrix cols = coordinateMatrix p.vector x y n := by
    ext i j
    exact Pi.basisFun_repr ℂ (Fin 6) (cols j) i
  exact (he ▸ hdet).ne_zero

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
  have hrad : LinearIndependent ℂ (fun _ : Fin 1 ↦ p.radialVector) := by
    have he : (fun _ : Fin 1 ↦ p.radialVector) =
        ((Basis.singleton (Fin 1) ℂ).map p.radialEquiv : Fin 1 → p.radialLine) :=
      funext fun j ↦ by rw [Basis.map_apply, Basis.singleton_apply, p.radialEquiv_one]
    rw [he]
    exact ((Basis.singleton (Fin 1) ℂ).map p.radialEquiv).linearIndependent
  have hxy : p.radialLine.mkQ ∘ (![(x : p.kernel), y] : Fin 2 → p.kernel) = q := by
    funext j
    fin_cases j
    · exact hx
    · exact hy
  have hK : LinearIndependent ℂ (![↑p.radialVector, x, y] : Fin 3 → p.kernel) := by
    have hLI := hrad.sumElim_of_quotient ![x, y] (hxy ▸ q.linearIndependent)
    convert hLI.comp ((finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm)
      (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3).symm.injective using 1
    funext k
    fin_cases k <;> rfl
  let D := (Q.derivative p.vector).toLinearMap
  have hle : p.kernel ≤ LinearMap.ker D := le_rfl
  let Dq := p.kernel.liftQ D hle
  have hn : LinearIndependent ℂ (Submodule.Quotient.mk (p := p.kernel) ∘ n.vector) := by
    apply LinearIndependent.of_comp Dq
    have he : Dq ∘ (Submodule.Quotient.mk (p := p.kernel) ∘ n.vector) = normalBasis := by
      funext k
      change D (n.vector k) = normalBasis k
      exact n.derivative_vector k
    rw [he]
    exact normalBasis.linearIndependent
  exact p.det_coordinateMatrix_ne_zero x y _ hK hn

private theorem coordinateMatrix_map (F : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ))
    (v x y : Fin 6 → ℂ) (n : Fin 3 → Fin 6 → ℂ) :
    coordinateMatrix (F v) (F x) (F y) (fun j ↦ F (n j)) =
      F.toMatrix' * coordinateMatrix v x y n := by
  ext i j
  have h : ((F.toMatrix' * coordinateMatrix v x y n).col j) i =
      F ((coordinateMatrix v x y n).col j) i := by
    rw [Matrix.col_mul_eq_mulVec_col, LinearMap.toMatrix'_mulVec]
  rw [Matrix.col_apply] at h
  rw [h]
  refine Fin.addCases (m := 3) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) j
  · fin_cases k <;> rfl
  · rw [Fin.natAdd_eq_addNat]
    have hn : (coordinateMatrix v x y n).col (k.addNat 3) = n k :=
      funext fun l ↦ coordinateMatrix_right v x y n l k
    rw [coordinateMatrix_right, hn]

private theorem det_coordinateMatrix_change_normals (v x y : Fin 6 → ℂ)
    (N : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) (B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :
    (coordinateMatrix v x y (fun j ↦ N (B (normalBasis j)))).det =
      (coordinateMatrix v x y (fun j ↦ N (normalBasis j))).det * LinearMap.det B := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let M := coordinateMatrix v x y (fun j ↦ N (normalBasis j))
  let M' := coordinateMatrix v x y (fun j ↦ N (B (normalBasis j)))
  have hm : M'.submatrix e e = M.submatrix e e *
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 B.toMatrix' := by
    ext i j
    rcases j with j | j
    · change M' (e i) (Fin.castAdd 3 j) = _
      have hleft : M' (e i) (Fin.castAdd 3 j) = M (e i) (e (Sum.inl j)) := by
        fin_cases j <;> rfl
      rw [hleft]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · change M' (e i) (Fin.natAdd 3 j) = _
      have hl (k : Fin 3) : M (e i) (e (Sum.inr k)) = N (normalBasis k) (e i) := by
        have hk : (e (Sum.inr k) : Fin 6) = k.addNat 3 := Fin.natAdd_eq_addNat 3 k
        rw [hk]
        exact coordinateMatrix_right _ _ _ _ _ _
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, hl]
      dsimp only [M']
      rw [Fin.natAdd_eq_addNat, coordinateMatrix_right]
      rw [← normalBasis.sum_repr (B (normalBasis j)), map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm]
      simp only [LinearMap.toMatrix'_apply, normalBasis, Pi.basisFun_repr, Pi.basisFun_apply]
  change M'.det = M.det * _
  rw [← Matrix.det_submatrix_equiv_self e M', hm, Matrix.det_mul,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix']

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
    p.kernel.map (A : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)) = (p.map A C h).kernel := by
  ext z
  change (∃ w, w ∈ p.kernel ∧ A w = z) ↔ z ∈ (p.map A C h).kernel
  obtain ⟨z, rfl⟩ := A.surjective z
  simp only [A.injective.eq_iff, exists_eq_right]
  change Q.derivative p.vector z = 0 ↔ Q'.derivative (A p.vector) (A z) = 0
  rw [p.derivative_map_apply A C h, map_eq_zero_iff C C.injective]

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
  have hN : (Q.derivative p.vector).toLinearMap.comp N = LinearMap.id := by
    apply normalBasis.ext
    intro j
    change Q.derivative p.vector (N (normalBasis j)) = normalBasis j
    rw [show N (normalBasis j) = n.vector j by exact normalBasis.constr_basis ℂ n.vector j]
    exact n.derivative_vector j
  let n' : (p.map A C h).NormalFrame := {
    vector := fun j ↦ A (N (C.symm (normalBasis j)))
    derivative_vector := fun j ↦ by
      change Q'.derivative (A p.vector) (A (N (C.symm (normalBasis j)))) = _
      rw [p.derivative_map_apply A C h]
      have hh := DFunLike.congr_fun hN (C.symm (normalBasis j))
      change Q.derivative p.vector (N (C.symm (normalBasis j))) = _ at hh
      rw [hh, LinearMap.id_apply, C.apply_symm_apply] }
  let x := p.tangentLift (t 0)
  let y := p.tangentLift (t 1)
  rw [(p.map A C h).residue_eq_coordinateMatrix_det _
    (p.mapKernel A C h x) (p.mapKernel A C h y)
    (p.mapTangent_lift A C h _ _ (p.mkQ_tangentLift _))
    (p.mapTangent_lift A C h _ _ (p.mkQ_tangentLift _)) n']
  let F : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) := A
  let B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := C.symm
  change (coordinateMatrix (F p.vector) (F x.val) (F y.val)
      (fun j ↦ F (N (B (normalBasis j))))).det = _
  rw [coordinateMatrix_map F, Matrix.det_mul,
    LinearMap.det_toMatrix', det_coordinateMatrix_change_normals p.vector x y N B]
  have hcols : (fun j ↦ N (normalBasis j)) = n.vector :=
    funext fun j ↦ normalBasis.constr_basis ℂ n.vector j
  rw [hcols, ← p.residue_eq_coordinateMatrix_det t x y
    (p.mkQ_tangentLift _) (p.mkQ_tangentLift _) n]
  change (A : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)).det *
    (p.residue t * (C.symm : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)).det) = _
  rw [← LinearEquiv.coe_det, ← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val]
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
  let d : Fin 6 → (Fin 6 → ℂ) →L[ℂ] ℂ := fun k ↦
    a j k • (2 • z k) • (ContinuousLinearMap.proj k : (Fin 6 → ℂ) →L[ℂ] ℂ)
  have hj (k : Fin 6) : HasFDerivAt (fun u : Fin 6 → ℂ ↦ a j k * u k ^ 2) (d k) z := by
    have h := ((hasFDerivAt_apply (𝕜 := ℂ) k z).pow 2).const_mul (a j k)
    simpa only [d, Nat.reduceSub, pow_one] using h
  have hsum : HasFDerivAt (fun u : Fin 6 → ℂ ↦ ∑ k, a j k * u k ^ 2)
      (∑ k, d k) z := HasFDerivAt.sum (u := Finset.univ) (fun k _ ↦ hj k)
  have he : (fun u : Fin 6 → ℂ ↦ (diagonal a).eval u j) =
      fun u ↦ ∑ k, a j k * u k ^ 2 := funext fun u ↦ diagonal_eval a u j
  have hactual := (hasFDerivAt_pi'.mp ((diagonal a).hasFDerivAt_eval z)) j
  rw [he] at hactual
  have h := DFunLike.congr_fun (hactual.unique hsum) w
  change (diagonal a).derivative z w j = (∑ k, d k) w at h
  rw [h]
  simp [d,
    ContinuousLinearMap.proj_apply, smul_eq_mul, two_mul]

end QuadricSystem

/-- Negate the coordinates indexed by the given set of ambient coordinates. -/
noncomputable def coordinateSign (s : Finset (Fin 6)) : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) :=
  LinearEquiv.piCongrRight fun k ↦ LinearEquiv.smulOfNeZero ℂ ℂ
    (if k ∈ s then -1 else 1) (by split <;> simp)

@[simp]
theorem coordinateSign_apply (s : Finset (Fin 6)) (z : Fin 6 → ℂ) (k : Fin 6) :
    coordinateSign s z k = if k ∈ s then -z k else z k := by
  by_cases h : k ∈ s <;> simp [coordinateSign, h]

theorem coordinateSign_det (s : Finset (Fin 6)) :
    ((LinearEquiv.det (coordinateSign s)) : ℂ) = (-1) ^ s.card := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  have he : (coordinateSign s : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ)).toMatrix' =
      Matrix.diagonal (fun j : Fin 6 ↦ if j ∈ s then (-1 : ℂ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change coordinateSign s (Pi.single j 1) i = _
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij, Matrix.diagonal_apply_ne]
  rw [he, Matrix.det_diagonal]
  simp

theorem diagonal_eval_coordinateSign (a : Fin 3 → Fin 6 → ℂ)
    (s : Finset (Fin 6)) (z : Fin 6 → ℂ) :
    (QuadricSystem.diagonal a).eval (coordinateSign s z) =
      (LinearEquiv.refl ℂ (Fin 3 → ℂ)) ((QuadricSystem.diagonal a).eval z) := by
  funext j
  simp only [LinearEquiv.refl_apply, QuadricSystem.diagonal_eval, coordinateSign_apply]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

/-- Negating any three ambient coordinates of diagonal quadrics negates the
residue on the induced projective tangent. -/
theorem diagonal_sign_residue (a : Fin 3 → Fin 6 → ℂ) (s : Finset (Fin 6)) (hs : s.card = 3)
    (p : RegularPoint (QuadricSystem.diagonal a)) (t : Fin 2 → p.Tangent) :
    (p.map (coordinateSign s) (LinearEquiv.refl ℂ _) (diagonal_eval_coordinateSign a s)).residue
      (fun i ↦ p.mapTangent (coordinateSign s) (LinearEquiv.refl ℂ _)
        (diagonal_eval_coordinateSign a s) (t i)) = -p.residue t := by
  rw [p.map_residue, coordinateSign_det, hs, LinearEquiv.det_refl]
  norm_num

end TauCeti.AlgebraicGeometry.EnriquesSurface
