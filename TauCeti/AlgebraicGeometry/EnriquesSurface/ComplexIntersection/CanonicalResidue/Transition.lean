/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicGeometry.EnriquesSurface.ComplexIntersection.CanonicalResidue.Local
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Chart transitions and holomorphic gluing for the Enriques residue

This file proves projective-chart independence of the native local residue and bundles the
resulting nowhere-zero holomorphic canonical section.
-/

open Set MvPolynomial Bundle
open scoped Manifold LinearAlgebra.Projectivization ContDiff

namespace TauCeti.AlgebraicGeometry.EnriquesSurface

public section

private theorem fderiv_inv_apply (z : Fin 5 → ℂ) (p : Fin 5) (hp : z p ≠ 0) :
    fderiv ℂ (fun w : Fin 5 → ℂ ↦ (w p)⁻¹) z =
      (ContinuousLinearMap.toSpanSingleton ℂ (-(z p ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj p) := by
  simpa [Function.comp_def] using
    ((hasFDerivAt_inv hp).comp z (hasFDerivAt_apply p z)).fderiv

private theorem fderiv_apply_mul_inv (z : Fin 5 → ℂ) (j p : Fin 5) (hp : z p ≠ 0) :
    fderiv ℂ (fun w : Fin 5 → ℂ ↦ w j * (w p)⁻¹) z =
      z j • ((ContinuousLinearMap.toSpanSingleton ℂ (-(z p ^ 2)⁻¹)).comp
        (ContinuousLinearMap.proj p)) +
      (z p)⁻¹ • ContinuousLinearMap.proj j := by
  change fderiv ℂ ((fun w : Fin 5 → ℂ ↦ w j) * (fun w ↦ (w p)⁻¹)) z = _
  exact ((hasFDerivAt_apply j z).mul
    ((hasFDerivAt_inv hp).comp z (hasFDerivAt_apply p z))).fderiv

@[simp] private theorem castPred_two (h : (2 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred 2 h = (2 : Fin 5) := by ext; rfl

@[simp] private theorem castPred_three (h : (3 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred 3 h = (3 : Fin 5) := by ext; rfl

@[simp] private theorem castPred_four (h : (4 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred 4 h = (4 : Fin 5) := by ext; rfl

local macro "finish_affine_transition_row" hs:term ", " z:term : tactic =>
  `(tactic| (
  all_goals simp [Fin.insertNth, Fin.succAboveCases, Fin.succAbove] at *
  all_goals rw [fderiv_pi (fun k ↦ by
    fin_cases k <;> simp [Fin.insertNth, Fin.succAboveCases, Fin.succAbove] at * <;> fun_prop)]
  all_goals rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin 5))]
  all_goals simp only [Matrix.det_succ_row_zero]
  all_goals simp only [div_eq_mul_inv]
  all_goals simp [Fin.sum_univ_succ, Fin.insertNth,
    Fin.succAboveCases, Fin.succAbove] at *
  all_goals first
    | (have hmul := fun j ↦ fderiv_apply_mul_inv $z j 0 $hs
       rw [hmul]
       repeat rw [hmul]
       rw [fderiv_inv_apply $z 0 $hs])
    | (have hmul := fun j ↦ fderiv_apply_mul_inv $z j 1 $hs
       rw [hmul]
       repeat rw [hmul]
       rw [fderiv_inv_apply $z 1 $hs])
    | (have hmul := fun j ↦ fderiv_apply_mul_inv $z j 2 $hs
       rw [hmul]
       repeat rw [hmul]
       rw [fderiv_inv_apply $z 2 $hs])
    | (have hmul := fun j ↦ fderiv_apply_mul_inv $z j 3 $hs
       rw [hmul]
       repeat rw [hmul]
       rw [fderiv_inv_apply $z 3 $hs])
    | (have hmul := fun j ↦ fderiv_apply_mul_inv $z j 4 $hs
       rw [hmul]
       repeat rw [hmul]
       rw [fderiv_inv_apply $z 4 $hs])
  all_goals simp [projectiveVolumeSign] at *
  all_goals field_simp))

/- The finite chart calculation is split by ordered chart pair so every declaration stays
within the repository's default heartbeat budget. -/
local macro "declare_affine_transition_pair " name:ident " : " r:term ", " s:term : command =>
  `(private theorem $name (z : Fin 5 → ℂ)
      (hs : ($r : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z ($s : Fin 6) ≠ 0) :
      LinearMap.det
          (fderiv ℂ ((Projectivization.affineChart ($r : Fin 6)).symm.trans
            (Projectivization.affineChart ($s : Fin 6))) z).toLinearMap =
        projectiveVolumeSign ($r : Fin 6) * projectiveVolumeSign ($s : Fin 6) *
          (($r : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z ($s : Fin 6))⁻¹ ^ 6 := by
    rw [show ⇑((Projectivization.affineChart (K := ℂ) ($r : Fin 6)).symm.trans
        (Projectivization.affineChart ($s : Fin 6))) = fun z k ↦
          ($r : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z (($s : Fin 6).succAbove k) /
            ($r : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z ($s : Fin 6) by
      funext z k
      exact congrFun
        (Projectivization.affineChart_symm_trans_apply ($r : Fin 6) ($s : Fin 6) z) k]
    finish_affine_transition_row hs, z)

declare_affine_transition_pair det_transition_0_1 : 0, 1
declare_affine_transition_pair det_transition_0_2 : 0, 2
declare_affine_transition_pair det_transition_0_3 : 0, 3
declare_affine_transition_pair det_transition_0_4 : 0, 4
declare_affine_transition_pair det_transition_0_5 : 0, 5
declare_affine_transition_pair det_transition_1_0 : 1, 0
declare_affine_transition_pair det_transition_1_2 : 1, 2
declare_affine_transition_pair det_transition_1_3 : 1, 3
declare_affine_transition_pair det_transition_1_4 : 1, 4
declare_affine_transition_pair det_transition_1_5 : 1, 5
declare_affine_transition_pair det_transition_2_0 : 2, 0
declare_affine_transition_pair det_transition_2_1 : 2, 1
declare_affine_transition_pair det_transition_2_3 : 2, 3
declare_affine_transition_pair det_transition_2_4 : 2, 4
declare_affine_transition_pair det_transition_2_5 : 2, 5
declare_affine_transition_pair det_transition_3_0 : 3, 0
declare_affine_transition_pair det_transition_3_1 : 3, 1
declare_affine_transition_pair det_transition_3_2 : 3, 2
declare_affine_transition_pair det_transition_3_4 : 3, 4
declare_affine_transition_pair det_transition_3_5 : 3, 5
declare_affine_transition_pair det_transition_4_0 : 4, 0
declare_affine_transition_pair det_transition_4_1 : 4, 1
declare_affine_transition_pair det_transition_4_2 : 4, 2
declare_affine_transition_pair det_transition_4_3 : 4, 3
declare_affine_transition_pair det_transition_4_5 : 4, 5
declare_affine_transition_pair det_transition_5_0 : 5, 0
declare_affine_transition_pair det_transition_5_1 : 5, 1
declare_affine_transition_pair det_transition_5_2 : 5, 2
declare_affine_transition_pair det_transition_5_3 : 5, 3
declare_affine_transition_pair det_transition_5_4 : 5, 4

private theorem det_fderiv_affineChart_transition_row_zero (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (0 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (0 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (0 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 0 * projectiveVolumeSign s *
        ((0 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact (hrs rfl).elim
  · exact det_transition_0_1 z hs
  · exact det_transition_0_2 z hs
  · exact det_transition_0_3 z hs
  · exact det_transition_0_4 z hs
  · exact det_transition_0_5 z hs

private theorem det_fderiv_affineChart_transition_row_one (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (1 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (1 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (1 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 1 * projectiveVolumeSign s *
        ((1 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact det_transition_1_0 z hs
  · exact (hrs rfl).elim
  · exact det_transition_1_2 z hs
  · exact det_transition_1_3 z hs
  · exact det_transition_1_4 z hs
  · exact det_transition_1_5 z hs

private theorem det_fderiv_affineChart_transition_row_two (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (2 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (2 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (2 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 2 * projectiveVolumeSign s *
        ((2 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact det_transition_2_0 z hs
  · exact det_transition_2_1 z hs
  · exact (hrs rfl).elim
  · exact det_transition_2_3 z hs
  · exact det_transition_2_4 z hs
  · exact det_transition_2_5 z hs

private theorem det_fderiv_affineChart_transition_row_three (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (3 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (3 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (3 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 3 * projectiveVolumeSign s *
        ((3 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact det_transition_3_0 z hs
  · exact det_transition_3_1 z hs
  · exact det_transition_3_2 z hs
  · exact (hrs rfl).elim
  · exact det_transition_3_4 z hs
  · exact det_transition_3_5 z hs

private theorem det_fderiv_affineChart_transition_row_four (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (4 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (4 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (4 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 4 * projectiveVolumeSign s *
        ((4 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact det_transition_4_0 z hs
  · exact det_transition_4_1 z hs
  · exact det_transition_4_2 z hs
  · exact det_transition_4_3 z hs
  · exact (hrs rfl).elim
  · exact det_transition_4_5 z hs

private theorem det_fderiv_affineChart_transition_row_five (s : Fin 6) (z : Fin 5 → ℂ)
    (hs : (5 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hrs : (5 : Fin 6) ≠ s) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart (5 : Fin 6)).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign 5 * projectiveVolumeSign s *
        ((5 : Fin 6).insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  fin_cases s
  · exact det_transition_5_0 z hs
  · exact det_transition_5_1 z hs
  · exact det_transition_5_2 z hs
  · exact det_transition_5_3 z hs
  · exact det_transition_5_4 z hs
  · exact (hrs rfl).elim

/-- The Jacobian determinant of a standard projective chart transition.  Besides the sixth
power of the new normalizing coordinate, this records both ordered projective-volume signs. -/
theorem det_fderiv_affineChart_transition (r s : Fin 6) (z : Fin 5 → ℂ)
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) :
    LinearMap.det
        (fderiv ℂ ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s)) z).toLinearMap =
      projectiveVolumeSign r * projectiveVolumeSign s *
        (r.insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 6 := by
  by_cases hrs : r = s
  · subst s
    have heq : ⇑((Projectivization.affineChart (K := ℂ) r).symm.trans
        (Projectivization.affineChart r)) = id := by
      funext w i
      rw [Projectivization.affineChart_symm_trans_apply]
      fin_cases r <;> fin_cases i <;>
        simp [Fin.insertNth, Fin.succAboveCases, Fin.succAbove]
    rw [heq]
    fin_cases r <;> norm_num [projectiveVolumeSign, Fin.insertNth]
  fin_cases r
  · exact det_fderiv_affineChart_transition_row_zero s z hs hrs
  · exact det_fderiv_affineChart_transition_row_one s z hs hrs
  · exact det_fderiv_affineChart_transition_row_two s z hs hrs
  · exact det_fderiv_affineChart_transition_row_three s z hs hrs
  · exact det_fderiv_affineChart_transition_row_four s z hs hrs
  · exact det_fderiv_affineChart_transition_row_five s z hs hrs

/-- On overlap of standard charts, every row of the derivative scales by the inverse square
of the new normalized homogeneous coordinate. -/
theorem fderiv_affineEquations_transition (r s : Fin 6) {z : Fin 5 → ℂ}
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0) (hz : affineEquations r z = 0) :
    (fderiv ℂ (affineEquations s)
        ((Projectivization.affineChart r).symm.trans (Projectivization.affineChart s) z)).comp
      (fderiv ℂ ((Projectivization.affineChart r).symm.trans
        (Projectivization.affineChart s)) z) =
      ContinuousLinearMap.pi (fun j ↦ (r.insertNth (α := fun _ ↦ ℂ) 1 z s)⁻¹ ^ 2 •
        (ContinuousLinearMap.proj j).comp (fderiv ℂ (affineEquations r) z)) := by
  simpa only [affineEquations]
  using TauCeti.fderiv_eval_dehomogenize_transition r s
    TauCeti.isHomogeneous_enriquesQuadric hs (fun j ↦ congrFun hz j)

/-- The ambient affine representatives of a native tangent vector are related by the
derivative of the standard projective chart transition. -/
theorem affineTangentMap_transition (r s : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hs : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen s) :
    affineTangentMap s x =
      (fderiv ℂ ((Projectivization.affineChart r).symm.trans
        (Projectivization.affineChart s)) (Projectivization.affineChart r x)).comp
          (affineTangentMap r x) := by
  let hR : Cover → (Fin 5 → ℂ) :=
    fun y ↦ Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))
  let hS : Cover → (Fin 5 → ℂ) :=
    fun y ↦ Projectivization.affineChart s (y : ℙ ℂ (Fin 6 → ℂ))
  let T := (Projectivization.affineChart (K := ℂ) r).symm.trans
    (Projectivization.affineChart s)
  have heq : hS =ᶠ[nhds x] T ∘ hR := by
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)] with y hy
    change Projectivization.affineChart s (y : ℙ ℂ (Fin 6 → ℂ)) =
      Projectivization.affineChart s
        ((Projectivization.affineChart r).symm
          (Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))))
    exact congrArg (Projectivization.affineChart s)
      ((Projectivization.affineChart r).left_inv
        (by rwa [Projectivization.affineChart_source])).symm
  have hRdiff : MDifferentiableAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) hR x := by
    exact (((Projectivization.contMDiffOn_affineChart r 1).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).mdifferentiableAt one_ne_zero).comp x
        ((isSmoothEmbedding_subtypeVal_cover 1).contMDiff.mdifferentiableAt one_ne_zero)
  have hcoord : r.insertNth (α := fun _ ↦ ℂ) 1
      (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ))) s ≠ 0 := by
    rw [← Projectivization.rep_div_rep_eq_insertNth_affineChart s hr]
    exact div_ne_zero ((Projectivization.mem_affineOpen_iff s _).1 hs)
      ((Projectivization.mem_affineOpen_iff r _).1 hr)
  have hinsert : ContDiff ℂ 1
      (fun z : Fin 5 → ℂ ↦ r.insertNth (α := fun _ ↦ ℂ) 1 z) :=
    (contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) r contDiff_id
  have hne : ∀ᶠ z in nhds (hR x), r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0 :=
    (contDiff_pi.mp hinsert s).continuous.continuousAt.eventually_ne hcoord
  have hTdiff : DifferentiableAt ℂ T (hR x) :=
    ((Projectivization.contDiffOn_affineChart_symm_trans r s 1).contDiffAt
      (by rwa [Projectivization.affineChart_symm_trans_source])).differentiableAt_one
  have hd :
      mvfderiv 𝓘(ℂ, CoverModel) hS x =
        mvfderiv 𝓘(ℂ, CoverModel) (T ∘ hR) x :=
    heq.mvfderiv_eq
  change mvfderiv 𝓘(ℂ, CoverModel) hS x =
    (fderiv ℂ T (hR x)).comp (mvfderiv 𝓘(ℂ, CoverModel) hR x)
  rw [hd, mvfderiv_comp x
      hTdiff.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hRdiff,
    mvfderiv_eq_fderiv]
  rfl


theorem det_affineCoordinateMatrix_map (L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
    (u : Fin 2 → Fin 5 → ℂ) (n : Fin 3 → Fin 5 → ℂ) :
    (affineCoordinateMatrix (fun i ↦ L (u i)) (fun j ↦ L (n j))).det =
      LinearMap.det L * (affineCoordinateMatrix u n).det := by
  have hmatrix :
      affineCoordinateMatrix (fun i ↦ L (u i)) (fun j ↦ L (n j)) =
        LinearMap.toMatrix' L * affineCoordinateMatrix u n := by
    ext i j
    refine Fin.addCases (m := 3) (n := 2) (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [affineCoordinateMatrix_normal, Matrix.mul_apply]
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (LinearMap.toMatrix'_mulVec L (n k)).symm i
    · simp only [affineCoordinateMatrix_tangent, Matrix.mul_apply]
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (LinearMap.toMatrix'_mulVec L (u k)).symm i
  rw [hmatrix, Matrix.det_mul, LinearMap.det_toMatrix']

theorem det_affineCoordinateMatrix_smul_normal (c : ℂ)
    (u : Fin 2 → Fin 5 → ℂ) (n : Fin 3 → Fin 5 → ℂ) :
    (affineCoordinateMatrix u (fun j ↦ c • n j)).det =
      c ^ 3 * (affineCoordinateMatrix u n).det := by
  let d : Fin 5 → ℂ := ![c, c, c, 1, 1]
  have hmatrix : affineCoordinateMatrix u (fun j ↦ c • n j) =
      Matrix.of fun i j ↦ d j * affineCoordinateMatrix u n i j := by
    ext i j
    refine Fin.addCases (m := 3) (n := 2) (fun k ↦ ?_) (fun k ↦ ?_) j
    · have hd : d (Fin.castAdd 2 k) = c := by fin_cases k <;> rfl
      simp only [Matrix.of_apply, affineCoordinateMatrix_normal]
      rw [hd]
      rfl
    · have hd : d (Fin.natAdd 3 k) = 1 := by fin_cases k <;> rfl
      simp only [Matrix.of_apply, affineCoordinateMatrix_tangent]
      rw [hd, one_mul]
  rw [hmatrix, Matrix.det_mul_row]
  congr 1
  simp [d, Fin.prod_univ_succ]
  ring

theorem localResidueFormTwo_apply_eq_det (r : Fin 6) (p : PivotSet) (x : Cover)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (v : Fin 2 → TangentSpace 𝓘(ℂ, CoverModel) x) :
    localResidueFormTwo r p x v =
      projectiveVolumeSign r *
        (affineCoordinateMatrix (affineTangentMap r x ∘ v)
          (pivotNormalFrame r (Projectivization.affineChart r x) p hp).vector).det := by
  rw [det_affineCoordinateMatrix_pivotNormalFrame]
  simp only [localResidueFormTwo, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_apply, smul_eq_mul, Function.comp_def, localResidueCoefficient]
  ring

theorem affineJacobian_transition_normal (r s : Fin 6) (z : Fin 5 → ℂ)
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0)
    (hz : affineEquations r z = 0) (n : AffineNormalFrame r z) (j : Fin 3) :
    (affineJacobian s
        ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s) z)).mulVec
      ((r.insertNth (α := fun _ ↦ ℂ) 1 z s) ^ 2 •
        fderiv ℂ ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s)) z (n.vector j)) =
      (Pi.basisFun ℂ (Fin 3)) j := by
  let T := (Projectivization.affineChart (K := ℂ) r).symm.trans
    (Projectivization.affineChart s)
  let c := r.insertNth (α := fun _ ↦ ℂ) 1 z s
  have hrderiv : fderiv ℂ (affineEquations r) z (n.vector j) =
      (Pi.basisFun ℂ (Fin 3)) j := by
    have hmatrix := congrArg
      (fun L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦ L (n.vector j))
      (fderiv_affineEquations_toLinearMap r z)
    exact hmatrix.trans (n.jacobian_vector j)
  have hsderiv : fderiv ℂ (affineEquations s) (T z)
      (fderiv ℂ T z (n.vector j)) =
        fun i ↦ c⁻¹ ^ 2 * (Pi.basisFun ℂ (Fin 3)) j i := by
    have h := congrArg
      (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 3 → ℂ) ↦ L (n.vector j))
      (fderiv_affineEquations_transition r s hs hz)
    simpa [T, c, hrderiv, Pi.smul_apply, smul_eq_mul, inv_pow] using h
  have hscaled : fderiv ℂ (affineEquations s) (T z)
      (c ^ 2 • fderiv ℂ T z (n.vector j)) =
        (Pi.basisFun ℂ (Fin 3)) j := by
    rw [map_smul, hsderiv]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [c, hs]
  have hmatrix := congrArg
    (fun L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
      L (c ^ 2 • fderiv ℂ T z (n.vector j)))
    (fderiv_affineEquations_toLinearMap s (T z))
  exact hmatrix.symm.trans hscaled

/-- Transport an affine normal frame from chart `r` to chart `s`: push it forward along the
chart transition and rescale by the square of the `s`-th homogeneous coordinate. -/
noncomputable def transitionNormalFrame (r s : Fin 6) (z : Fin 5 → ℂ)
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0)
    (hz : affineEquations r z = 0) (n : AffineNormalFrame r z) :
    AffineNormalFrame s
      ((Projectivization.affineChart r).symm.trans
        (Projectivization.affineChart s) z) where
  vector j := (r.insertNth (α := fun _ ↦ ℂ) 1 z s) ^ 2 •
    fderiv ℂ ((Projectivization.affineChart r).symm.trans
      (Projectivization.affineChart s)) z (n.vector j)
  jacobian_vector j := affineJacobian_transition_normal r s z hs hz n j

theorem det_affineCoordinateMatrix_transition (r s : Fin 6) (z : Fin 5 → ℂ)
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0)
    (hz : affineEquations r z = 0) (n : AffineNormalFrame r z)
    (u : Fin 2 → Fin 5 → ℂ) :
    (affineCoordinateMatrix
      (fun k ↦ fderiv ℂ ((Projectivization.affineChart r).symm.trans
        (Projectivization.affineChart s)) z (u k))
      (transitionNormalFrame r s z hs hz n).vector).det =
        (r.insertNth (α := fun _ ↦ ℂ) 1 z s) ^ 6 *
          LinearMap.det
            (fderiv ℂ ((Projectivization.affineChart r).symm.trans
              (Projectivization.affineChart s)) z).toLinearMap *
          (affineCoordinateMatrix u n.vector).det := by
  have hmap :
      (affineCoordinateMatrix
        (fun k ↦ fderiv ℂ ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s)) z (u k))
        (fun j ↦ fderiv ℂ ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s)) z (n.vector j))).det =
        LinearMap.det
          (fderiv ℂ ((Projectivization.affineChart r).symm.trans
            (Projectivization.affineChart s)) z).toLinearMap *
          (affineCoordinateMatrix u n.vector).det := by
    simpa using det_affineCoordinateMatrix_map
      (fderiv ℂ ((Projectivization.affineChart r).symm.trans
        (Projectivization.affineChart s)) z).toLinearMap u n.vector
  rw [show (transitionNormalFrame r s z hs hz n).vector =
      fun j ↦ (r.insertNth (α := fun _ ↦ ℂ) 1 z s) ^ 2 •
        fderiv ℂ ((Projectivization.affineChart r).symm.trans
          (Projectivization.affineChart s)) z (n.vector j) from rfl,
    det_affineCoordinateMatrix_smul_normal,
    hmap]
  ring

theorem projectiveVolumeSign_mul_det_transition (r s : Fin 6) (z : Fin 5 → ℂ)
    (hs : r.insertNth (α := fun _ ↦ ℂ) 1 z s ≠ 0)
    (hz : affineEquations r z = 0) (n : AffineNormalFrame r z)
    (u : Fin 2 → Fin 5 → ℂ) :
    projectiveVolumeSign s *
        (affineCoordinateMatrix
          (fun k ↦ fderiv ℂ ((Projectivization.affineChart r).symm.trans
            (Projectivization.affineChart s)) z (u k))
          (transitionNormalFrame r s z hs hz n).vector).det =
      projectiveVolumeSign r * (affineCoordinateMatrix u n.vector).det := by
  rw [det_affineCoordinateMatrix_transition r s z hs hz n u,
    det_fderiv_affineChart_transition r s z hs]
  have hsign (t : Fin 6) : projectiveVolumeSign t * projectiveVolumeSign t = 1 := by
    fin_cases t <;> norm_num [projectiveVolumeSign]
  field_simp [hs]
  rw [pow_two, hsign s]
  ring

theorem affineJacobian_affineTangentMap_eq_zero (r : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (v : TangentSpace 𝓘(ℂ, CoverModel) x) :
    (affineJacobian r (Projectivization.affineChart r x)).mulVec
      (affineTangentMap r x v) = 0 := by
  have hzero := congrArg
    (fun L : TangentSpace 𝓘(ℂ, CoverModel) x →L[ℂ] (Fin 3 → ℂ) ↦ L v)
    (fderiv_affineEquations_comp_affineTangentMap_eq_zero r x hr)
  have hmatrix := congrArg
    (fun L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦ L (affineTangentMap r x v))
    (fderiv_affineEquations_toLinearMap r (Projectivization.affineChart r x))
  change fderiv ℂ (affineEquations r) (Projectivization.affineChart r x)
    (affineTangentMap r x v) = 0 at hzero
  exact hmatrix.symm.trans hzero

theorem localResidueFormTwo_chart_independent (r s : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hs : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen s)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor s (Projectivization.affineChart s x) q ≠ 0) :
    localResidueFormTwo r p x = localResidueFormTwo s q x := by
  ext v
  let z := Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ))
  let w := Projectivization.affineChart s (x : ℙ ℂ (Fin 6 → ℂ))
  let T := (Projectivization.affineChart (K := ℂ) r).symm.trans
    (Projectivization.affineChart s)
  let c := r.insertNth (α := fun _ ↦ ℂ) 1 z s
  let uR : Fin 2 → Fin 5 → ℂ := affineTangentMap r x ∘ v
  let uS : Fin 2 → Fin 5 → ℂ := affineTangentMap s x ∘ v
  let nR := pivotNormalFrame r z p hp
  have hc : c ≠ 0 := by
    change r.insertNth (α := fun _ ↦ ℂ) 1
      (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ))) s ≠ 0
    rw [← Projectivization.rep_div_rep_eq_insertNth_affineChart s hr]
    exact div_ne_zero ((Projectivization.mem_affineOpen_iff s _).1 hs)
      ((Projectivization.mem_affineOpen_iff r _).1 hr)
  have hz : affineEquations r z = 0 := by
    exact funext ((TauCeti.mem_complexProjectiveZeroLocus_iff_eval_affineChart
      TauCeti.isHomogeneous_enriquesQuadric hr).1
        (TauCeti.enriquesZeroSet_eq ▸ x.property))
  have hw : T z = w := by
    change Projectivization.affineChart s
        ((Projectivization.affineChart r).symm
          (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ)))) =
      Projectivization.affineChart s (x : ℙ ℂ (Fin 6 → ℂ))
    exact congrArg (Projectivization.affineChart s)
      ((Projectivization.affineChart r).left_inv
        (by rwa [Projectivization.affineChart_source]))
  let nS := transitionNormalFrame r s z hc hz nR
  have hu : uS = fun k ↦ fderiv ℂ T z (uR k) := by
    funext k
    exact DFunLike.congr_fun (affineTangentMap_transition r s x hr hs) (v k)
  have huS : ∀ k, (affineJacobian s w).mulVec (uS k) = 0 := by
    intro k
    simpa [w, uS] using affineJacobian_affineTangentMap_eq_zero s x hs (v k)
  let nSw : AffineNormalFrame s w :=
    { vector := nS.vector
      jacobian_vector := fun j ↦ by
        rw [← hw]
        exact nS.jacobian_vector j }
  have hframe :
      (affineCoordinateMatrix uS (pivotNormalFrame s w q hq).vector).det =
        (affineCoordinateMatrix uS nS.vector).det := by
    simpa [nSw] using
      det_affineCoordinateMatrix_independent_normalFrame s w
        (surjective_affineJacobian s x hs) uS huS
        (pivotNormalFrame s w q hq) nSw
  have hscalar :
      projectiveVolumeSign s * (affineCoordinateMatrix uS nS.vector).det =
        projectiveVolumeSign r * (affineCoordinateMatrix uR nR.vector).det := by
    change projectiveVolumeSign s *
        (affineCoordinateMatrix uS
          (transitionNormalFrame r s z hc hz nR).vector).det =
      projectiveVolumeSign r * (affineCoordinateMatrix uR nR.vector).det
    rw [hu]
    exact projectiveVolumeSign_mul_det_transition r s z hc hz nR uR
  rw [localResidueFormTwo_apply_eq_det r p x hp v,
    localResidueFormTwo_apply_eq_det s q x hq v,
    hframe]
  exact hscalar.symm

/-- Every pair of valid chart/pivot formulas gives the same element of the native canonical
fibre. -/
theorem localResidueForm_chart_independent (r s : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hs : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen s)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor s (Projectivization.affineChart s x) q ≠ 0) :
    localResidueForm r p x = localResidueForm s q x := by
  exact congrArg (residueDegreeEquiv x)
    (localResidueFormTwo_chart_independent r s p q x hr hs hp hq)

/-- At a native cover point, every two nonsingular increasing pivots in the same normalized
projective chart define the same degree-two residue. This is the same-chart case of
`localResidueFormTwo_chart_independent`. -/
theorem localResidueFormTwo_pivot_independent (r : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor r (Projectivization.affineChart r x) q ≠ 0) :
    localResidueFormTwo r p x = localResidueFormTwo r q x :=
  localResidueFormTwo_chart_independent r r p q x hr hr hp hq

/-- Pivot independence on the actual native canonical fibre. This is the same-chart case of
`localResidueForm_chart_independent`. -/
theorem localResidueForm_pivot_independent (r : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor r (Projectivization.affineChart r x) q ≠ 0) :
    localResidueForm r p x = localResidueForm r q x :=
  localResidueForm_chart_independent r r p q x hr hr hp hq

/-- The deterministic pointwise residue agrees with every valid local chart/pivot formula. -/
theorem canonicalResidue_eq_localResidueForm (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0) :
    canonicalResidue x = localResidueForm r p x :=
  localResidueForm_chart_independent (chosenChart x) r (chosenPivot x) p x
    (mem_affineOpen_chosenChart x) hr (chosenPivot_ne_zero x) hp

/-! ### Holomorphic gluing -/

private theorem analyticAt_pivotMinor (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ) :
    AnalyticAt ℂ (fun w ↦ pivotMinor r w p) z := by
  apply AnalyticAt.matrix_det
  intro i j
  simp only [Matrix.of_apply]
  simp only [Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
    TauCeti.eval_pderiv_enriquesQuadric, Fin.insertNth_apply_succAbove]
  exact analyticAt_const.mul
    (analyticAt_const.mul
      ((ContinuousLinearMap.proj (pivotIndex p j) : (Fin 5 → ℂ) →L[ℂ] ℂ).analyticAt z))

private theorem contDiffAt_localResidueCoefficient (r : Fin 6) (p : PivotSet)
    (z : Fin 5 → ℂ) (hp : pivotMinor r z p ≠ 0) :
    ContDiffAt ℂ ω (fun w ↦ localResidueCoefficient r w p) z := by
  have hminor : ContDiffAt ℂ ω (fun w ↦ pivotMinor r w p) z :=
    (analyticAt_pivotMinor r p z).contDiffAt
  have hinv : ContDiffAt ℂ ω (fun a : ℂ ↦ a⁻¹) (pivotMinor r z p) :=
    contDiffAt_inv ℂ hp
  have hcomp : ContDiffAt ℂ ω (fun w ↦ (pivotMinor r w p)⁻¹) z :=
    hinv.comp z hminor
  simpa only [localResidueCoefficient, div_eq_mul_inv, smul_eq_mul] using
    hcomp.const_smul (projectiveVolumeSign r * pivotShuffleSign p)

private theorem contMDiffAt_affineTangentMap_total (r : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    ContMDiffAt 𝓘(ℂ, CoverModel)
      (𝓘(ℂ, CoverModel).prod 𝓘(ℂ, CoverModel →L[ℂ] (Fin 5 → ℂ))) ω
      (fun y : Cover ↦ TotalSpace.mk' (CoverModel →L[ℂ] (Fin 5 → ℂ)) y
        (affineTangentMap r y)) x := by
  have hh : ContMDiffAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) (ω + 1)
      (fun y : Cover ↦ Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))) x := by
    rw [show (ω : WithTop ℕ∞) + 1 = ω by simp]
    exact ((Projectivization.contMDiffOn_affineChart r ω).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).comp x
        ((isSmoothEmbedding_subtypeVal_cover ω).contMDiff.contMDiffAt)
  exact ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv hh

private noncomputable def nativeFreeCoordinateForm (p : PivotSet) :
    (Fin 5 → ℂ) [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ :=
  LinearEquiv.cast (R := ℂ)
    (M := fun n ↦ (Fin 5 → ℂ) [⋀^Fin n]→L[ℂ] ℂ)
    finrank_coverModel.symm (freeCoordinateForm p)

private theorem nativeFreeCoordinateForm_apply (p : PivotSet)
    (v : Fin (Module.finrank ℂ CoverModel) → (Fin 5 → ℂ)) :
    nativeFreeCoordinateForm p v =
      freeCoordinateForm p (fun i ↦ v (Fin.cast finrank_coverModel.symm i)) := by
  exact castContinuousAlternatingMap_apply finrank_coverModel.symm (freeCoordinateForm p) v

private theorem localResidueForm_eq_native (r : Fin 6) (p : PivotSet) (x : Cover) :
    localResidueForm r p x =
      localResidueCoefficient r (Projectivization.affineChart r x) p •
        (nativeFreeCoordinateForm p).compContinuousLinearMap (affineTangentMap r x) := by
  ext v
  simp [localResidueForm, localResidueFormTwo, nativeFreeCoordinateForm_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

private theorem contMDiffAt_localResidueForm_total
    (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0) :
    ContMDiffAt 𝓘(ℂ, CoverModel)
      (𝓘(ℂ, CoverModel).prod
        𝓘(ℂ, CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ)) ω
      (fun y : Cover ↦ TotalSpace.mk'
        (CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ) y
        (localResidueForm r p y)) x := by
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hφtotal := contMDiffAt_affineTangentMap_total r x hr
  have hφ := ((contMDiffAt_hom_bundle _).1 hφtotal).2
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℂ) (E := CoverModel) (F := Fin 5 → ℂ) (G := ℂ)
    (ι := Fin (Module.finrank ℂ CoverModel)) ω (by
      intro
      rw [finrank_coverModel]
      norm_num)
  have hconst : ContMDiffAt 𝓘(ℂ, CoverModel)
      𝓘(ℂ, (Fin 5 → ℂ) [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ) ω
      (fun _ : Cover ↦ nativeFreeCoordinateForm p) x := contMDiffAt_const
  have hpull : ContMDiffAt 𝓘(ℂ, CoverModel)
      𝓘(ℂ, CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ) ω
      (fun y ↦ (nativeFreeCoordinateForm p).compContinuousLinearMap
        (ContinuousLinearMap.inCoordinates CoverModel (TangentSpace 𝓘(ℂ, CoverModel))
          (Fin 5 → ℂ) (Bundle.Trivial Cover (Fin 5 → ℂ)) x y x y
          (affineTangentMap r y))) x :=
    (hpre.comp_contMDiffAt hφ).clm_apply hconst
  have hc := contDiffAt_localResidueCoefficient r p
    (Projectivization.affineChart r x) hp
  have hh := ((Projectivization.contMDiffOn_affineChart r ω).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).comp x
        ((isSmoothEmbedding_subtypeVal_cover ω).contMDiff.contMDiffAt)
  have hc' : ContMDiffAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, ℂ) ω
      (fun y : Cover ↦ localResidueCoefficient r
        (Projectivization.affineChart r y) p) x := by
    simpa only [Function.comp_def] using hc.contMDiffAt.comp x hh
  refine (hc'.smul hpull).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [localResidueForm_eq_native]
  ext v
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace 𝓘(ℂ, CoverModel)) (E₂ := Bundle.Trivial Cover ℂ)
      CoverModel ℂ x y x y (localResidueForm r p y) v = _
  rw [localResidueForm_eq_native]
  simp only [ContinuousAlternatingMap.inCoordinates, Function.comp_def, Nat.reduceAdd,
    Pi.smul_apply', smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_eq_mul, Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_compContinuousAlternatingMap, mul_eq_mul_left_iff]
  left
  congr 1
  funext i
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply]

private theorem canonicalResidue_eventuallyEq_local (x : Cover) :
    ∀ᶠ (y : Cover) in nhds x,
      canonicalResidue y = localResidueForm (chosenChart x) (chosenPivot x) y := by
  let r := chosenChart x
  let p := chosenPivot x
  have hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r :=
    mem_affineOpen_chosenChart x
  have hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0 :=
    chosenPivot_ne_zero x
  have ehr : ∀ᶠ (y : Cover) in nhds x,
      (y : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)
  have hh := ((Projectivization.contMDiffOn_affineChart r ω).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).comp x
        ((isSmoothEmbedding_subtypeVal_cover ω).contMDiff.contMDiffAt)
  have hminor : ContDiffAt ℂ ω (fun z ↦ pivotMinor r z p)
      (Projectivization.affineChart r x) :=
    (analyticAt_pivotMinor r p _).contDiffAt
  have hminor' : ContMDiffAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, ℂ) ω
      (fun y : Cover ↦ pivotMinor r (Projectivization.affineChart r y) p) x := by
    simpa only [Function.comp_def] using hminor.contMDiffAt.comp x hh
  have ehp : ∀ᶠ (y : Cover) in nhds x,
      pivotMinor r (Projectivization.affineChart r y) p ≠ 0 :=
    hminor'.continuousAt.eventually_ne hp
  filter_upwards [ehr, ehp] with y hyr hyp
  exact canonicalResidue_eq_localResidueForm r p y hyr hyp

private theorem contMDiffAt_chosenLocalResidue_total (x : Cover) :
    ContMDiffAt 𝓘(ℂ, CoverModel)
      (𝓘(ℂ, CoverModel).prod
        𝓘(ℂ, CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ)) ω
      (fun y : Cover ↦ TotalSpace.mk'
        (CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ) y
        (localResidueForm (chosenChart x) (chosenPivot x) y)) x :=
  contMDiffAt_localResidueForm_total (chosenChart x) (chosenPivot x) x
    (mem_affineOpen_chosenChart x) (chosenPivot_ne_zero x)

/-- The pointwise residue varies holomorphically as a section of the native canonical bundle. -/
theorem contMDiffAt_canonicalResidue_total (x : Cover) :
    ContMDiffAt 𝓘(ℂ, CoverModel)
      (𝓘(ℂ, CoverModel).prod
        𝓘(ℂ, CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ)) ω
      (fun y : Cover ↦ TotalSpace.mk'
        (CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ) y
        (canonicalResidue y)) x := by
  refine (contMDiffAt_chosenLocalResidue_total x).congr_of_eventuallyEq ?_
  filter_upwards [canonicalResidue_eventuallyEq_local x] with y hy
  rw [hy]

/-- The global nowhere-zero holomorphic canonical two-form on the native Enriques cover. -/
@[expose]
noncomputable def canonicalResidueSection :
    Cₛ^ω⟮𝓘(ℂ, CoverModel);
      CoverModel [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ,
      TauCeti.CanonicalBundle 𝓘(ℂ, CoverModel) Cover⟯ where
  toFun := canonicalResidue
  contMDiff_toFun := contMDiffAt_canonicalResidue_total

/-- The bundled global section evaluates to the pointwise canonical residue. -/
@[simp]
theorem canonicalResidueSection_apply (x : Cover) :
    canonicalResidueSection x = canonicalResidue x := rfl

/-- The global holomorphic canonical section is nowhere zero. -/
theorem canonicalResidueSection_ne_zero (x : Cover) : canonicalResidueSection x ≠ 0 :=
  canonicalResidue_ne_zero x

end

end TauCeti.AlgebraicGeometry.EnriquesSurface
