/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicGeometry.EnriquesSurface.ComplexIntersection.CanonicalResidue.Transition

/-!
# The Enriques residue sign test and deck character

This basic module validates the projective chart sign on an explicit overlap and proves that the
native deck involution pulls the global holomorphic canonical residue back to its negative.
-/

open Set MvPolynomial Bundle
open scoped Manifold LinearAlgebra.Projectivization ContDiff

namespace TauCeti.AlgebraicGeometry.EnriquesSurface

public section

/-! ### A sign-sensitive overlap test -/

/-- A concrete cone point whose coordinate squares are `(-1, 3, -3, 1, 0, 0)`. -/
noncomputable def signTestVector : Fin 6 → ℂ :=
  ![Complex.I, (Real.sqrt 3 : ℂ), Complex.I * Real.sqrt 3, 1, 0, 0]

theorem signTestVector_sq :
    (fun i ↦ signTestVector i ^ 2) = ![-1, 3, -3, 1, 0, 0] := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  funext i
  fin_cases i <;> norm_num [signTestVector, Complex.I_sq, hsqrt, mul_pow]

/-- The sign-test vector is a common zero of the three ordered quadrics. -/
theorem eval_signTestVector_enriquesQuadric (j : Fin 3) :
    eval signTestVector (TauCeti.enriquesQuadric j) = 0 := by
  rw [TauCeti.eval_enriquesQuadric]
  have hsquares := congrFun signTestVector_sq
  fin_cases j <;> simp [hsquares, Fin.sum_univ_succ] <;> norm_num

theorem signTestVector_ne_zero : signTestVector ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [signTestVector] at h0

/-- The concrete projective overlap point used to check the chart sign. -/
noncomputable def signTestPoint : ℙ ℂ (Fin 6 → ℂ) :=
  Projectivization.mk ℂ signTestVector signTestVector_ne_zero

theorem signTestPoint_mem : signTestPoint ∈ TauCeti.enriquesZeroSet := by
  rw [signTestPoint, TauCeti.mk_mem_enriquesZeroSet_iff]
  exact eval_signTestVector_enriquesQuadric

/-- The increasing pivot consisting of the first three affine coordinates. -/
noncomputable def signTestPivot : PivotSet :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : 3 ≤ 5))

/-- Normalize the sign-test vector in the standard chart `r`. -/
noncomputable def signTestAffine (r : Fin 6) : Fin 5 → ℂ :=
  fun j ↦ signTestVector (r.succAbove j) / signTestVector r

theorem affineChart_signTestPoint_zero :
    Projectivization.affineChart 0 signTestPoint = signTestAffine 0 := by
  rw [signTestPoint, Projectivization.affineChart_mk]
  rfl

theorem affineChart_signTestPoint_one :
    Projectivization.affineChart 1 signTestPoint = signTestAffine 1 := by
  rw [signTestPoint, Projectivization.affineChart_mk]
  rfl

/-- In chart zero, the increasing normal pivot has determinant `-48`. -/
theorem pivotMinor_signTest_zero :
    pivotMinor 0 (signTestAffine 0) signTestPivot = -48 := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [pivotMinor, affineJacobian, signTestPivot, signTestAffine, signTestVector,
    TauCeti.jacobiMatrixAt_apply, TauCeti.eval_pderiv_enriquesQuadric,
    Matrix.det_fin_three]
  ring_nf
  rw [hsqrt]
  norm_num [Complex.I_sq]

/-- In chart one, the same increasing affine pivot has determinant `-16`. -/
theorem pivotMinor_signTest_one :
    pivotMinor 1 (signTestAffine 1) signTestPivot = -16 := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hsucc : (1 : Fin 6).succAbove (2 : Fin 5) = 3 := by decide
  simp [pivotMinor, affineJacobian, signTestPivot, signTestAffine, signTestVector,
    TauCeti.jacobiMatrixAt_apply, TauCeti.eval_pderiv_enriquesQuadric,
    Matrix.det_fin_three, hsqrt_ne, hsucc]
  field_simp
  ring_nf
  rw [hsqrt]
  norm_num [Complex.I_sq]

/-- The explicit `r = 0`/`r = 1` overlap check: the projective sign and the square of the
free-coordinate transition make the two reciprocal-pivot residue coefficients agree. -/
theorem localResidueCoefficient_signTest_zero_one :
    localResidueCoefficient 1 (signTestAffine 1) signTestPivot *
        (signTestVector 1 / signTestVector 0)⁻¹ ^ 2 =
      localResidueCoefficient 0 (signTestAffine 0) signTestPivot := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [localResidueCoefficient, localResidueCoefficient,
    pivotMinor_signTest_zero, pivotMinor_signTest_one]
  simp [projectiveVolumeSign, pivotShuffleSign, signTestPivot, signTestVector]
  field_simp
  ring_nf
  rw [hsqrt]
  norm_num [Complex.I_sq]

/-- The three-minus/three-plus homogeneous coordinate signs defining the Enriques deck map. -/
def enriquesSigns (i : Fin 6) : ℤˣ :=
  if i.val < 3 then -1 else 1

theorem enriquesSigns_smul_vector (v : Fin 6 → ℂ) :
    enriquesSigns • v = TauCeti.enriquesInvolutionLinear v := by
  funext i
  simp only [Pi.smul_apply', Units.smul_def, zsmul_eq_mul,
    enriquesSigns, TauCeti.enriquesInvolutionLinear_apply]
  split_ifs <;> simp_all

/-- The landed projective Enriques involution is exactly the three-minus/three-plus sign
action. -/
theorem enriquesSigns_smul_projective (L : ℙ ℂ (Fin 6 → ℂ)) :
    enriquesSigns • L = TauCeti.enriquesProjectiveInvolution L := by
  induction L using Projectivization.ind with
  | h v hv =>
    rw [TauCeti.enriquesProjectiveInvolution_mk, Projectivization.smul_mk]
    congr 1
    exact enriquesSigns_smul_vector v

/-- The actual deck involution restricted to the native Enriques cover. -/
@[expose]
noncomputable def deck (x : Cover) : Cover :=
  ⟨TauCeti.enriquesProjectiveInvolution x,
    TauCeti.mapsTo_enriquesProjectiveInvolution x.property⟩

@[simp]
theorem deck_coe (x : Cover) :
    (deck x : ℙ ℂ (Fin 6 → ℂ)) = TauCeti.enriquesProjectiveInvolution x :=
  by simp [deck]

@[simp]
theorem deck_deck (x : Cover) : deck (deck x) = x := by
  ext
  exact TauCeti.enriquesProjectiveInvolution_enriquesProjectiveInvolution x

/-- The Enriques involution preserves every standard affine open. -/
@[simp]
theorem enriquesProjectiveInvolution_mem_affineOpen_iff (r : Fin 6) (L : ℙ ℂ (Fin 6 → ℂ)) :
    TauCeti.enriquesProjectiveInvolution L ∈ Projectivization.affineOpen r ↔
      L ∈ Projectivization.affineOpen r := by
  rw [← enriquesSigns_smul_projective, TauCeti.signs_smul_mem_affineOpen_iff]

/-- The deck map preserves every standard affine open. Its simp normal form is
`enriquesProjectiveInvolution_mem_affineOpen_iff`. -/
theorem deck_mem_affineOpen_iff (r : Fin 6) (x : Cover) :
    ((deck x : Cover) : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r ↔
      (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r := by
  rw [deck_coe, enriquesProjectiveInvolution_mem_affineOpen_iff]

/-- In every standard affine chart, the deck map is the landed diagonal sign change. -/
theorem affineChart_deck (r : Fin 6) (x : Cover) :
    Projectivization.affineChart r (deck x : Cover) =
      TauCeti.chartSigns enriquesSigns r •
        Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ)) := by
  rw [deck_coe, ← enriquesSigns_smul_projective,
    TauCeti.affineChart_signs_smul]

/-- The continuous diagonal affine-coordinate action of the deck signs. -/
noncomputable def chartSignMap (r : Fin 6) : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    (((TauCeti.chartSigns enriquesSigns r j : ℤ) : ℂ) •
      ContinuousLinearMap.proj j)

@[simp]
theorem chartSignMap_apply (r : Fin 6) (z : Fin 5 → ℂ) :
    chartSignMap r z = TauCeti.chartSigns enriquesSigns r • z := by
  funext j
  simp [chartSignMap, Units.smul_def, zsmul_eq_mul]

/-- In every normalized affine chart, the product of the five deck coordinate signs is
`-1`. -/
theorem prod_enriquesSigns : ∏ i, enriquesSigns i = -1 := by
  norm_num [Fin.prod_univ_succ, enriquesSigns]

theorem prod_chartSigns_enriquesSigns (r : Fin 6) :
    ∏ j, TauCeti.chartSigns enriquesSigns r j = -1 := by
  rw [show (∏ j, TauCeti.chartSigns enriquesSigns r j) =
      (∏ j, enriquesSigns (r.succAbove j)) * enriquesSigns r ^ 5 by
    simp_rw [TauCeti.chartSigns_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp]
  have htotal := Fin.prod_univ_succAbove enriquesSigns r
  rw [prod_enriquesSigns] at htotal
  have hpow : enriquesSigns r ^ 5 = enriquesSigns r := by
    calc
      enriquesSigns r ^ 5 =
          (enriquesSigns r * enriquesSigns r) *
            (enriquesSigns r * enriquesSigns r) * enriquesSigns r := by
              simp [pow_succ]
      _ = enriquesSigns r := by rw [Int.units_mul_self]; simp
  rw [hpow, mul_comm]
  exact htotal.symm

/-- Each affine Jacobian column transforms by its corresponding deck coordinate sign. -/
theorem affineJacobian_chartSignMap (r : Fin 6) (z : Fin 5 → ℂ)
    (i : Fin 3) (k : Fin 5) :
    affineJacobian r (chartSignMap r z) i k =
      ((TauCeti.chartSigns enriquesSigns r k : ℤ) : ℂ) * affineJacobian r z i k := by
  simp [affineJacobian, TauCeti.jacobiMatrixAt_apply,
    TauCeti.eval_pderiv_enriquesQuadric, chartSignMap_apply,
    Units.smul_def, zsmul_eq_mul]
  ring

/-- The ordered normal pivot determinant picks up the product of the three pivot-coordinate
deck signs. -/
theorem pivotMinor_chartSignMap (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) :
    pivotMinor r (chartSignMap r z) p =
      (∏ j, ((TauCeti.chartSigns enriquesSigns r (pivotIndex p j) : ℤ) : ℂ)) *
        pivotMinor r z p := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ affineJacobian r z i (pivotIndex p j)
  let s : Fin 3 → ℂ :=
    fun j ↦ ((TauCeti.chartSigns enriquesSigns r (pivotIndex p j) : ℤ) : ℂ)
  have hmatrix :
      (Matrix.of fun i j ↦ affineJacobian r (chartSignMap r z) i (pivotIndex p j)) =
        A * Matrix.diagonal s := by
    ext i j
    change affineJacobian r (chartSignMap r z) i (pivotIndex p j) =
      (A * Matrix.diagonal s) i j
    rw [affineJacobian_chartSignMap]
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  rw [pivotMinor, hmatrix, Matrix.det_mul, Matrix.det_diagonal]
  change A.det * (∏ j, s j) = (∏ j, s j) * A.det
  exact mul_comm _ _

/-- Pulling the increasing free-coordinate two-form through the affine deck signs multiplies it
by the product of the two free-coordinate signs. -/
theorem freeCoordinateForm_comp_chartSignMap (r : Fin 6) (p : PivotSet) :
    (freeCoordinateForm p).compContinuousLinearMap (chartSignMap r) =
      (∏ i, ((TauCeti.chartSigns enriquesSigns r (freeIndex p i) : ℤ) : ℂ)) •
        freeCoordinateForm p := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_apply, smul_eq_mul, freeCoordinateForm, Module.Basis.continuousDet_apply]
  rw [Pi.basisFun_det_apply, Pi.basisFun_det_apply]
  change (Matrix.of fun x i ↦ freeProjection p (chartSignMap r (v x)) i).det =
    (∏ i, ((TauCeti.chartSigns enriquesSigns r (freeIndex p i) : ℤ) : ℂ)) *
      (Matrix.of fun x i ↦ freeProjection p (v x) i).det
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [freeProjection, chartSignMap_apply, Units.smul_def, zsmul_eq_mul]
  ring

/-- The products of the pivot and complementary free deck signs together give the full affine
determinant `-1`. -/
theorem prod_pivot_mul_prod_free_chartSigns (r : Fin 6) (p : PivotSet) :
    (∏ j, TauCeti.chartSigns enriquesSigns r (pivotIndex p j)) *
        (∏ i, TauCeti.chartSigns enriquesSigns r (freeIndex p i)) = -1 := by
  change (∏ j, TauCeti.chartSigns enriquesSigns r
      (Set.powersetCard.ofFinEmbEquiv.symm p j)) *
    (∏ i, TauCeti.chartSigns enriquesSigns r
      (Set.powersetCard.ofFinEmbEquiv.symm (freeSet p) i)) = -1
  rw [Set.powersetCard.prod_comp_ofFinEmbEquiv_symm p,
    Set.powersetCard.prod_comp_ofFinEmbEquiv_symm (freeSet p)]
  calc
    (∏ i ∈ p.val, TauCeti.chartSigns enriquesSigns r i) *
        ∏ i ∈ (freeSet p).val, TauCeti.chartSigns enriquesSigns r i =
      ∏ i, TauCeti.chartSigns enriquesSigns r i := by
        simpa [freeSet] using
          Finset.prod_mul_prod_compl p.val (TauCeti.chartSigns enriquesSigns r)
    _ = -1 := prod_chartSigns_enriquesSigns r

/-- The complex product of deck signs in the ordered pivot coordinates. -/
noncomputable def pivotDeckSign (r : Fin 6) (p : PivotSet) : ℂ :=
  ∏ j, ((TauCeti.chartSigns enriquesSigns r (pivotIndex p j) : ℤ) : ℂ)

/-- The complex product of deck signs in the increasing free coordinates. -/
noncomputable def freeDeckSign (r : Fin 6) (p : PivotSet) : ℂ :=
  ∏ i, ((TauCeti.chartSigns enriquesSigns r (freeIndex p i) : ℤ) : ℂ)

theorem pivotDeckSign_ne_zero (r : Fin 6) (p : PivotSet) :
    pivotDeckSign r p ≠ 0 := by
  rw [pivotDeckSign]
  exact Finset.prod_ne_zero_iff.2 fun j _ ↦ by
    exact_mod_cast (TauCeti.chartSigns enriquesSigns r (pivotIndex p j)).ne_zero

theorem pivotDeckSign_mul_freeDeckSign (r : Fin 6) (p : PivotSet) :
    pivotDeckSign r p * freeDeckSign r p = -1 := by
  have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ))
    (prod_pivot_mul_prod_free_chartSigns r p)
  simpa [pivotDeckSign, freeDeckSign] using h

theorem pivotDeckSign_mul_self (r : Fin 6) (p : PivotSet) :
    pivotDeckSign r p * pivotDeckSign r p = 1 := by
  rw [pivotDeckSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  let u := TauCeti.chartSigns enriquesSigns r (pivotIndex p j)
  have h := Int.units_mul_self u
  have hz : (u : ℤ) * (u : ℤ) = 1 := by
    change ((u * u : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ)
    exact congrArg (fun a : ℤˣ ↦ (a : ℤ)) h
  change (((u : ℤ) : ℂ) * ((u : ℤ) : ℂ)) = 1
  exact_mod_cast hz

theorem pivotDeckSign_inv (r : Fin 6) (p : PivotSet) :
    (pivotDeckSign r p)⁻¹ = pivotDeckSign r p :=
  inv_eq_of_mul_eq_one_left (pivotDeckSign_mul_self r p)

/-- Under the affine deck signs, the reciprocal ordered pivot coefficient acquires the inverse
pivot-sign product. -/
theorem localResidueCoefficient_chartSignMap (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) :
    localResidueCoefficient r (chartSignMap r z) p =
      (pivotDeckSign r p)⁻¹ * localResidueCoefficient r z p := by
  rw [localResidueCoefficient, localResidueCoefficient,
    pivotMinor_chartSignMap]
  change projectiveVolumeSign r * pivotShuffleSign p /
      (pivotDeckSign r p * pivotMinor r z p) =
    (pivotDeckSign r p)⁻¹ *
      (projectiveVolumeSign r * pivotShuffleSign p / pivotMinor r z p)
  field_simp [pivotDeckSign_ne_zero]

/-- The restricted deck involution is holomorphic, indeed analytic. -/
theorem contMDiff_deck (r : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) r deck := by
  rw [(isSmoothEmbedding_subtypeVal_cover r).contMDiff_iff_comp]
  have hinvolution : TauCeti.enriquesProjectiveInvolution =
      Projectivization.map TauCeti.enriquesInvolutionLinear.toLinearMap
        TauCeti.enriquesInvolutionLinear.injective := by
    funext L
    induction L using Projectivization.ind with
    | h v hv =>
      rw [TauCeti.enriquesProjectiveInvolution_mk, Projectivization.map_mk]
      rfl
  change ContMDiff 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) r
    (TauCeti.enriquesProjectiveInvolution ∘ (Subtype.val : Cover → ℙ ℂ (Fin 6 → ℂ)))
  rw [hinvolution]
  exact (Projectivization.contMDiff_map TauCeti.enriquesInvolutionLinear.toLinearMap
    TauCeti.enriquesInvolutionLinear.injective r).comp
      (isSmoothEmbedding_subtypeVal_cover r).contMDiff

/-- The derivative of the actual subtype deck map is the landed diagonal sign action when read
in any containing affine chart. -/
theorem affineTangentMap_deck (r : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (v : TangentSpace 𝓘(ℂ, CoverModel) x) :
    affineTangentMap r (deck x)
        (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x v) =
      chartSignMap r (affineTangentMap r x v) := by
  let h : Cover → (Fin 5 → ℂ) :=
    fun y ↦ Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))
  have hfun : h ∘ deck = chartSignMap r ∘ h := by
    funext y
    exact (affineChart_deck r y).trans (chartSignMap_apply r (h y)).symm
  have hd := congrArg
    (fun f : Cover → (Fin 5 → ℂ) ↦ mvfderiv 𝓘(ℂ, CoverModel) f x) hfun
  have hdv := DFunLike.congr_fun hd v
  have hx : MDifferentiableAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) h x := by
    exact (((Projectivization.contMDiffOn_affineChart r 1).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).mdifferentiableAt one_ne_zero).comp x
        ((isSmoothEmbedding_subtypeVal_cover 1).contMDiff.mdifferentiableAt one_ne_zero)
  have hdeckx : MDifferentiableAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) h (deck x) := by
    exact (((Projectivization.contMDiffOn_affineChart r 1).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds
        ((deck_mem_affineOpen_iff r x).2 hr))).mdifferentiableAt one_ne_zero).comp (deck x)
          ((isSmoothEmbedding_subtypeVal_cover 1).contMDiff.mdifferentiableAt one_ne_zero)
  rw [mvfderiv_comp_apply x hdeckx
      ((contMDiff_deck 1).mdifferentiableAt one_ne_zero),
    mvfderiv_comp_apply x (chartSignMap r).mdifferentiableAt hx,
    mvfderiv_eq_fderiv, (chartSignMap r).fderiv] at hdv
  simpa [h, affineTangentMap, mvfderiv] using hdv

/-- The actual derivative pullback of every valid degree-two local residue is its negative. -/
theorem localResidueFormTwo_deck (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    (localResidueFormTwo r p (deck x)).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x) =
      -localResidueFormTwo r p x := by
  ext v
  have hz :
      Projectivization.affineChart r (deck x : Cover) =
        chartSignMap r (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ))) :=
    (affineChart_deck r x).trans
      (chartSignMap_apply r (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ)))).symm
  have hvec :
      (affineTangentMap r (deck x) ∘
          mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x ∘ v) =
      (chartSignMap r ∘ affineTangentMap r x ∘ v) := by
    funext i
    exact affineTangentMap_deck r x hr (v i)
  have hfree := DFunLike.congr_fun (freeCoordinateForm_comp_chartSignMap r p)
    (fun i ↦ affineTangentMap r x (v i))
  simp only [localResidueFormTwo,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_apply, smul_eq_mul, neg_apply] at hfree ⊢
  change (freeCoordinateForm p)
      (chartSignMap r ∘ affineTangentMap r x ∘ v) =
    freeDeckSign r p *
      (freeCoordinateForm p (affineTangentMap r x ∘ v)) at hfree
  rw [hz, localResidueCoefficient_chartSignMap, hvec, hfree,
    pivotDeckSign_inv]
  rw [show pivotDeckSign r p *
      localResidueCoefficient r (Projectivization.affineChart r ↑x) p *
      (freeDeckSign r p *
        (freeCoordinateForm p (affineTangentMap r x ∘ v))) =
      (pivotDeckSign r p * freeDeckSign r p) *
        (localResidueCoefficient r (Projectivization.affineChart r ↑x) p *
          (freeCoordinateForm p (affineTangentMap r x ∘ v))) by ring,
    pivotDeckSign_mul_freeDeckSign]
  simp

/-- The actual derivative pullback of every valid native canonical-fibre residue is its
negative. -/
theorem localResidueForm_deck (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    (localResidueForm r p (deck x)).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x) =
      -localResidueForm r p x := by
  ext v
  have h := DFunLike.congr_fun (localResidueFormTwo_deck r p x hr)
    (fun i : Fin 2 ↦ v (Fin.cast finrank_coverModel.symm i))
  simpa [localResidueForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using h

/-- Pullback of the global canonical residue by the Enriques deck involution is its negative. -/
theorem canonicalResidue_deck (x : Cover) :
    (canonicalResidue (deck x)).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x) =
      -canonicalResidue x := by
  let r := chosenChart x
  let p := chosenPivot x
  have hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r :=
    mem_affineOpen_chosenChart x
  have hrdeck : (deck x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r :=
    (deck_mem_affineOpen_iff r x).2 hr
  have hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0 :=
    chosenPivot_ne_zero x
  have hz : Projectivization.affineChart r (deck x : Cover) =
      chartSignMap r (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ))) :=
    (affineChart_deck r x).trans
      (chartSignMap_apply r (Projectivization.affineChart r
        (x : ℙ ℂ (Fin 6 → ℂ)))).symm
  have hpdeck : pivotMinor r (Projectivization.affineChart r (deck x)) p ≠ 0 := by
    rw [hz, pivotMinor_chartSignMap]
    exact mul_ne_zero (pivotDeckSign_ne_zero r p) hp
  rw [canonicalResidue_eq_localResidueForm r p (deck x) hrdeck hpdeck,
    canonicalResidue_eq_localResidueForm r p x hr hp]
  exact localResidueForm_deck r p x hr

/-- The deck pullback law expressed through the bundled global canonical section. -/
theorem canonicalResidueSection_deck (x : Cover) :
    (canonicalResidueSection (deck x)).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, CoverModel) deck x) =
      -canonicalResidueSection x := by
  simpa using canonicalResidue_deck x

/-- The deck transformation as an analytic self-diffeomorphism of the native cover. -/
noncomputable def deckDiffeomorph (r : WithTop ℕ∞) :
    Cover ≃ₘ^r⟮𝓘(ℂ, CoverModel), 𝓘(ℂ, CoverModel)⟯ Cover where
  toFun := deck
  invFun := deck
  left_inv := deck_deck
  right_inv := deck_deck
  contMDiff_toFun := contMDiff_deck r
  contMDiff_invFun := contMDiff_deck r

end

end TauCeti.AlgebraicGeometry.EnriquesSurface
