/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Subtype
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
public import TauCeti.Geometry.Manifold.Immersion.ModelChange
public import TauCeti.Geometry.Manifold.ModelTransport.Finrank
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.Span.Basic
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# The analytic atlas of a regular intersection of three quadrics in `ℂℙ⁵`

Three homogeneous quadrics in six variables whose cone Jacobian has rank three along their
nonempty common projective zero locus cut out a compact embedded complex surface.  This file
specializes the general projective-zero-locus atlas to that situation and records the resulting
embedding and tangent-space description.  It also restricts the sign change on the first three
homogeneous coordinates to an analytic involution whenever the ordered triple is invariant.

The regularity and nonemptiness hypotheses are explicit inputs.  In particular, this file does
not identify an arbitrary regular triple with the particular Vandermonde family used for an
Enriques surface.

## References

* C. Schnell, *Complex Manifolds*, Class 7, Theorem 7.3 (the holomorphic constant-rank theorem).
* I. Dolgachev, *A Brief Introduction to Enriques Surfaces*, §§3--4.
-/

public section

open MvPolynomial Set
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

namespace NormalizedLine

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The normalized slice realizes the quotient by the radial line. -/
noncomputable def quotientEquiv (v : V) (φ : V →ₗ[ℂ] ℂ) (hv : φ v = 1) :
    (V ⧸ (ℂ ∙ v)) ≃ₗ[ℂ] φ.ker :=
  (ℂ ∙ v).quotientEquivOfIsCompl φ.ker (LinearMap.isCompl_span_singleton_ker hv)

/-- The class of `w` is represented in the normalized slice by `w - φ(w) v`. -/
theorem quotientEquiv_symm_sliceRepresentative (v w : V) (φ : V →ₗ[ℂ] ℂ) (hv : φ v = 1) :
    (quotientEquiv v φ hv).symm
      ⟨w - φ w • v, by rw [LinearMap.mem_ker]; simp [hv]⟩ = (ℂ ∙ v).mkQ w := by
  rw [quotientEquiv, Submodule.quotientEquivOfIsCompl_symm_apply]
  apply (Submodule.Quotient.eq _).2
  have hmem : -(φ w • v) ∈ (ℂ ∙ v : Submodule ℂ V) :=
    Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  simpa [sub_eq_add_neg, add_assoc] using hmem

/-- Changing affine normalization does not change the tangent quotient class: the derivatives of
the two renormalizations send `w` to `w - φ(w) v` and `w - ψ(w) v`, respectively, and both lift
the same class modulo the radial line. -/
theorem sliceRepresentative_chartIndependent (v w : V) (φ ψ : V →ₗ[ℂ] ℂ)
    (hφ : φ v = 1) (hψ : ψ v = 1) :
    (quotientEquiv v φ hφ).symm
        ⟨w - φ w • v, by rw [LinearMap.mem_ker]; simp [hφ]⟩ =
      (quotientEquiv v ψ hψ).symm
        ⟨w - ψ w • v, by rw [LinearMap.mem_ker]; simp [hψ]⟩ := by
  rw [quotientEquiv_symm_sliceRepresentative, quotientEquiv_symm_sliceRepresentative]

/-- A surjective linear map which kills the radial vector stays surjective after restriction to
the normalized slice.  The lift of `w` is the explicit representative `w - φ(w) v`. -/
theorem surjective_domRestrict_slice {W : Type*} [AddCommGroup W] [Module ℂ W]
    (D : V →ₗ[ℂ] W) (v : V) (φ : V →ₗ[ℂ] ℂ) (hv : φ v = 1)
    (hDv : D v = 0) (hD : Function.Surjective D) :
    Function.Surjective (D.domRestrict φ.ker) := by
  intro y
  obtain ⟨w, rfl⟩ := hD y
  refine ⟨⟨w - φ w • v, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker]
    simp [hv]
  · simp [hDv]

/-- Evaluation at a nonzero generator, followed by normalized slicing, identifies
`Hom_ℂ(ℂv, V / ℂv)` with the normalized slice. -/
noncomputable def homQuotientEquiv (v : V) (φ : V →ₗ[ℂ] ℂ) (hv : φ v = 1) :
    ((ℂ ∙ v) →ₗ[ℂ] (V ⧸ (ℂ ∙ v))) ≃ₗ[ℂ] φ.ker :=
  by
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact (Submodule.spanSingletonHomEquiv ℂ (smul_left_injective ℂ hv0)).trans
      (quotientEquiv v φ hv)

end NormalizedLine

/-- An ordered triple of homogeneous quadrics in six complex variables, with nonempty regular
common projective zero locus. -/
structure RegularProjectiveQuadricTriple where
  /-- The ordered triple of defining homogeneous quadrics in six complex variables. -/
  equations : Fin 3 → MvPolynomial (Fin 6) ℂ
  isHomogeneous : ∀ j, (equations j).IsHomogeneous 2
  nonempty_zeroLocus : (complexProjectiveZeroLocus equations).Nonempty
  jacobian_surjective : ∀ L ∈ complexProjectiveZeroLocus equations,
    Function.Surjective (jacobiMatrixAt equations L.rep).mulVec

namespace RegularProjectiveQuadricTriple

variable (Q : RegularProjectiveQuadricTriple)

/-- The compact complex surface cut out by the ordered triple. -/
abbrev Surface := complexProjectiveZeroLocus Q.equations

instance : Nonempty Q.Surface := Q.nonempty_zeroLocus.to_subtype

/-- The dimension expression produced by the general zero-locus construction. -/
abbrev RawModel (_Q : RegularProjectiveQuadricTriple) :=
  Fin (5 - Fintype.card (Fin 3)) → ℂ

/-- The analytic atlas supplied by the general projective zero-locus construction, before
transporting its dimension expression to the model `Fin 2 → ℂ`. -/
@[instance_reducible]
noncomputable def rawChartedSpace (Q : RegularProjectiveQuadricTriple) :
    ChartedSpace Q.RawModel Q.Surface :=
  complexProjectiveZeroLocusChartedSpace Q.isHomogeneous isOpen_univ
    (by simp)
    (fun L hL ↦ Q.jacobian_surjective L hL)

/-- The canonical finite-dimensional comparison of the raw model with `ℂ²`. -/
noncomputable def modelEquiv (Q : RegularProjectiveQuadricTriple) :
    Q.RawModel ≃L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [RawModel])

/-- The analytic atlas on a regular intersection of three quadrics in `ℂℙ⁵`. -/
noncomputable instance instChartedSpace (Q : RegularProjectiveQuadricTriple) :
    ChartedSpace (Fin 2 → ℂ) Q.Surface :=
  letI := rawChartedSpace Q
  ((modelEquiv Q).toContDiffDiffeomorph ω).toHomeomorph.chartedSpaceComp Q.Surface

private theorem isManifold_raw (r : ℕ∞ω) :
    letI := rawChartedSpace Q
    IsManifold 𝓘(ℂ, Q.RawModel) r Q.Surface :=
  isManifold_complexProjectiveZeroLocus Q.isHomogeneous isOpen_univ
    (by simp)
    (fun L hL ↦ Q.jacobian_surjective L hL) r

/-- A regular intersection of three quadrics in `ℂℙ⁵` is an analytic complex surface. -/
instance instIsManifold (Q : RegularProjectiveQuadricTriple) :
    IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Q.Surface := by
  let _ := rawChartedSpace Q
  have _ := isManifold_raw Q ω
  exact ((modelEquiv Q).toContDiffDiffeomorph ω).isManifold_chartedSpaceComp Q.Surface

/-- The inclusion of the regular quadric intersection in `ℂℙ⁵` is an analytic embedding. -/
theorem isSmoothEmbedding_subtypeVal :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω
      (Subtype.val : Q.Surface → ℙ ℂ (Fin 6 → ℂ)) := by
  let _ := rawChartedSpace Q
  have _ := isManifold_raw Q ω
  have h := isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus Q.isHomogeneous isOpen_univ
    (by simp)
    (fun L hL ↦ Q.jacobian_surjective L hL) ω
  exact ((modelEquiv Q).toContDiffDiffeomorph ω).isSmoothEmbedding_chartedSpaceComp
    (modelEquiv Q).symm (by
      simp only [modelWithCornersSelf_coe, range_id]
      exact image_univ_of_surjective (modelEquiv Q).symm.surjective) le_rfl h

/-- The bundled analytic embedding of the regular quadric intersection in `ℂℙ⁵`. -/
@[expose] noncomputable def embedding :
    SmoothEmbedding 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω Q.Surface
      (ℙ ℂ (Fin 6 → ℂ)) where
  toContMDiffMap := ⟨Subtype.val, Q.isSmoothEmbedding_subtypeVal.contMDiff⟩
  isSmoothEmbedding_toFun := Q.isSmoothEmbedding_subtypeVal

@[simp]
theorem coe_embedding : ⇑Q.embedding = Subtype.val := rfl

/-- In every standard affine normalization, the tangent range of the bundled analytic embedding
`Q.embedding` is the kernel of the derivative of the three dehomogenized equations. -/
theorem tangentRange_eq_ker (z : Q.Surface) (i : Fin 6)
    (hi : (z : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen i) :
    Q.embedding.isImmersion.tangentRange z (by simp) =
      (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
        (fun w ↦ fun j ↦ eval (Projectivization.affineChart i w)
          (dehomogenize i (Q.equations j))) z).ker := by
  let _ := rawChartedSpace Q
  -- The identity of `Q.Surface`, from the transported atlas to the raw one, is analytic both ways,
  -- so the inclusion has the same tangent range for either atlas.
  let D := ((modelEquiv Q).toContDiffDiffeomorph ω).chartedSpaceCompDiffeomorph Q.Surface
  have hD : (Subtype.val : Q.Surface → ℙ ℂ (Fin 6 → ℂ)) = Subtype.val ∘ D := by
    rw [Diffeomorph.coe_chartedSpaceCompDiffeomorph, Function.comp_id]
  have h := tangentRange_complexProjectiveZeroLocusEmbedding Q.isHomogeneous isOpen_univ
    (by simp) (fun L hL ↦ Q.jacobian_surjective L hL) (r := ω) (by simp) z hi
  rw [Manifold.IsImmersion.tangentRange_def, coe_complexProjectiveZeroLocusEmbedding] at h
  rw [Manifold.IsImmersion.tangentRange_def, coe_embedding]
  conv_lhs => rw [hD]
  rw [(D.isLocalDiffeomorph z).range_mfderiv_comp (by simp),
    Diffeomorph.coe_chartedSpaceCompDiffeomorph, id_eq]
  exact h

/-- Invariance of the ordered triple under the sign change of the first three coordinates. -/
def SignInvariant : Prop :=
  ∀ v j, eval (enriquesInvolutionLinear v) (Q.equations j) = eval v (Q.equations j)

variable {Q}

/-- A sign-invariant triple has sign-invariant projective zero locus. -/
theorem mem_surface_sign_iff (hQ : Q.SignInvariant) (L : ℙ ℂ (Fin 6 → ℂ)) :
    L ∈ Q.Surface ↔ Projectivization.map enriquesInvolutionLinear.toLinearMap
      enriquesInvolutionLinear.injective L ∈ Q.Surface := by
  induction L using Projectivization.ind with
  | h v hv =>
    change Projectivization.mk ℂ v hv ∈ complexProjectiveZeroLocus Q.equations ↔ _
    rw [Projectivization.map_mk,
      complexProjectiveZeroLocus_mk_iff Q.isHomogeneous,
      complexProjectiveZeroLocus_mk_iff Q.isHomogeneous]
    apply forall_congr'
    intro j
    change eval v (Q.equations j) = 0 ↔
      eval (enriquesInvolutionLinear v) (Q.equations j) = 0
    rw [hQ v j]

/-- In every standard affine chart, the ambient sign action is the ratio of the signed
homogeneous coordinates. -/
theorem affineChart_map_enriquesInvolutionLinear (v : Fin 6 → ℂ) (hv : v ≠ 0)
    (r : Fin 6) :
    Projectivization.affineChart r
        (Projectivization.map enriquesInvolutionLinear.toLinearMap
          enriquesInvolutionLinear.injective (Projectivization.mk ℂ v hv)) =
      fun j ↦
        (if (r.succAbove j).val < 3 then -v (r.succAbove j) else v (r.succAbove j)) /
          (if r.val < 3 then -v r else v r) := by
  rw [Projectivization.map_mk, Projectivization.affineChart_mk]
  funext j
  change enriquesInvolutionLinear v (r.succAbove j) / enriquesInvolutionLinear v r = _
  rw [enriquesInvolutionLinear_apply, enriquesInvolutionLinear_apply]

/-- The sign change restricts to an analytic involution of a sign-invariant regular quadric
surface.  Over `ℂ`, an analytic diffeomorphism is the corresponding biholomorphism. -/
noncomputable def signDiffeomorph (Q : RegularProjectiveQuadricTriple)
    (hQ : Q.SignInvariant) :
    letI := instChartedSpace Q
    Q.Surface ≃ₘ^ω⟮𝓘(ℂ, Fin 2 → ℂ), 𝓘(ℂ, Fin 2 → ℂ)⟯ Q.Surface :=
  by
    let _ := instChartedSpace Q
    exact
      (Projectivization.mapDiffeomorph enriquesInvolutionLinear ω).subtypeOfIsSmoothEmbedding
        Q.isSmoothEmbedding_subtypeVal Q.isSmoothEmbedding_subtypeVal
        (fun L ↦ by simpa only [Projectivization.coe_mapDiffeomorph] using
          Q.mem_surface_sign_iff hQ L)

@[simp]
theorem signDiffeomorph_apply_coe (Q : RegularProjectiveQuadricTriple)
    (hQ : Q.SignInvariant) (z : Q.Surface) :
    letI := instChartedSpace Q
    (Q.signDiffeomorph hQ z : ℙ ℂ (Fin 6 → ℂ)) =
      Projectivization.map enriquesInvolutionLinear.toLinearMap
        enriquesInvolutionLinear.injective z :=
  by
    let _ := instChartedSpace Q
    simpa only [signDiffeomorph, Projectivization.coe_mapDiffeomorph] using
      Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe
        (Projectivization.mapDiffeomorph enriquesInvolutionLinear ω)
        Q.isSmoothEmbedding_subtypeVal Q.isSmoothEmbedding_subtypeVal
        (fun L ↦ by simpa only [Projectivization.coe_mapDiffeomorph] using
          Q.mem_surface_sign_iff hQ L) z

/-- The restricted sign action is an involution. -/
@[simp]
theorem signDiffeomorph_involutive (Q : RegularProjectiveQuadricTriple)
    (hQ : Q.SignInvariant) (z : Q.Surface) :
    letI := instChartedSpace Q
    Q.signDiffeomorph hQ (Q.signDiffeomorph hQ z) = z := by
  let _ := instChartedSpace Q
  apply Subtype.ext
  rw [signDiffeomorph_apply_coe, signDiffeomorph_apply_coe]
  induction z.val using Projectivization.ind with
  | h v hv => simp [Projectivization.map_mk]

/-! ### A concrete coordinate check -/

namespace Validation

/-- The first coordinate of the `j`-th split pair. -/
def firstIndex (j : Fin 3) : Fin 6 := ⟨j, by omega⟩

/-- The second coordinate of the `j`-th split pair. -/
def secondIndex (j : Fin 3) : Fin 6 := ⟨j + 3, by omega⟩

/-- The concrete split triple `zⱼ² + zⱼ₊₃²`. -/
noncomputable def splitQuadric (j : Fin 3) : MvPolynomial (Fin 6) ℂ :=
  X (firstIndex j) ^ 2 + X (secondIndex j) ^ 2

/-- The test point `(i,i,i,1,1,1)`. -/
def splitPoint (i : Fin 6) : ℂ := if i.val < 3 then Complex.I else 1

theorem isHomogeneous_splitQuadric (j : Fin 3) : (splitQuadric j).IsHomogeneous 2 := by
  exact ((isHomogeneous_X ℂ _).pow 2).add ((isHomogeneous_X ℂ _).pow 2)

/-- Every split equation vanishes at the test point. -/
theorem eval_splitPoint_splitQuadric (j : Fin 3) :
    eval splitPoint (splitQuadric j) = 0 := by
  have h₁ : (firstIndex j).val < 3 := j.isLt
  have h₂ : ¬(secondIndex j).val < 3 := by simp [secondIndex]
  simp [splitQuadric, splitPoint, h₁, h₂, Complex.I_sq]

@[simp]
theorem eval_pderiv_splitQuadric (v : Fin 6 → ℂ) (j : Fin 3) (i : Fin 6) :
    eval v (pderiv i (splitQuadric j)) =
      (if firstIndex j = i then 2 * v (firstIndex j) else 0) +
        (if secondIndex j = i then 2 * v (secondIndex j) else 0) := by
  by_cases h₁ : firstIndex j = i <;> by_cases h₂ : secondIndex j = i <;>
    simp [splitQuadric, pderiv_X, h₁, h₂]

private theorem secondIndex_injective : Function.Injective secondIndex := by
  intro j k h
  apply Fin.ext
  simp [secondIndex] at h
  omega

private theorem firstIndex_ne_secondIndex (j k : Fin 3) : firstIndex j ≠ secondIndex k := by
  intro h
  have := congrArg Fin.val h
  simp [firstIndex, secondIndex] at this
  omega

/-- The concrete cone Jacobian has rank three at `(i,i,i,1,1,1)`. -/
theorem jacobian_surjective_at_splitPoint :
    Function.Surjective (jacobiMatrixAt splitQuadric splitPoint).mulVec := by
  refine LinearIndependent.mulVec_surjective
    (Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_)
  intro j
  have h := congrFun hc (secondIndex j)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, jacobiMatrixAt_apply,
    eval_pderiv_splitQuadric, smul_eq_mul, Pi.zero_apply] at h
  have hj : splitPoint (secondIndex j) = 1 := by simp [splitPoint, secondIndex]
  rw [Finset.sum_eq_single j] at h
  · simpa [firstIndex_ne_secondIndex, hj] using h
  · intro k _ hkj
    have hk : secondIndex k ≠ secondIndex j := fun h ↦ hkj (secondIndex_injective h)
    simp [firstIndex_ne_secondIndex, hk]
  · simp

@[simp] theorem splitPoint_three : splitPoint 3 = 1 := by simp [splitPoint]

@[simp] theorem splitPoint_four : splitPoint 4 = 1 := by simp [splitPoint]

theorem splitPoint_ne_zero : splitPoint ≠ 0 := by
  intro h
  have := congrFun h (3 : Fin 6)
  simp [splitPoint] at this

theorem mk_splitPoint_mem :
    Projectivization.mk ℂ splitPoint splitPoint_ne_zero ∈
      complexProjectiveZeroLocus splitQuadric := by
  rw [complexProjectiveZeroLocus_mk_iff isHomogeneous_splitQuadric]
  exact eval_splitPoint_splitQuadric

/-- The test point satisfies the local polynomial equations in the chart normalized at `z₃`. -/
theorem chartThree_mem_affineZeroLocus :
    Projectivization.affineChart 3
        (Projectivization.mk ℂ splitPoint splitPoint_ne_zero) ∈
      affineZeroLocus (fun j ↦ dehomogenize 3 (splitQuadric j)) := by
  rw [mem_affineZeroLocus]
  exact (mem_complexProjectiveZeroLocus_iff_eval_affineChart isHomogeneous_splitQuadric
    (by simp [Projectivization.mk_mem_affineOpen_iff, splitPoint])).1 mk_splitPoint_mem

/-- The same point satisfies the local equations after the independent normalization at `z₄`. -/
theorem chartFour_mem_affineZeroLocus :
    Projectivization.affineChart 4
        (Projectivization.mk ℂ splitPoint splitPoint_ne_zero) ∈
      affineZeroLocus (fun j ↦ dehomogenize 4 (splitQuadric j)) := by
  rw [mem_affineZeroLocus]
  exact (mem_complexProjectiveZeroLocus_iff_eval_affineChart isHomogeneous_splitQuadric
    (by simp [Projectivization.mk_mem_affineOpen_iff, splitPoint])).1 mk_splitPoint_mem

/-- The sign action on the concrete representative. -/
theorem enriquesInvolutionLinear_splitPoint (i : Fin 6) :
    enriquesInvolutionLinear splitPoint i = if i.val < 3 then -Complex.I else 1 := by
  by_cases h : i.val < 3 <;> simp [enriquesInvolutionLinear_apply, splitPoint, h]

/-- The cone derivative of the concrete split triple at the test point. -/
noncomputable abbrev splitJacobian : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  (jacobiMatrixAt splitQuadric splitPoint).mulVecLin

/-- The radial vector belongs to the kernel of the cone derivative. -/
theorem splitPoint_mem_splitJacobian_ker : splitPoint ∈ splitJacobian.ker := by
  rw [LinearMap.mem_ker]
  change (jacobiMatrixAt splitQuadric splitPoint).mulVec splitPoint = 0
  exact jacobiMatrixAt_mulVec_self_eq_zero isHomogeneous_splitQuadric
    eval_splitPoint_splitQuadric

/-- Restriction of a homogeneous coordinate to the concrete derivative kernel. -/
noncomputable def kernelCoordinate (r : Fin 6) : splitJacobian.ker →ₗ[ℂ] ℂ :=
  (LinearMap.proj r).domRestrict splitJacobian.ker

/-- The kernel-line-Hom/quotient tangent model checked in the `z₃ = 1` normalization. -/
noncomputable def kernelQuotientEquivAtThree :
    ((ℂ ∙ (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)) →ₗ[ℂ]
      (splitJacobian.ker ⧸
        (ℂ ∙ (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)))) ≃ₗ[ℂ]
      (kernelCoordinate 3).ker :=
  NormalizedLine.homQuotientEquiv
    (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)
    (kernelCoordinate 3) (by
      change splitPoint 3 = 1
      exact splitPoint_three)

/-- The same kernel tangent model checked in the `z₄ = 1` normalization. -/
noncomputable def kernelQuotientEquivAtFour :
    ((ℂ ∙ (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)) →ₗ[ℂ]
      (splitJacobian.ker ⧸
        (ℂ ∙ (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)))) ≃ₗ[ℂ]
      (kernelCoordinate 4).ker :=
  NormalizedLine.homQuotientEquiv
    (⟨splitPoint, splitPoint_mem_splitJacobian_ker⟩ : splitJacobian.ker)
    (kernelCoordinate 4) (by
      change splitPoint 4 = 1
      exact splitPoint_four)

end Validation

end RegularProjectiveQuadricTriple

end TauCeti
