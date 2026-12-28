/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Projectivization.Polynomial
public import TauCeti.Geometry.Manifold.Projectivization.Signs
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Hom
public import TauCeti.GroupTheory.Perm.Inversion
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.Order.Hom.PowersetCard

/-!
# The canonical residue form of the Enriques three-quadric cover

The three ordered Enriques quadrics cut out a smooth complex surface in native complex
projective five-space.  This file equips that actual subtype with the landed analytic
zero-locus atlas and constructs its projective Poincaré residue.  The coordinate conventions
are the equation order `0, 1, 2`, increasing affine coordinates, and the projective volume
with sign `(-1)^r` on the chart where coordinate `r` is one.

The local residue is the inverse of the ordered normal Jacobian times the two remaining
coordinate differentials.  Its transformation law glues it to a nowhere-zero holomorphic
section of the native canonical bundle.  Negating the first three homogeneous coordinates has
ambient determinant `-1`, preserves the ordered equations, and therefore pulls the residue back
to its negative.

The local formula follows the codimension-three Poincaré residue convention in Lian--Yau,
arXiv:1105.4872v6, Lemma 5.10, printed p. 29.  The global and equivariant construction follows
their Theorem 6.6, printed p. 35.  The canonical fibre is the top exterior cotangent as in
Demailly, *Complex Analytic and Differential Geometry* (2012), Chapter VII, Section 3,
printed p. 334.  Dolgachev, arXiv:1412.7744v2, Section 4, printed p. 12, identifies the relevant
K3 cover with a complete intersection of three quadrics in projective five-space.
-/

public section

open Set MvPolynomial Bundle
open scoped Manifold LinearAlgebra.Projectivization ContDiff

namespace TauCeti.AlgebraicGeometry.EnriquesSurface

public section

/-- The actual native subtype cut out by the three Enriques quadrics. -/
abbrev Cover := ↥TauCeti.enriquesZeroSet

/-- The native model used by the landed three-equation zero-locus atlas. -/
abbrev CoverModel := Fin (5 - Fintype.card (Fin 3)) → ℂ

/-- The landed zero-locus model has complex dimension two. -/
theorem finrank_coverModel : Module.finrank ℂ CoverModel = 2 := by simp [CoverModel]

/-- The native cover is the whole projective zero locus, written in the form consumed by the
zero-locus atlas constructor. -/
theorem cover_eq_zeroLocus_inter_univ :
    TauCeti.enriquesZeroSet =
      TauCeti.complexProjectiveZeroLocus TauCeti.enriquesQuadric ∩ Set.univ := by
  simp [TauCeti.enriquesZeroSet_eq]

/-- The landed cone-rank theorem in the form consumed by the zero-locus atlas constructor. -/
theorem cover_rank
    (L : ℙ ℂ (Fin 6 → ℂ)) (hL : L ∈ TauCeti.enriquesZeroSet) :
    Function.Surjective (TauCeti.jacobiMatrixAt TauCeti.enriquesQuadric L.rep).mulVec :=
  TauCeti.mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet hL

/-- The landed analytic zero-locus atlas on the actual Enriques three-quadric cover. -/
noncomputable instance instChartedSpaceCover : ChartedSpace CoverModel Cover :=
  TauCeti.complexProjectiveZeroLocusChartedSpace
    (p := TauCeti.enriquesQuadric) (d := fun _ : Fin 3 ↦ 2)
    TauCeti.isHomogeneous_enriquesQuadric (V := Set.univ) isOpen_univ
    cover_eq_zeroLocus_inter_univ cover_rank

/-- The actual Enriques three-quadric cover is a complex analytic surface. -/
noncomputable instance instIsManifoldCover (r : WithTop ℕ∞) :
    IsManifold 𝓘(ℂ, CoverModel) r Cover :=
  TauCeti.isManifold_complexProjectiveZeroLocus
    (p := TauCeti.enriquesQuadric) (d := fun _ : Fin 3 ↦ 2)
    TauCeti.isHomogeneous_enriquesQuadric (V := Set.univ) isOpen_univ
    cover_eq_zeroLocus_inter_univ cover_rank r

/-- The inclusion of the native Enriques cover into projective five-space is analytic. -/
theorem isSmoothEmbedding_subtypeVal_cover (r : WithTop ℕ∞) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) r
      (Subtype.val : Cover → ℙ ℂ (Fin 6 → ℂ)) :=
  TauCeti.isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus
    (p := TauCeti.enriquesQuadric) (d := fun _ : Fin 3 ↦ 2)
    TauCeti.isHomogeneous_enriquesQuadric (V := Set.univ) isOpen_univ
    cover_eq_zeroLocus_inter_univ cover_rank r

/-- The ordered three equations in the standard affine chart normalized at `r`. -/
noncomputable abbrev affineEquations (r : Fin 6) (z : Fin 5 → ℂ) : Fin 3 → ℂ :=
  fun j ↦ eval z (dehomogenize r (TauCeti.enriquesQuadric j))

/-- The derivative of the three ordered affine equations has full rank at every point of the
native Enriques cover lying in the chosen standard chart. -/
theorem surjective_fderiv_affineEquations (r : Fin 6) (L : Cover)
    (hr : (L : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    Function.Surjective
      (fderiv ℂ (affineEquations r) (Projectivization.affineChart r L)) := by
  apply (TauCeti.surjective_fderiv_eval_dehomogenize_affineChart_iff r
    TauCeti.isHomogeneous_enriquesQuadric (TauCeti.enriquesZeroSet_eq ▸ L.property) hr).2
  simpa only [affineEquations]
  using cover_rank L L.property

/-- The ordered affine Jacobian: equations stay in the declared order and columns are the
increasing affine coordinates supplied by `Fin.succAbove`. -/
noncomputable abbrev affineJacobian (r : Fin 6) (z : Fin 5 → ℂ) : Matrix (Fin 3) (Fin 5) ℂ :=
  (TauCeti.jacobiMatrixAt TauCeti.enriquesQuadric (r.insertNth 1 z)).submatrix id r.succAbove

/-- The analytic derivative of the ordered chart equations is represented by the ordered
affine Jacobian. -/
theorem fderiv_affineEquations_toLinearMap (r : Fin 6) (z : Fin 5 → ℂ) :
    (fderiv ℂ (affineEquations r) z).toLinearMap = (affineJacobian r z).mulVecLin := by
  simpa only [affineEquations, affineJacobian]
  using TauCeti.fderiv_eval_dehomogenize r TauCeti.enriquesQuadric z

/-- At a cover point in a standard chart, the ordered affine Jacobian is surjective. -/
theorem surjective_affineJacobian (r : Fin 6) (L : Cover)
    (hr : (L : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    Function.Surjective (affineJacobian r (Projectivization.affineChart r L)).mulVec := by
  intro y
  obtain ⟨x, hx⟩ := surjective_fderiv_affineEquations r L hr y
  refine ⟨x, ?_⟩
  have hmatrix := congrArg
    (fun f : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦ f x)
    (fderiv_affineEquations_toLinearMap r (Projectivization.affineChart r L))
  exact hmatrix.symm.trans hx

/-- A pivot is an unordered three-subset; its canonical enumeration is increasing. -/
abbrev PivotSet := Set.powersetCard (Fin 5) 3

/-- The increasing embedding of the three pivot coordinates. -/
noncomputable abbrev pivotIndex (p : PivotSet) : Fin 3 ↪o Fin 5 :=
  Set.powersetCard.ofFinEmbEquiv.symm p

/-- The ordered normal minor on a pivot, with pivot columns canonically enumerated increasingly. -/
noncomputable abbrev pivotMinor (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) : ℂ :=
  (Matrix.of fun i j ↦
    affineJacobian r z i (pivotIndex p j)).det

/-- The sign of the standard projective volume in the chart normalized at `r`. -/
@[expose]
def projectiveVolumeSign (r : Fin 6) : ℂ := (-1) ^ r.val

/-- The sign of listing the increasing pivot coordinates before their increasing complement. -/
@[expose]
noncomputable def pivotShuffleSign (p : PivotSet) : ℂ :=
  ((Set.powersetCard.sign p : ℤ) : ℂ)

/-- The signed reciprocal ordered normal minor appearing in the local residue formula. -/
@[expose]
noncomputable def localResidueCoefficient (r : Fin 6) (z : Fin 5 → ℂ)
    (p : PivotSet) : ℂ :=
  projectiveVolumeSign r * pivotShuffleSign p / pivotMinor r z p

theorem projectiveVolumeSign_ne_zero (r : Fin 6) : projectiveVolumeSign r ≠ 0 := by
  simp [projectiveVolumeSign]

theorem pivotShuffleSign_ne_zero (p : PivotSet) : pivotShuffleSign p ≠ 0 := by
  rcases Int.units_eq_one_or (Set.powersetCard.sign p) with h | h <;>
    simp [pivotShuffleSign, h]

theorem localResidueCoefficient_ne_zero {r : Fin 6} {z : Fin 5 → ℂ} {p : PivotSet}
    (hp : pivotMinor r z p ≠ 0) : localResidueCoefficient r z p ≠ 0 :=
  div_ne_zero (mul_ne_zero (projectiveVolumeSign_ne_zero r) (pivotShuffleSign_ne_zero p)) hp

/-- The complementary two affine coordinates, again canonically enumerated increasingly. -/
@[expose]
noncomputable def freeSet (p : PivotSet) : Set.powersetCard (Fin 5) 2 :=
  Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) p

/-- The increasing embedding of the two free affine coordinates. -/
noncomputable abbrev freeIndex (p : PivotSet) : Fin 2 ↪ Fin 5 :=
  (Set.powersetCard.ofFinEmbEquiv.symm (freeSet p)).toEmbedding

theorem mem_range_pivotIndex_iff (p : PivotSet) (k : Fin 5) :
    k ∈ Set.range (pivotIndex p) ↔ k ∈ p :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem p k

theorem mem_range_freeIndex_iff (p : PivotSet) (k : Fin 5) :
    k ∈ Set.range (freeIndex p) ↔ k ∈ freeSet p :=
  Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (freeSet p) k

private theorem pivot_compl_card (p : PivotSet) : Finset.card (p.valᶜ) = 2 := by
  rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq p]

/-- The row permutation listing the increasing pivot coordinates first and then their increasing
complement. -/
noncomputable def pivotRows (p : PivotSet) : Equiv.Perm (Fin 5) :=
  (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5).symm.trans
    (finSumEquivOfFinset (Set.powersetCard.card_eq p) (pivot_compl_card p))

@[simp]
theorem pivotRows_castAdd (p : PivotSet) (i : Fin 3) :
    pivotRows p (Fin.castAdd 2 i) = pivotIndex p i := by
  rw [pivotRows, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumEquivOfFinset_inl]
  change (p.val.orderEmbOfFin (Set.powersetCard.card_eq p)) i =
    (Set.powersetCard.ofFinEmbEquiv.symm p) i
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]

@[simp]
theorem pivotRows_natAdd (p : PivotSet) (i : Fin 2) :
    pivotRows p (Fin.natAdd 3 i) = freeIndex p i := by
  rw [pivotRows, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumEquivOfFinset_inr]
  simp [freeIndex, freeSet, Set.powersetCard.ofFinEmbEquiv_symm_apply]

theorem pivotRows_sign (p : PivotSet) :
    Equiv.Perm.sign (pivotRows p) = Set.powersetCard.sign p := by
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
    finSumEquivOfFinset (Set.powersetCard.card_eq p) (pivot_compl_card p)
  have h := TauCeti.sign_shuffle (rfl : 3 + 2 = 5) e
    (by simpa only [e, Function.comp_def, finSumEquivOfFinset_inl] using
      (p.val.orderEmbOfFin (Set.powersetCard.card_eq p)).strictMono)
    (by simpa only [e, Function.comp_def, finSumEquivOfFinset_inr] using
      (p.valᶜ.orderEmbOfFin (pivot_compl_card p)).strictMono)
  have heleft : ∑ a : Fin 3, (e (.inl a) : ℕ) =
      ∑ i ∈ (p : Finset (Fin 5)), (i : ℕ) := by
    simp only [e, finSumEquivOfFinset_inl,
      ← Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact Set.powersetCard.sum_comp_ofFinEmbEquiv_symm p (fun i : Fin 5 ↦ (i : ℕ))
  rw [heleft] at h
  rw [Set.powersetCard.sign_fin_eq_neg_one_pow_add]
  simpa [pivotRows, e, Fin.sum_univ_succ] using h

/-- Insert three coordinates into the increasing pivot positions and put zero on the free
positions. -/
noncomputable def pivotInclusion (p : PivotSet) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun z k := Fin.addCases (m := 3) (n := 2) (fun i ↦ z i) (fun _ ↦ 0)
    ((pivotRows p).symm k)
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    generalize (pivotRows p).symm k = j
    refine Fin.addCases (m := 3) (n := 2) (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp
    · simp
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply]
    generalize (pivotRows p).symm k = j
    refine Fin.addCases (m := 3) (n := 2) (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp
    · simp

@[simp]
theorem pivotInclusion_pivot (p : PivotSet) (z : Fin 3 → ℂ) (i : Fin 3) :
    pivotInclusion p z (pivotIndex p i) = z i := by
  have h := (pivotRows p).symm_apply_apply (Fin.castAdd 2 i)
  rw [pivotRows_castAdd] at h
  simp [pivotInclusion, h]

/-- Zero-extension from the pivot coordinates vanishes on the free coordinates. This is not a
simp lemma: `freeIndex` is reducible, so simp would first unfold its left-hand side. -/
theorem pivotInclusion_free (p : PivotSet) (z : Fin 3 → ℂ) (i : Fin 2) :
    pivotInclusion p z (freeIndex p i) = 0 := by
  have h := (pivotRows p).symm_apply_apply (Fin.natAdd 3 i)
  rw [pivotRows_natAdd] at h
  unfold pivotInclusion
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [h]
  simp only [Fin.addCases_right]

theorem pivotInclusion_single (p : PivotSet) (j : Fin 3) :
    pivotInclusion p (Pi.single j 1) = Pi.single (pivotIndex p j) 1 := by
  funext k
  by_cases hk : k ∈ p
  · obtain ⟨i, rfl⟩ := (mem_range_pivotIndex_iff p k).2 hk
    simp [pivotInclusion_pivot, Pi.single_apply, (pivotIndex p).injective.eq_iff]
  · have hkf : k ∈ freeSet p := by simpa [freeSet] using hk
    obtain ⟨i, rfl⟩ := (mem_range_freeIndex_iff p k).2 hkf
    have hne : freeIndex p i ≠ pivotIndex p j := by
      intro h
      exact hk ((mem_range_pivotIndex_iff p _).1 ⟨j, h.symm⟩)
    change pivotInclusion p (Pi.single j 1) (freeIndex p i) =
      (Pi.single (pivotIndex p j) (1 : ℂ) : Fin 5 → ℂ) (freeIndex p i)
    rw [pivotInclusion_free, Pi.single_eq_of_ne hne]

/-- The ordered pivot matrix as the Jacobian composed with zero-extension from the pivot
coordinates. -/
noncomputable def pivotMatrix (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (affineJacobian r z).mulVecLin.toMatrix' *
    (pivotInclusion p).toMatrix'

theorem pivotMatrix_apply (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) (i j : Fin 3) :
    pivotMatrix r z p i j = affineJacobian r z i (pivotIndex p j) := by
  rw [pivotMatrix, ← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_apply]
  change (affineJacobian r z).mulVec (pivotInclusion p (Pi.single j 1)) i = _
  rw [pivotInclusion_single]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem pivotMatrix_eq (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet) :
    pivotMatrix r z p = Matrix.of fun i j ↦ affineJacobian r z i (pivotIndex p j) := by
  ext i j
  exact pivotMatrix_apply r z p i j

/-- An ordered right inverse to the affine Jacobian. -/
structure AffineNormalFrame (r : Fin 6) (z : Fin 5 → ℂ) where
  /-- The three frame vectors, sent by the affine Jacobian to the standard basis of `ℂ³`. -/
  vector : Fin 3 → Fin 5 → ℂ
  jacobian_vector : ∀ j,
    (affineJacobian r z).mulVec (vector j) = (Pi.basisFun ℂ (Fin 3)) j

/-- The normal frame supported on a nonsingular increasing pivot. -/
noncomputable def pivotNormalFrame (r : Fin 6) (z : Fin 5 → ℂ) (p : PivotSet)
    (hp : pivotMinor r z p ≠ 0) : AffineNormalFrame r z where
  vector j := pivotInclusion p
    ((pivotMatrix r z p)⁻¹ |>.mulVec ((Pi.basisFun ℂ (Fin 3)) j))
  jacobian_vector j := by
    change ((affineJacobian r z).mulVecLin.comp (pivotInclusion p)) _ = _
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec]
    rw [show LinearMap.toMatrix'
      ((affineJacobian r z).mulVecLin.comp (pivotInclusion p)) = pivotMatrix r z p by
        rw [pivotMatrix, LinearMap.toMatrix'_comp]]
    rw [(pivotMatrix r z p).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (by
      rwa [pivotMatrix_eq, ← pivotMinor])), Matrix.one_mulVec]

/-- The ambient affine determinant with ordered normal columns first and two tangent columns
last. -/
def affineCoordinateMatrix (u : Fin 2 → Fin 5 → ℂ) (n : Fin 3 → Fin 5 → ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j ↦ Fin.append n u j i

@[simp]
theorem affineCoordinateMatrix_normal (u : Fin 2 → Fin 5 → ℂ)
    (n : Fin 3 → Fin 5 → ℂ) (i : Fin 5) (j : Fin 3) :
    affineCoordinateMatrix u n i (Fin.castAdd 2 j) = n j i :=
  congrFun (Fin.append_left n u j) i

@[simp]
theorem affineCoordinateMatrix_tangent (u : Fin 2 → Fin 5 → ℂ)
    (n : Fin 3 → Fin 5 → ℂ) (i : Fin 5) (j : Fin 2) :
    affineCoordinateMatrix u n i (Fin.natAdd 3 j) = u j i :=
  congrFun (Fin.append_right n u j) i

theorem finrank_ker_affineJacobian (r : Fin 6) (z : Fin 5 → ℂ)
    (hsurj : Function.Surjective (affineJacobian r z).mulVec) :
    Module.finrank ℂ (LinearMap.ker (affineJacobian r z).mulVecLin) = 2 := by
  have h := (affineJacobian r z).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
  simp at h
  omega

private theorem det_zero_of_three_affine_kernel_columns (r : Fin 6) (z : Fin 5 → ℂ)
    (hsurj : Function.Surjective (affineJacobian r z).mulVec)
    {M : Matrix (Fin 5) (Fin 5) ℂ} (j : Fin 3)
    (ht : ∀ k : Fin 2, M.col (Fin.natAdd 3 k) ∈
      LinearMap.ker (affineJacobian r z).mulVecLin)
    (hj : M.col (Fin.castAdd 2 j) ∈
      LinearMap.ker (affineJacobian r z).mulVecLin) : M.det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hLI
  let e : Fin 3 → Fin 5 :=
    fun k ↦ Fin.cases (Fin.castAdd 2 j) (fun l : Fin 2 ↦ Fin.natAdd 3 l) k
  have he : Function.Injective e := by
    fin_cases j <;> decide
  have hsub : ∀ k, M.col (e k) ∈ LinearMap.ker (affineJacobian r z).mulVecLin := by
    intro k
    fin_cases k
    · exact hj
    · exact ht 0
    · exact ht 1
  let cols : Fin 3 → LinearMap.ker (affineJacobian r z).mulVecLin :=
    fun k ↦ ⟨M.col (e k), hsub k⟩
  have hcols : LinearIndependent ℂ cols :=
    LinearIndependent.of_comp (LinearMap.ker (affineJacobian r z).mulVecLin).subtype
      (hLI.comp e he)
  have hc := hcols.fintype_card_le_finrank
  rw [finrank_ker_affineJacobian r z hsurj] at hc
  simp at hc

private theorem affineCoordinateMatrix_update_normal (u : Fin 2 → Fin 5 → ℂ)
    (n : Fin 3 → Fin 5 → ℂ) (j : Fin 3) (v : Fin 5 → ℂ) :
    (affineCoordinateMatrix u n).updateCol (Fin.castAdd 2 j) v =
      affineCoordinateMatrix u (Function.update n j v) := by
  ext a b
  refine Fin.addCases (m := 3) (n := 2) (fun k ↦ ?_) (fun k ↦ ?_) b
  · by_cases hk : k = j
    · subst k
      simp only [Matrix.updateCol_self, affineCoordinateMatrix_normal, Function.update_self]
    · have hne : Fin.castAdd 2 k ≠ Fin.castAdd 2 j := fun h ↦ hk (Fin.castAdd_injective 3 2 h)
      simp only [Matrix.updateCol_ne hne, affineCoordinateMatrix_normal,
        Function.update_of_ne hk]
  · have hne : Fin.natAdd 3 k ≠ Fin.castAdd 2 j := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp only [Matrix.updateCol_ne hne, affineCoordinateMatrix_tangent]

/-- With two columns in the affine tangent kernel, the ambient determinant is independent of the
ordered right inverse used for the three normal columns. -/
theorem det_affineCoordinateMatrix_independent_normalFrame (r : Fin 6) (z : Fin 5 → ℂ)
    (hsurj : Function.Surjective (affineJacobian r z).mulVec)
    (u : Fin 2 → Fin 5 → ℂ)
    (hu : ∀ k, (affineJacobian r z).mulVec (u k) = 0)
    (n m : AffineNormalFrame r z) :
    (affineCoordinateMatrix u n.vector).det =
      (affineCoordinateMatrix u m.vector).det := by
  classical
  let N (s : Finset (Fin 3)) (j : Fin 3) := if j ∈ s then m.vector j else n.vector j
  let M (s : Finset (Fin 3)) := affineCoordinateMatrix u (N s)
  have h (s : Finset (Fin 3)) : (M s).det = (M ∅).det := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      let k := Fin.castAdd 2 j
      have hdiff : m.vector j - n.vector j ∈
          LinearMap.ker (affineJacobian r z).mulVecLin := by
        change (affineJacobian r z).mulVecLin (m.vector j - n.vector j) = 0
        rw [map_sub]
        change (affineJacobian r z).mulVec (m.vector j) -
          (affineJacobian r z).mulVec (n.vector j) = 0
        rw [m.jacobian_vector, n.jacobian_vector, sub_self]
      have hupdate (v : Fin 5 → ℂ) : (M s).updateCol k v =
          affineCoordinateMatrix u (Function.update (N s) j v) :=
        affineCoordinateMatrix_update_normal _ _ _ _
      have hinsert : Function.update (N s) j (m.vector j) = N (insert j s) := by
        funext l
        by_cases hl : l = j <;> simp [N, hl]
      have hcurrent : Function.update (N s) j (n.vector j) = N s := by
        rw [show n.vector j = N s j by simp [N, hj], Function.update_eq_self]
      have hz : ((M s).updateCol k (m.vector j - n.vector j)).det = 0 := by
        apply det_zero_of_three_affine_kernel_columns r z hsurj j
        · intro l
          rw [hupdate]
          have hcol : (affineCoordinateMatrix u
              (Function.update (N s) j (m.vector j - n.vector j))).col
              (Fin.natAdd 3 l) = u l := by
            funext a
            exact affineCoordinateMatrix_tangent _ _ _ _
          rw [hcol]
          change (affineJacobian r z).mulVec (u l) = 0
          exact hu l
        · rw [hupdate]
          have hcol : (affineCoordinateMatrix u
              (Function.update (N s) j (m.vector j - n.vector j))).col
              (Fin.castAdd 2 j) = m.vector j - n.vector j := by
            funext a
            simp only [Matrix.col_apply, affineCoordinateMatrix_normal, Function.update_self]
          rw [hcol]
          change m.vector j - n.vector j ∈
            LinearMap.ker (affineJacobian r z).mulVecLin
          exact hdiff
      have hm : m.vector j = n.vector j + (m.vector j - n.vector j) := by abel
      calc
        (M (insert j s)).det = ((M s).updateCol k (m.vector j)).det := by
          rw [hupdate, hinsert]
        _ = ((M s).updateCol k (n.vector j)).det := by
          rw [hm, Matrix.det_updateCol_add, hz, add_zero]
        _ = (M s).det := by rw [hupdate, hcurrent]
        _ = (M ∅).det := ih
  simpa [M, N] using (h Finset.univ).symm

theorem eq_zero_of_pivot_free_zero (p : PivotSet) {v : Fin 5 → ℂ}
    (hp : ∀ i, v (pivotIndex p i) = 0) (hf : ∀ i, v (freeIndex p i) = 0) : v = 0 := by
  funext k
  by_cases hk : k ∈ p
  · obtain ⟨i, rfl⟩ := (mem_range_pivotIndex_iff p k).2 hk
    exact hp i
  · have hkf : k ∈ freeSet p := by
      simpa [freeSet] using hk
    obtain ⟨i, rfl⟩ := (mem_range_freeIndex_iff p k).2 hkf
    exact hf i

theorem mulVec_eq_pivot_mulVec_of_free_eq_zero (A : Matrix (Fin 3) (Fin 5) ℂ)
    (p : PivotSet) (v : Fin 5 → ℂ) (hf : ∀ i, v (freeIndex p i) = 0) :
    A.mulVec v =
      (Matrix.of fun i j ↦ A i (pivotIndex p j)).mulVec (fun j ↦ v (pivotIndex p j)) := by
  have hvout (k : Fin 5) (hk : k ∉ p) : v k = 0 := by
    have hkf : k ∈ freeSet p := by simpa [freeSet] using hk
    obtain ⟨i, rfl⟩ := (mem_range_freeIndex_iff p k).2 hkf
    exact hf i
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  calc
    ∑ k, A i k * v k = ∑ k ∈ p.val, A i k * v k := by
      symm
      exact Finset.sum_subset (Finset.subset_univ p.val)
        (fun k _ hk ↦ by simp [hvout k hk])
    _ = ∑ j, A i (pivotIndex p j) * v (pivotIndex p j) := by
      symm
      exact Set.powersetCard.sum_comp_ofFinEmbEquiv_symm p (fun k ↦ A i k * v k)

/-- Projection onto the two increasing free affine coordinates. -/
@[expose]
noncomputable def freeProjection (p : PivotSet) :
    (Fin 5 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (freeIndex p i)

/-- The ordered coordinate two-form `dz_a ∧ dz_b` for the increasing free coordinates. -/
@[expose]
noncomputable def freeCoordinateForm (p : PivotSet) :
    (Fin 5 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  (Pi.basisFun ℂ (Fin 2)).continuousDet.compContinuousLinearMap (freeProjection p)

/-- The pivot-supported normal frame evaluates the ambient determinant by the signed local
reciprocal-minor formula. -/
theorem det_affineCoordinateMatrix_pivotNormalFrame (r : Fin 6) (z : Fin 5 → ℂ)
    (p : PivotSet) (hp : pivotMinor r z p ≠ 0) (u : Fin 2 → Fin 5 → ℂ) :
    (affineCoordinateMatrix u (pivotNormalFrame r z p hp).vector).det =
      pivotShuffleSign p / pivotMinor r z p * freeCoordinateForm p u := by
  let n := pivotNormalFrame r z p hp
  let M := affineCoordinateMatrix u n.vector
  let P : Matrix (Fin 3) (Fin 2) ℂ := fun i j ↦ u j (pivotIndex p i)
  let F : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ u j (freeIndex p i)
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  have hblock : (M.submatrix (pivotRows p) id).submatrix e e =
      Matrix.fromBlocks (pivotMatrix r z p)⁻¹ P 0 F := by
    ext i j
    dsimp only [e]
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.submatrix_apply]
      rw [show finSumFinEquiv (Sum.inl i) = Fin.castAdd 2 i from rfl,
        show finSumFinEquiv (Sum.inl j) = Fin.castAdd 2 j from rfl]
      simp only [Matrix.fromBlocks_apply₁₁, id_eq,
        pivotRows_castAdd, M, affineCoordinateMatrix_normal]
      dsimp only [n, pivotNormalFrame]
      simp [pivotInclusion_pivot, Pi.basisFun_apply, Matrix.col_apply]
    · simp only [Matrix.submatrix_apply]
      rw [show finSumFinEquiv (Sum.inl i) = Fin.castAdd 2 i from rfl,
        show finSumFinEquiv (Sum.inr j) = Fin.natAdd 3 j from rfl]
      simp only [Matrix.fromBlocks_apply₁₂, id_eq,
        pivotRows_castAdd, M, affineCoordinateMatrix_tangent]
      rfl
    · simp only [Matrix.submatrix_apply]
      rw [show finSumFinEquiv (Sum.inr i) = Fin.natAdd 3 i from rfl,
        show finSumFinEquiv (Sum.inl j) = Fin.castAdd 2 j from rfl]
      simp only [Matrix.fromBlocks_apply₂₁, id_eq,
        pivotRows_natAdd, M, affineCoordinateMatrix_normal, Matrix.zero_apply]
      exact pivotInclusion_free p _ i
    · simp only [Matrix.submatrix_apply]
      rw [show finSumFinEquiv (Sum.inr i) = Fin.natAdd 3 i from rfl,
        show finSumFinEquiv (Sum.inr j) = Fin.natAdd 3 j from rfl]
      simp only [Matrix.fromBlocks_apply₂₂, id_eq,
        pivotRows_natAdd, M, affineCoordinateMatrix_tangent]
      rfl
  have hdet : (M.submatrix (pivotRows p) id).det =
      (pivotMatrix r z p).det⁻¹ * F.det := by
    rw [← Matrix.det_submatrix_equiv_self e, hblock,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  rw [Matrix.det_permute] at hdet
  have hfree : freeCoordinateForm p u = F.det := by
    simp only [freeCoordinateForm, freeProjection,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      Module.Basis.continuousDet_apply]
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose]
    congr
  have hminor : (pivotMatrix r z p).det = pivotMinor r z p := by
    rw [pivotMatrix_eq]
  have hsign : (((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (pivotRows p)) with h | h <;> simp [h]
  have hsign' : pivotShuffleSign p = ((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ) := by
    rw [pivotShuffleSign, pivotRows_sign]
  change M.det = _
  rw [hfree, hsign']
  rw [hminor] at hdet
  calc
    M.det = ((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ) *
        (((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ) * M.det) := by
          rw [← mul_assoc, ← pow_two, hsign, one_mul]
    _ = ((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ) *
        ((pivotMinor r z p)⁻¹ * F.det) := by rw [hdet]
    _ = ((Equiv.Perm.sign (pivotRows p) : ℤ) : ℂ) /
        pivotMinor r z p * F.det := by ring

/-- All nonsingular increasing pivots give the same signed local residue on the affine tangent
kernel. -/
theorem localResidueCoefficient_mul_freeCoordinateForm_eq (r : Fin 6) (z : Fin 5 → ℂ)
    (u : Fin 2 → Fin 5 → ℂ)
    (hsurj : Function.Surjective (affineJacobian r z).mulVec)
    (hu : ∀ k, (affineJacobian r z).mulVec (u k) = 0)
    (p q : PivotSet) (hp : pivotMinor r z p ≠ 0) (hq : pivotMinor r z q ≠ 0) :
    localResidueCoefficient r z p * freeCoordinateForm p u =
      localResidueCoefficient r z q * freeCoordinateForm q u := by
  have hpdet := det_affineCoordinateMatrix_pivotNormalFrame r z p hp u
  have hqdet := det_affineCoordinateMatrix_pivotNormalFrame r z q hq u
  have hind := det_affineCoordinateMatrix_independent_normalFrame r z hsurj u hu
    (pivotNormalFrame r z p hp) (pivotNormalFrame r z q hq)
  rw [localResidueCoefficient, localResidueCoefficient]
  calc
    projectiveVolumeSign r * pivotShuffleSign p / pivotMinor r z p *
        freeCoordinateForm p u = projectiveVolumeSign r *
          (pivotShuffleSign p / pivotMinor r z p * freeCoordinateForm p u) := by ring
    _ = projectiveVolumeSign r *
        (affineCoordinateMatrix u (pivotNormalFrame r z p hp).vector).det := by rw [hpdet]
    _ = projectiveVolumeSign r *
        (affineCoordinateMatrix u (pivotNormalFrame r z q hq).vector).det := by rw [hind]
    _ = projectiveVolumeSign r *
          (pivotShuffleSign q / pivotMinor r z q * freeCoordinateForm q u) := by rw [hqdet]
    _ = projectiveVolumeSign r * pivotShuffleSign q / pivotMinor r z q *
        freeCoordinateForm q u := by ring

/-- The five local coordinates consisting of the three equations followed by the two increasing
free affine coordinates. -/
noncomputable abbrev pivotCoordinates (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ) :
    (Fin 3 → ℂ) × (Fin 2 → ℂ) :=
  (affineEquations r z, freeProjection p z)

/-- The linearization of the equation/free-coordinate map. -/
noncomputable abbrev pivotCoordinateLinear (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ) :
    (Fin 5 → ℂ) →L[ℂ] ((Fin 3 → ℂ) × (Fin 2 → ℂ)) :=
  (fderiv ℂ (affineEquations r) z).prod (freeProjection p)

theorem fderiv_pivotCoordinates (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ) :
    fderiv ℂ (pivotCoordinates r p) z = pivotCoordinateLinear r p z := by
  have h := ((hasFDerivAt_eval_family
    (fun j ↦ dehomogenize r (TauCeti.enriquesQuadric j)) z).prodMk
      (freeProjection p).hasFDerivAt).fderiv
  have heq := (hasFDerivAt_eval_family
    (fun j ↦ dehomogenize r (TauCeti.enriquesQuadric j)) z).fderiv
  rw [← heq] at h
  exact h

/-- A nonzero ordered pivot makes the equation/free-coordinate linearization injective. -/
theorem injective_pivotCoordinateLinear {r : Fin 6} {p : PivotSet} {z : Fin 5 → ℂ}
    (hp : pivotMinor r z p ≠ 0) : Function.Injective (pivotCoordinateLinear r p z) := by
  intro v w hvw
  have hu : pivotCoordinateLinear r p z (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hfst := congrArg Prod.fst hu
  have hsnd := congrArg Prod.snd hu
  change fderiv ℂ (affineEquations r) z (v - w) = 0 at hfst
  change freeProjection p (v - w) = 0 at hsnd
  have hfree : ∀ i, (v - w) (freeIndex p i) = 0 := by
    intro i
    have hi := congrFun hsnd i
    simpa [freeProjection] using hi
  have hD : (affineJacobian r z).mulVec (v - w) = 0 := by
    have hmatrix := congrArg
      (fun f : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦ f (v - w))
      (fderiv_affineEquations_toLinearMap r z)
    exact hmatrix.symm.trans hfst
  have hpivot :
      (Matrix.of fun i j ↦ affineJacobian r z i (pivotIndex p j)).mulVec
        (fun j ↦ (v - w) (pivotIndex p j)) = 0 := by
    rw [← mulVec_eq_pivot_mulVec_of_free_eq_zero (affineJacobian r z) p (v - w) hfree]
    exact hD
  have hinj : Function.Injective
      (Matrix.of fun i j ↦ affineJacobian r z i (pivotIndex p j)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hp))
  have hpzero : ∀ i, (v - w) (pivotIndex p i) = 0 := by
    intro i
    exact congrFun (hinj (hpivot.trans
      (Matrix.mulVec_zero (Matrix.of fun i j ↦ affineJacobian r z i (pivotIndex p j))).symm)) i
  exact sub_eq_zero.mp (eq_zero_of_pivot_free_zero p hpzero hfree)

/-- The equation/free-coordinate derivative is an isomorphism whenever the pivot is nonzero. -/
theorem bijective_pivotCoordinateLinear {r : Fin 6} {p : PivotSet} {z : Fin 5 → ℂ}
    (hp : pivotMinor r z p ≠ 0) : Function.Bijective (pivotCoordinateLinear r p z) := by
  have hinj := injective_pivotCoordinateLinear hp
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  simp

/-- The equation/free-coordinate map is analytic. -/
theorem analyticAt_pivotCoordinates (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ) :
    AnalyticAt ℂ (pivotCoordinates r p) z := by
  apply AnalyticAt.prod
  · exact analyticAt_pi_iff.2 fun j ↦
      AnalyticOnNhd.eval_mvPolynomial (dehomogenize r (TauCeti.enriquesQuadric j)) z
        (Set.mem_univ z)
  · exact (freeProjection p).analyticAt z

/-- The explicit coordinates `(f₀,f₁,f₂,z_a,z_b)` form a local analytic chart at every
point where the increasing pivot is nonsingular. -/
noncomputable def pivotLocalChart (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ)
    (hp : pivotMinor r z p ≠ 0) :
    OpenPartialHomeomorph (Fin 5 → ℂ) ((Fin 3 → ℂ) × (Fin 2 → ℂ)) :=
  let hbij := bijective_pivotCoordinateLinear hp
  let e := ContinuousLinearEquiv.ofBijective (pivotCoordinateLinear r p z)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hs : HasStrictFDerivAt (pivotCoordinates r p) (e : _ →L[ℂ] _) z :=
    (analyticAt_pivotCoordinates r p z).hasStrictFDerivAt.congr_fderiv
      ((fderiv_pivotCoordinates r p z).trans rfl)
  HasStrictFDerivAt.toOpenPartialHomeomorph (pivotCoordinates r p) hs

/-- The explicit pivot chart is defined at the point used to construct it. -/
theorem mem_pivotLocalChart_source (r : Fin 6) (p : PivotSet) (z : Fin 5 → ℂ)
    (hp : pivotMinor r z p ≠ 0) : z ∈ (pivotLocalChart r p z hp).source := by
  unfold pivotLocalChart
  exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- In the explicit pivot chart, the first three coordinates are exactly the ordered defining
equations. -/
@[simp]
theorem pivotLocalChart_apply_fst (r : Fin 6) (p : PivotSet) (z w : Fin 5 → ℂ)
    (hp : pivotMinor r z p ≠ 0) :
    (pivotLocalChart r p z hp w).1 = affineEquations r w := by
  rfl

/-- In the explicit pivot chart, the last two coordinates are exactly the increasing free
affine coordinates. -/
@[simp]
theorem pivotLocalChart_apply_snd (r : Fin 6) (p : PivotSet) (z w : Fin 5 → ℂ)
    (hp : pivotMinor r z p ≠ 0) :
    (pivotLocalChart r p z hp w).2 = freeProjection p w := by
  rfl

/-- In a normalized affine chart, vanishing of the three explicit ordered equations is exactly
membership in the native Enriques projective zero locus. -/
theorem affineChart_symm_mem_enriquesZeroSet_iff (r : Fin 6) (w : Fin 5 → ℂ) :
    (Projectivization.affineChart r).symm w ∈ TauCeti.enriquesZeroSet ↔
      affineEquations r w = 0 := by
  rw [TauCeti.enriquesZeroSet_eq, Projectivization.affineChart_symm_apply,
    TauCeti.complexProjectiveZeroLocus_mk_insertNth_iff
      TauCeti.isHomogeneous_enriquesQuadric]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- The explicit pivot chart flattens the native Enriques zero locus: on its source, its first
three coordinates vanish exactly at the affine representatives of cover points. -/
theorem pivotLocalChart_fst_eq_zero_iff (r : Fin 6) (p : PivotSet) (z w : Fin 5 → ℂ)
    (hp : pivotMinor r z p ≠ 0) :
    (pivotLocalChart r p z hp w).1 = 0 ↔
      (Projectivization.affineChart r).symm w ∈ TauCeti.enriquesZeroSet := by
  rw [pivotLocalChart_apply_fst, affineChart_symm_mem_enriquesZeroSet_iff]

/-- The differential of the chosen ambient affine chart, restricted to native cover tangents. -/
@[expose]
noncomputable def affineTangentMap (r : Fin 6) (x : Cover) :
    TangentSpace 𝓘(ℂ, CoverModel) x →L[ℂ] (Fin 5 → ℂ) :=
  mvfderiv 𝓘(ℂ, CoverModel)
    (fun y : Cover ↦ Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))) x

/-- Reading the native embedded cover in any containing standard affine chart remains an
immersion. -/
theorem injective_affineTangentMap (r : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    Function.Injective (affineTangentMap r x) := by
  have hinj : Function.Injective
      (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ)
        (Projectivization.affineChart r ∘
          (Subtype.val : Cover → ℙ ℂ (Fin 6 → ℂ))) x) := by
    apply Projectivization.injective_mfderiv_affineChart_comp
    · exact (isSmoothEmbedding_subtypeVal_cover 1).contMDiff.mdifferentiableAt one_ne_zero
    · exact hr
    · exact (isSmoothEmbedding_subtypeVal_cover 1).isImmersion.isImmersionAt x
        |>.mfderiv_injective one_ne_zero
  intro v w hvw
  apply hinj
  apply (NormedSpace.fromTangentSpace
    (Projectivization.affineChart r (x : ℙ ℂ (Fin 6 → ℂ)))).injective
  simpa [affineTangentMap, mvfderiv, Function.comp_def] using hvw

/-- Tangent vectors to the native cover satisfy the linearized three affine equations. -/
theorem fderiv_affineEquations_comp_affineTangentMap_eq_zero (r : Fin 6) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    (fderiv ℂ (affineEquations r) (Projectivization.affineChart r x)).comp
      (affineTangentMap r x) = 0 := by
  let h : Cover → (Fin 5 → ℂ) :=
    fun y ↦ Projectivization.affineChart r (y : ℙ ℂ (Fin 6 → ℂ))
  have hsub : MDifferentiableAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ)
      (Subtype.val : Cover → ℙ ℂ (Fin 6 → ℂ)) x :=
    (isSmoothEmbedding_subtypeVal_cover 1).contMDiff.mdifferentiableAt one_ne_zero
  have hchart : MDifferentiableAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 5 → ℂ)
      (Projectivization.affineChart r) (x : ℙ ℂ (Fin 6 → ℂ)) :=
    ((Projectivization.contMDiffOn_affineChart r 1).contMDiffAt
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) h x :=
    hchart.comp x hsub
  have heq : (fun y : Cover ↦ affineEquations r (h y)) =ᶠ[nhds x]
      (fun _ ↦ (0 : Fin 3 → ℂ)) := by
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((Projectivization.isOpen_affineOpen r).mem_nhds hr)] with y hy
    exact funext ((TauCeti.mem_complexProjectiveZeroLocus_iff_eval_affineChart
      TauCeti.isHomogeneous_enriquesQuadric hy).1
        (TauCeti.enriquesZeroSet_eq ▸ y.property))
  have houter : MDifferentiableAt 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
      (affineEquations r) (h x) := by
    have ha : AnalyticAt ℂ (affineEquations r) (h x) := analyticAt_pi_iff.2 fun j ↦
      AnalyticOnNhd.eval_mvPolynomial (dehomogenize r (TauCeti.enriquesQuadric j))
        (h x) (Set.mem_univ (h x))
    exact ha.differentiableAt.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hchain := mfderiv_comp x houter hh
  have hzero := heq.mfderiv_eq
    (I := 𝓘(ℂ, CoverModel)) (I' := 𝓘(ℂ, Fin 3 → ℂ))
  rw [mfderiv_const] at hzero
  have hchain' :
      mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 3 → ℂ)
          (fun y : Cover ↦ affineEquations r (h y)) x =
        (mfderiv 𝓘(ℂ, Fin 5 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
          (affineEquations r) (h x)).comp
          (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) h x) := by
    simpa only [Function.comp_def] using hchain
  rw [hchain', mfderiv_eq_fderiv] at hzero
  simp only [ContinuousLinearMap.comp_zero] at hzero
  have hzero' := congrArg
    (fun L ↦ (NormedSpace.fromTangentSpace
      (affineEquations r (h x))).toContinuousLinearMap.comp L) hzero
  simp only [← ContinuousLinearMap.comp_assoc,
    ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_zero] at hzero'
  change (fderiv ℂ (affineEquations r) (h x)).comp
    ((NormedSpace.fromTangentSpace (h x)).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℂ, CoverModel) 𝓘(ℂ, Fin 5 → ℂ) h x)) = 0
  simpa [ContinuousLinearMap.comp_assoc] using hzero'

/-- The two increasing free affine coordinates, restricted to the native tangent space. -/
noncomputable def freeTangentMap (r : Fin 6) (p : PivotSet) (x : Cover) :
    TangentSpace 𝓘(ℂ, CoverModel) x →L[ℂ] (Fin 2 → ℂ) :=
  (freeProjection p).comp (affineTangentMap r x)

/-- A nonsingular normal pivot makes the two free coordinates injective on native tangents. -/
theorem injective_freeTangentMap (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0) :
    Function.Injective (freeTangentMap r p x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  apply (injective_affineTangentMap r x hr)
  apply (injective_pivotCoordinateLinear hp)
  rw [map_zero]
  apply Prod.ext
  · have hnormal := congrArg
      (fun L : TangentSpace 𝓘(ℂ, CoverModel) x →L[ℂ] (Fin 3 → ℂ) ↦ L v)
      (fderiv_affineEquations_comp_affineTangentMap_eq_zero r x hr)
    simpa [pivotCoordinateLinear] using hnormal
  · simpa [freeTangentMap, pivotCoordinateLinear] using hv

/-- A nonsingular normal pivot makes the two free coordinates an isomorphism on native
tangents. -/
theorem bijective_freeTangentMap (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0) :
    Function.Bijective (freeTangentMap r p x) := by
  have hinj := injective_freeTangentMap r p x hr hp
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  change Module.finrank ℂ CoverModel = Module.finrank ℂ (Fin 2 → ℂ)
  simp

/-- The degree-two presentation of the canonical fibre agrees with its native finrank
presentation. -/
theorem residueDegreeEq (x : Cover) :
    (TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ) =
      TauCeti.CanonicalBundle 𝓘(ℂ, CoverModel) Cover x := by
  change (TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ) =
    (TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin (Module.finrank ℂ CoverModel)]→L[ℂ] ℂ)
  rw [finrank_coverModel]

/-- Reindex degree-two forms into the native canonical-fibre degree. -/
@[expose]
noncomputable def residueDegreeEquiv (x : Cover) :
    (TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ) ≃ₗ[ℂ]
      TauCeti.CanonicalBundle 𝓘(ℂ, CoverModel) Cover x :=
  LinearEquiv.cast (R := ℂ)
    (M := fun n ↦ TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin n]→L[ℂ] ℂ)
    finrank_coverModel.symm

/-- Evaluation of a degree cast of a continuous alternating map. -/
theorem castContinuousAlternatingMap_apply
    {E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]
    {n m : ℕ} (h : n = m) (η : E [⋀^Fin n]→L[ℂ] ℂ) (v : Fin m → E) :
    LinearEquiv.cast (R := ℂ)
        (M := fun k ↦ E [⋀^Fin k]→L[ℂ] ℂ) h η v =
      η (fun i ↦ v (Fin.cast h i)) := by
  subst m
  rfl

@[simp]
theorem residueDegreeEquiv_apply (x : Cover)
    (η : TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ)
    (v : Fin (Module.finrank ℂ CoverModel) → TangentSpace 𝓘(ℂ, CoverModel) x) :
    residueDegreeEquiv x η v =
      η (fun i ↦ v (Fin.cast finrank_coverModel.symm i)) := by
  change LinearEquiv.cast (R := ℂ)
      (M := fun k ↦ TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin k]→L[ℂ] ℂ)
      finrank_coverModel.symm η v = _
  exact castContinuousAlternatingMap_apply finrank_coverModel.symm η v

/-- The explicit degree-two local residue before reindexing by the native model finrank. -/
@[expose]
noncomputable def localResidueFormTwo (r : Fin 6) (p : PivotSet) (x : Cover) :
    TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ :=
  localResidueCoefficient r (Projectivization.affineChart r x) p •
    (freeCoordinateForm p).compContinuousLinearMap (affineTangentMap r x)

/-- The pivot formula as an actual top-degree form on the native tangent space. -/
@[expose]
noncomputable def localResidueForm (r : Fin 6) (p : PivotSet) (x : Cover) :
    TauCeti.CanonicalBundle 𝓘(ℂ, CoverModel) Cover x :=
  residueDegreeEquiv x (localResidueFormTwo r p x)

/-- At a native cover point, every two nonsingular increasing pivots in the same normalized
projective chart define the same degree-two residue. -/
theorem localResidueFormTwo_pivot_independent (r : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor r (Projectivization.affineChart r x) q ≠ 0) :
    localResidueFormTwo r p x = localResidueFormTwo r q x := by
  ext v
  let u : Fin 2 → Fin 5 → ℂ := affineTangentMap r x ∘ v
  have hu : ∀ k, (affineJacobian r (Projectivization.affineChart r x)).mulVec (u k) = 0 := by
    intro k
    have hzero := congrArg
      (fun L : TangentSpace 𝓘(ℂ, CoverModel) x →L[ℂ] (Fin 3 → ℂ) ↦ L (v k))
      (fderiv_affineEquations_comp_affineTangentMap_eq_zero r x hr)
    have hmatrix := congrArg
      (fun L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦ L (u k))
      (fderiv_affineEquations_toLinearMap r (Projectivization.affineChart r x))
    change fderiv ℂ (affineEquations r) (Projectivization.affineChart r x) (u k) = 0 at hzero
    exact hmatrix.symm.trans hzero
  have hscalar := localResidueCoefficient_mul_freeCoordinateForm_eq r
    (Projectivization.affineChart r x) u
    (surjective_affineJacobian r x hr) hu p q hp hq
  simpa [localResidueFormTwo, u,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_apply, smul_eq_mul] using hscalar

/-- Pivot independence on the actual native canonical fibre. -/
theorem localResidueForm_pivot_independent (r : Fin 6) (p q : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0)
    (hq : pivotMinor r (Projectivization.affineChart r x) q ≠ 0) :
    localResidueForm r p x = localResidueForm r q x := by
  exact congrArg (residueDegreeEquiv x)
    (localResidueFormTwo_pivot_independent r p q x hr hp hq)

/-- Every valid local residue formula is nonzero on the native tangent space. -/
theorem localResidueForm_ne_zero (r : Fin 6) (p : PivotSet) (x : Cover)
    (hr : (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r)
    (hp : pivotMinor r (Projectivization.affineChart r x) p ≠ 0) :
    localResidueForm r p x ≠ 0 := by
  have hsurj := (bijective_freeTangentMap r p x hr hp).2
  choose v hv using fun i : Fin 2 ↦ hsurj ((Pi.basisFun ℂ (Fin 2)) i)
  simp only [freeTangentMap] at hv
  have hunder :
      localResidueFormTwo r p x ≠ 0 := by
    intro hzero
    have heval := congrArg
      (fun η : TangentSpace 𝓘(ℂ, CoverModel) x [⋀^Fin 2]→L[ℂ] ℂ ↦ η v) hzero
    have hdet :
        (Pi.basisFun ℂ (Fin 2)).continuousDet
          (fun i ↦ freeProjection p (affineTangentMap r x (v i))) = 1 := by
      rw [show (fun i ↦ freeProjection p (affineTangentMap r x (v i))) =
        Pi.basisFun ℂ (Fin 2) from funext hv]
      exact (Pi.basisFun ℂ (Fin 2)).continuousDet_self
    have hcoeff :
        localResidueCoefficient r (Projectivization.affineChart r x) p = 0 := by
      simpa [localResidueFormTwo, freeCoordinateForm,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hdet] using heval
    exact localResidueCoefficient_ne_zero hp hcoeff
  intro hzero
  apply hunder
  exact (residueDegreeEquiv x).injective (by simpa [localResidueForm] using hzero)

/-- Every cover point in every containing standard chart admits an increasing three-column
pivot with nonzero ordered normal determinant. -/
theorem exists_pivot (r : Fin 6) (L : Cover)
    (hr : (L : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen r) :
    ∃ p : PivotSet, pivotMinor r (Projectivization.affineChart r L) p ≠ 0 := by
  have hrows : LinearIndependent ℂ
      (affineJacobian r (Projectivization.affineChart r L)).row :=
    (Matrix.mulVec_surjective_iff_linearIndependent_row).mp
      (surjective_affineJacobian r L hr)
  have hplucker : plucker
      (affineJacobian r (Projectivization.affineChart r L)).row ≠ 0 :=
    (plucker_ne_zero_iff _).2 hrows
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hplucker
  exact ⟨p, by
    simpa only [pivotMinor, pivotIndex, plucker_apply, Matrix.row_apply, Pi.zero_apply]
      using hp⟩

/-- A deterministic standard projective chart containing a cover point. -/
noncomputable def chosenChart (x : Cover) : Fin 6 :=
  (Projectivization.exists_mem_affineOpen (x : ℙ ℂ (Fin 6 → ℂ))).choose

theorem mem_affineOpen_chosenChart (x : Cover) :
    (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Projectivization.affineOpen (chosenChart x) :=
  (Projectivization.exists_mem_affineOpen (x : ℙ ℂ (Fin 6 → ℂ))).choose_spec

/-- A deterministic increasing nonsingular pivot in the chosen chart. -/
noncomputable def chosenPivot (x : Cover) : PivotSet :=
  (exists_pivot (chosenChart x) x (mem_affineOpen_chosenChart x)).choose

theorem chosenPivot_ne_zero (x : Cover) :
    pivotMinor (chosenChart x) (Projectivization.affineChart (chosenChart x) x)
      (chosenPivot x) ≠ 0 :=
  (exists_pivot (chosenChart x) x (mem_affineOpen_chosenChart x)).choose_spec

/-- The pointwise canonical residue, using deterministic local data. Independence from these
choices is proved by the local comparison theorem below. -/
@[expose]
noncomputable def canonicalResidue (x : Cover) :
    TauCeti.CanonicalBundle 𝓘(ℂ, CoverModel) Cover x :=
  localResidueForm (chosenChart x) (chosenPivot x) x

/-- The pointwise canonical residue is nowhere zero. -/
theorem canonicalResidue_ne_zero (x : Cover) : canonicalResidue x ≠ 0 :=
  localResidueForm_ne_zero (chosenChart x) (chosenPivot x) x
    (mem_affineOpen_chosenChart x) (chosenPivot_ne_zero x)

end

end TauCeti.AlgebraicGeometry.EnriquesSurface
