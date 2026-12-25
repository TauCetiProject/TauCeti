/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Transgression
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial

/-!
# Chern–Weil forms and transgression on the trivial bundle

Let `G` be a Lie group with Lie algebra `𝔤`, and let `a` be a `𝔤`-valued one-form on a manifold `B`,
for instance on an open subset of `ℝ^d`. It is the potential of a connection on the trivial bundle
`B × G` (`TauCeti.PrincipalBundle.unitSectionConnectionForm`). For an invariant polynomial `f` on
`𝔤` of degree `k`, this file compares the Chern–Weil theory of this connection with the forms on `B`
written in terms of `a`:

* the Chern–Weil form is `f(F_a ∧ ⋯ ∧ F_a)`, where `F_a = da + ½ [a ∧ a]`;
* the transgression form from the product connection is
  `T_f(a) = k ∫₀¹ f(F_t ∧ ⋯ ∧ F_t ∧ a) dt`, where `F_t = t da + ½ t² [a ∧ a]`
  (`TauCeti.gaugeTransgression`).

Hence `f(F_a ∧ ⋯ ∧ F_a)` is closed, and it is the exterior derivative of `T_f(a)`.

## Main results

* `TauCeti.PrincipalBundle.chernWeilForm_unitSectionConnectionForm`: the Chern–Weil form of the
  connection with potential `a` is `f(F_a ∧ ⋯ ∧ F_a)`.
* `TauCeti.isClosed_multilinearWedgePow_gaugeCurvature`: `f(F_a ∧ ⋯ ∧ F_a)` is closed.
* `TauCeti.mextDerivₗ_gaugeTransgression`: `d T_f(a) = f(F_a ∧ ⋯ ∧ F_a)`.
* `TauCeti.PrincipalBundle.chernWeilTransgression_trivialConnectionForm`: the transgression form
  from the product connection to the connection with potential `a` is `T_f(a)`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Proposition 9.3 and Theorem 9.5.
-/

public section

noncomputable section

open Bundle Manifold Set
open TauCeti.ManifoldTotalSpace (contMDiff_proj contMDiff_pullback_iff contMDiff_pullbackFstLift
  contMDiff_unitSection homeomorph proj pullbackFstLift pullbackFstLift_homeomorph unitSection
  unitSection_def)
open scoped ContDiff

namespace TauCeti

variable {B : Type*} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

namespace PrincipalBundle

variable (B G) in
/-- The unit section `b ↦ (b, 1)` is a section of the projection. -/
private theorem proj_comp_unitSection : proj G (Bundle.Trivial B G) ∘ unitSection B G = id :=
  funext fun b ↦ by
    rw [Function.comp_apply, unitSection_def]
    exact ManifoldTotalSpace.proj_homeomorph (E := Bundle.Trivial B G) G b (1 : G)

/-- The potential of the product connection in the unit section vanishes. -/
@[simp]
theorem mpullback_unitSection_trivialConnectionForm :
    SmoothForm.mpullback (unitSection B G) (contMDiff_unitSection (IB := IB) (IF := IG))
      (trivialConnectionForm B G IB IG) = 0 := by
  have hc : ManifoldTotalSpace.trivialFiberCoord B G ∘ unitSection B G = fun _ ↦ (1 : G) :=
    funext fun b ↦ by
      rw [Function.comp_apply, unitSection_def]
      exact ManifoldTotalSpace.trivialFiberCoord_homeomorph b (1 : G)
  rw [trivialConnectionForm_def, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ contMDiff_const hc]
  refine SmoothBundleForm.ext fun b v ↦ ?_
  rw [SmoothForm.mpullback_apply, mfderiv_const]
  exact ((leftMaurerCartanForm IG G).val 1).map_coord_zero 0 rfl

/-- The section `(b, t) ↦ (b, 1)` of the pullback of the trivial bundle to `B × ℝ`. -/
private def pathSection (p : B × ℝ) :
    ManifoldTotalSpace G ((ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯) *ᵖ
      (Bundle.Trivial B G)) :=
  homeomorph G _ ⟨p, (1 : G)⟩

omit [IsManifold IB ∞ B] in
private theorem pullbackFstLift_comp_pathSection :
    pullbackFstLift ∘ pathSection (IB := IB) (B := B) (G := G) = unitSection B G ∘ Prod.fst :=
  funext fun p ↦ by
    rw [Function.comp_apply, Function.comp_apply, unitSection_def]
    exact pullbackFstLift_homeomorph (E := Bundle.Trivial B G) p.1 p.2 (1 : G)

omit [IsManifold IB ∞ B] in
private theorem proj_comp_pathSection :
    proj G _ ∘ pathSection (IB := IB) (B := B) (G := G) = id :=
  funext fun p ↦ by
    rw [Function.comp_apply, pathSection]
    exact ManifoldTotalSpace.proj_homeomorph G p _

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
private theorem contMDiff_pathSection :
    ContMDiff (IB.prod 𝓘(ℝ)) ((IB.prod 𝓘(ℝ)).prod IG) ∞
      (pathSection (IB := IB) (B := B) (G := G)) := by
  refine (contMDiff_pullback_iff (IF := IG) ContMDiffMap.fst ContMDiffMap.fst.contMDiff).2 ⟨?_, ?_⟩
  · exact contMDiff_id.congr fun p ↦ rfl
  · refine ((contMDiff_unitSection (IB := IB) (IF := IG)).comp contMDiff_fst).congr fun p ↦ ?_
    rw [Function.comp_apply, unitSection_def]
    rfl

/-- In the section `(b, t) ↦ (b, 1)`, the affine path from the product connection to the connection
with potential `a` is `t a`. -/
private theorem mpullback_pathSection_affinePathForm (a : SmoothForm IB B EG 1) :
    SmoothForm.mpullback pathSection contMDiff_pathSection
      (affinePathForm (trivialConnectionForm B G IB IG) (unitSectionConnectionForm IG G a)) =
        a.rayForm := by
  have hlift (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (Bundle.Trivial B G)) EG 1) :
      SmoothForm.mpullback pathSection contMDiff_pathSection
        (SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A) =
          SmoothForm.mpullback Prod.fst contMDiff_fst (SmoothForm.mpullback (unitSection B G)
            (contMDiff_unitSection (IB := IB) (IF := IG)) A) := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ pullbackFstLift_comp_pathSection A
  refine SmoothBundleForm.ext fun p v ↦ ?_
  have h₀ := congrArg (fun φ : SmoothForm (IB.prod 𝓘(ℝ)) (B × ℝ) EG 1 ↦ φ.val p v)
    (hlift (trivialConnectionForm B G IB IG))
  have h₁ := congrArg (fun φ : SmoothForm (IB.prod 𝓘(ℝ)) (B × ℝ) EG 1 ↦ φ.val p v)
    (hlift (unitSectionConnectionForm IG G a))
  simp only [mpullback_unitSection_trivialConnectionForm, map_zero,
    mpullback_unitSection_unitSectionConnectionForm] at h₀ h₁
  rw [SmoothForm.mpullback_apply] at h₀ h₁
  rw [affinePathForm_def, SmoothForm.mpullback_apply, Submodule.coe_add, Pi.add_apply,
    _root_.add_apply, SmoothForm.coe_funSMulₗ, _root_.smul_apply, Submodule.coe_sub, Pi.sub_apply,
    _root_.sub_apply, SmoothForm.rayForm_def, SmoothForm.coe_funSMulₗ, _root_.smul_apply]
  refine (congrArg₂ (· + ·) h₀ (congrArg₂ (x' := p.2) (· • ·) ?_
    (congrArg₂ (· - ·) h₁ h₀))).trans ?_
  · exact congrArg Prod.snd (congrFun proj_comp_pathSection p)
  · exact (zero_add _).trans (congrArg _ (sub_zero _))

variable [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

/-- **The Chern–Weil form of a connection on the trivial bundle** with potential `a` is
`f(F_a ∧ ⋯ ∧ F_a)`, for the curvature `F_a = da + ½ [a ∧ a]` of `a`. -/
@[simp]
theorem chernWeilForm_unitSectionConnectionForm (a : SmoothForm IB B EG 1)
    (f : Lie.invariantPolynomials IG G W k) :
    (isConnectionForm_unitSectionConnectionForm IG G a).chernWeilForm hβ f =
      SmoothForm.multilinearWedgePow f.val (gaugeCurvature β a) := by
  have h := congrArg (SmoothForm.mpullback (unitSection B G)
    (contMDiff_unitSection (IB := IB) (IF := IG)))
    ((isConnectionForm_unitSectionConnectionForm IG G a).mpullback_proj_chernWeilForm (hβ := hβ) f)
  rwa [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ contMDiff_id
    (proj_comp_unitSection B G), SmoothForm.mpullback_id, LinearMap.id_apply,
    SmoothForm.mpullback_multilinearWedgePow,
    mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm] at h

/-- **The transgression form on the trivial bundle.** The transgression form from the product
connection to the connection with potential `a` is `T_f(a)`. -/
theorem chernWeilTransgression_trivialConnectionForm (a : SmoothForm IB B EG 1)
    (f : Lie.invariantPolynomials IG G W (k + 1)) :
    IsConnectionForm.chernWeilTransgression hβ isConnectionForm_trivialConnectionForm
        (isConnectionForm_unitSectionConnectionForm IG G a) f =
      gaugeTransgression β f.val a := by
  have h := congrArg (SmoothForm.mpullback pathSection contMDiff_pathSection)
    (IsConnectionForm.mpullback_proj_chernWeilPathForm (hβ := hβ)
      isConnectionForm_trivialConnectionForm
      (isConnectionForm_unitSectionConnectionForm IG G a) f)
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ contMDiff_id
    proj_comp_pathSection, SmoothForm.mpullback_id, LinearMap.id_apply,
    SmoothForm.mpullback_multilinearWedgePow, mpullback_gaugeCurvature,
    mpullback_pathSection_affinePathForm] at h
  rw [IsConnectionForm.chernWeilTransgression_def, h, gaugeTransgression_def]

end PrincipalBundle

section Potential

variable [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)

include hβ

/-- **Invariant polynomials of a curvature are closed**: `d f(F_a ∧ ⋯ ∧ F_a) = 0` for a `𝔤`-valued
one-form `a` and an invariant polynomial `f` on `𝔤`. -/
theorem isClosed_multilinearWedgePow_gaugeCurvature (f : Lie.invariantPolynomials IG G W k)
    (a : SmoothForm IB B EG 1) :
    (SmoothForm.multilinearWedgePow f.val (gaugeCurvature β a)).IsClosed := by
  rw [← PrincipalBundle.chernWeilForm_unitSectionConnectionForm hβ]
  exact PrincipalBundle.IsConnectionForm.isClosed_chernWeilForm _ f

/-- **The transgression formula** `d T_f(a) = f(F_a ∧ ⋯ ∧ F_a)`, for a `𝔤`-valued one-form `a` and
an invariant polynomial `f` of positive degree on `𝔤`. -/
theorem mextDerivₗ_gaugeTransgression [CompleteSpace W]
    (f : Lie.invariantPolynomials IG G W (k + 1)) (a : SmoothForm IB B EG 1) :
    mextDerivₗ IB (2 * k + 1) (gaugeTransgression β f.val a) =
      SmoothForm.multilinearWedgePow f.val (gaugeCurvature β a) :=
  mextDerivₗ_gaugeTransgression_of_isClosed β f.val a
    (isClosed_multilinearWedgePow_gaugeCurvature hβ f a.rayForm)

/-- The transgression form of a flat one-form is closed. -/
theorem isClosed_gaugeTransgression_of_gaugeCurvature_eq_zero [CompleteSpace W]
    (f : Lie.invariantPolynomials IG G W (k + 1)) {a : SmoothForm IB B EG 1}
    (ha : gaugeCurvature β a = 0) : (gaugeTransgression β f.val a).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, mextDerivₗ_gaugeTransgression hβ, ha,
    SmoothForm.multilinearWedgePow_succ, map_zero]

omit [IB.Boundaryless] [IG.Boundaryless] in
/-- **The transgression form is invariant under constant gauge transformations**:
`T_f(Ad(g) a) = T_f(a)`. -/
theorem gaugeTransgression_mapCoeff_adjoint (f : Lie.invariantPolynomials IG G W (k + 1)) (g : G)
    (a : SmoothForm IB B EG 1) :
    gaugeTransgression β f.val
        (SmoothForm.mapCoeff (F := EG) (G := EG)
          (Lie.adjointContinuousLinearMap (I := IG) g : EG →L[ℝ] EG) a) =
      gaugeTransgression β f.val a := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : LieGroup IG (minSmoothness ℝ 3) G :=
    have : LieGroup IG 3 G := .of_le (n := ∞) (by norm_cast)
    LieGroup.minSmoothness_of_isRCLikeNormedField
  let L : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG) g
  have hL (x y : GroupLieAlgebra IG G) : L (β x y) = β (L x) (L y) :=
    (congrArg L (hβ x y)).trans
      ((Lie.adjointContinuousLinearMap_lie (I := IG) g x y).trans (hβ (L x) (L y)).symm)
  exact (gaugeTransgression_mapCoeff β β L hL f.val a).trans
    (congrArg (gaugeTransgression β · a)
      (Lie.invariantPolynomials_compContinuousLinearMap_adjoint f g))

end Potential

end TauCeti
