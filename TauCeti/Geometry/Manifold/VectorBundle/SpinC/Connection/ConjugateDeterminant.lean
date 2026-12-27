/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Conjugate
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.SmoothConjugate

/-!
# Conjugation of connections on the determinant line of a `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ(n)` structure with principal bundle `P` and determinant circle bundle
`det s`, and let `s' = s.chargeConj` be its charge conjugate. The determinant line of `s'` is the
conjugate of that of `s`. The bundle `P` maps to both circle bundles, by `ι : p ↦ [p, 1]` and
`ι' : p ↦ [[p, 1], 1]`, and the *conjugate* `Ā` of a connection form `A` on `det s` is the
connection form on `det s'` with

`ι'^* Ā = -ι^* A`.

The maps `ι` and `ι'` are equivariant along the determinant and along its composite with charge
conjugation `χ`, whose differentials are opposite. Hence `Ā` exists and is unique
(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isConnectionForm_mpullback_eq_neg`), and
`A ↦ Ā` is a bijection from the connections on `det s` to those on `det s'`. This supplies the
conjugate connection which is a hypothesis of
`TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm` and of the comparison
of the Dirac operators of `s` and `s'`.

## Main definitions

* `TauCeti.SpinCStructure.detConnectionChargeConjEquiv`: the bijection `A ↦ Ā` of the connection
  forms on the determinant circle bundles (`TauCeti.SpinCStructure.DetConnection`).

## Main results

* `TauCeti.SpinCStructure.mpullback_detConnectionChargeConjEquiv` and
  `TauCeti.SpinCStructure.eq_detConnectionChargeConjEquiv`: the equation `ι'^* Ā = -ι^* A`
  characterizes `Ā`; `TauCeti.SpinCStructure.mpullback_detConnectionChargeConjEquiv_symm` is the
  same equation for the inverse.
* `TauCeti.SpinCStructure.circleCurvature_detConnectionChargeConjEquiv`: `F_Ā = -F_A`, and
  `TauCeti.SpinCStructure.circleCurvature_detConnectionChargeConjEquiv_symm` for the inverse.
* `TauCeti.SpinCStructure.coe_detConnectionChargeConjEquiv_add_mpullback_proj`: the conjugate of
  `A + π^* a` is `Ā - π^* a`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

variable (s : SpinCStructure F E n)

/-- The differential of `det ∘ χ` is minus the differential of `det`. -/
private theorem groupLieAlgebraMap_det_comp_chargeConj_eq_neg :
    ((det (realCliffordForm n 0) hQ).comp χ).groupLieAlgebraMap IC (𝓡 1) =
      -(det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC (𝓡 1) :=
  (MonoidHom.groupLieAlgebraMap_comp _ _ ((contMDiff_realDet n hQ).mdifferentiableAt (by simp))
    ((contMDiff_realChargeConj n hQ).mdifferentiableAt (by simp))).trans
      (groupLieAlgebraMap_det_comp_chargeConj n hQ)

/-- The map `ι' : p ↦ [[p, 1], 1]` from `P` to the determinant circle bundle of `s'`. -/
private abbrev conjDetInl (b : B) (p : s.P b) : spinCDetCircleBundle n hQ s.chargeConj.P b :=
  Extend.inl _ (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun
    (s.chargeConjInl b p)

/-- The map `ι' : p ↦ [[p, 1], 1]` is equivariant along `det ∘ χ`. -/
private theorem conjDetInl_op_smul (b : B) (p : s.P b) (g : SpinC) :
    s.conjDetInl b (op g • p) =
      op ((det (realCliffordForm n 0) hQ).comp χ g) • s.conjDetInl b p := by
  rw [conjDetInl, chargeConjInl_smul]
  exact inl_op_smul_spinCDetCircleBundle n hQ _ _

/-- The map `ι'` is the composite of `p ↦ [p, 1]` with the canonical map of `s'`. -/
private theorem fiberwiseMap_conjDetInl :
    fiberwiseMap (F := SpinC) (F' := Circle) s.conjDetInl =
      fiberwiseMap (F := SpinC) (F' := Circle) (fun b (q : s.chargeConj.P b) ↦
          (Extend.inl _ (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun q :
            spinCDetCircleBundle n hQ s.chargeConj.P b)) ∘
        fiberwiseMap (F := SpinC) (F' := SpinC) (E' := s.chargeConj.P) s.chargeConjInl :=
  ManifoldTotalSpace.fiberwiseMap_comp (E' := s.chargeConj.P) _ s.chargeConjInl

/-- The map `ι' : p ↦ [[p, 1], 1]` is smooth. -/
private theorem contMDiff_conjDetInl :
    ContMDiff (IB.prod IC) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := SpinC) (F' := Circle) s.conjDetInl) := by
  rw [fiberwiseMap_conjDetInl]
  exact (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.chargeConj.P) n hQ).comp
    s.contMDiff_fiberwiseMap_chargeConjInl

variable [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB
      (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))]

variable [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- For a connection form `A` on the determinant circle bundle of `s` there is exactly one
connection form `A'` on that of `s'` with `ι'^* A' = -ι^* A`. -/
private theorem existsUnique_conjugate (A : s.DetConnection IB) :
    ∃! A' : SmoothForm (IB.prod (𝓡 1))
        (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
        (EuclideanSpace ℝ (Fin 1)) 1,
      IsConnectionForm A' ∧ SmoothForm.mpullback _ s.contMDiff_conjDetInl A' =
        -SmoothForm.mpullback _
          (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) A.val :=
  A.isConnectionForm.existsUnique_isConnectionForm_mpullback_eq_neg
    (hf := contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
    (hf' := s.contMDiff_conjDetInl)
    (φ' := (det (realCliffordForm n 0) hQ).comp χ)
    (contMDiff_realDet n hQ) ((contMDiff_realDet n hQ).comp (contMDiff_realChargeConj n hQ))
    (fun _ _ _ ↦ inl_op_smul_spinCDetCircleBundle n hQ _ _) s.conjDetInl_op_smul
    groupLieAlgebraMap_det_comp_chargeConj_eq_neg

/-- Every connection form `A'` on the determinant circle bundle of `s'` satisfies
`ι^* A = -ι'^* A'` for exactly one connection form `A` on that of `s`. -/
private theorem existsUnique_conjugate_symm (A' : s.chargeConj.DetConnection IB) :
    ∃! A : SmoothForm (IB.prod (𝓡 1))
        (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P)) (EuclideanSpace ℝ (Fin 1)) 1,
      IsConnectionForm A ∧ SmoothForm.mpullback _
          (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) A =
        -SmoothForm.mpullback _ s.contMDiff_conjDetInl A'.val :=
  A'.isConnectionForm.existsUnique_isConnectionForm_mpullback_eq_neg
    (hf := s.contMDiff_conjDetInl)
    (hf' := contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
    (φ := (det (realCliffordForm n 0) hQ).comp χ)
    ((contMDiff_realDet n hQ).comp (contMDiff_realChargeConj n hQ)) (contMDiff_realDet n hQ)
    s.conjDetInl_op_smul (fun _ _ _ ↦ inl_op_smul_spinCDetCircleBundle n hQ _ _)
    (by rw [groupLieAlgebraMap_det_comp_chargeConj_eq_neg, neg_neg])

/-- **Conjugation of connections on the determinant line**: the bijection `A ↦ Ā` from the
connection forms on the determinant circle bundle of `s` to those on that of the charge conjugate,
characterized by `ι'^* Ā = -ι^* A` for `ι : p ↦ [p, 1]` and `ι' : p ↦ [[p, 1], 1]`. -/
def detConnectionChargeConjEquiv : s.DetConnection IB ≃ s.chargeConj.DetConnection IB where
  toFun A := ⟨(s.existsUnique_conjugate A).choose,
    mem_connectionForms_iff.2 (s.existsUnique_conjugate A).choose_spec.1.1⟩
  invFun A' := ⟨(s.existsUnique_conjugate_symm A').choose,
    mem_connectionForms_iff.2 (s.existsUnique_conjugate_symm A').choose_spec.1.1⟩
  left_inv A := Subtype.ext <| (s.existsUnique_conjugate_symm _).unique
    (s.existsUnique_conjugate_symm _).choose_spec.1 ⟨A.isConnectionForm,
      (neg_eq_iff_eq_neg.2 (s.existsUnique_conjugate A).choose_spec.1.2).symm⟩
  right_inv A' := Subtype.ext <| (s.existsUnique_conjugate _).unique
    (s.existsUnique_conjugate _).choose_spec.1 ⟨A'.isConnectionForm,
      (neg_eq_iff_eq_neg.2 (s.existsUnique_conjugate_symm A').choose_spec.1.2).symm⟩

/-- The conjugate connection satisfies `ι'^* Ā = -ι^* A`. -/
private theorem mpullback_conjDetInl_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    SmoothForm.mpullback _ s.contMDiff_conjDetInl (s.detConnectionChargeConjEquiv A).val =
      -SmoothForm.mpullback _
          (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) A.val :=
  (s.existsUnique_conjugate A).choose_spec.1.2

/-- **The defining property of the conjugate connection**: the pullback of `Ā` along
`p ↦ [[p, 1], 1]` is minus the pullback of `A` along `p ↦ [p, 1]`. -/
theorem mpullback_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl)
          (s.detConnectionChargeConjEquiv A).val =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A.val :=
  (SmoothForm.mpullback_congr _ s.contMDiff_conjDetInl s.fiberwiseMap_conjDetInl.symm _).trans
    (s.mpullback_conjDetInl_detConnectionChargeConjEquiv A)

/-- **The defining property of the inverse of conjugation**: the pullback of `A` along
`p ↦ [p, 1]` is minus the pullback of its conjugate `Ā` along `p ↦ [[p, 1], 1]`. -/
theorem mpullback_detConnectionChargeConjEquiv_symm (A' : s.chargeConj.DetConnection IB) :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        (s.detConnectionChargeConjEquiv.symm A').val =
      -SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl) A'.val :=
  (s.existsUnique_conjugate_symm A').choose_spec.1.2.trans <| congrArg Neg.neg <|
    SmoothForm.mpullback_congr s.contMDiff_conjDetInl _ s.fiberwiseMap_conjDetInl _

/-- **Uniqueness of the conjugate connection**: a connection form whose pullback along
`p ↦ [[p, 1], 1]` is minus the pullback of `A` along `p ↦ [p, 1]` is `Ā`. -/
theorem eq_detConnectionChargeConjEquiv {A : s.DetConnection IB}
    {A' : s.chargeConj.DetConnection IB}
    (h : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
          (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl) A'.val =
        -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
          A.val) :
    A' = s.detConnectionChargeConjEquiv A :=
  Subtype.ext <| (s.existsUnique_conjugate A).unique
    ⟨A'.isConnectionForm, (SmoothForm.mpullback_congr s.contMDiff_conjDetInl _
      s.fiberwiseMap_conjDetInl _).trans h⟩
    ⟨(s.detConnectionChargeConjEquiv A).isConnectionForm,
      s.mpullback_conjDetInl_detConnectionChargeConjEquiv A⟩

/-- **Conjugation negates the curvature**: `F_Ā = -F_A`. -/
@[simp]
theorem circleCurvature_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    (s.detConnectionChargeConjEquiv A).isConnectionForm.circleCurvature =
      -A.isConnectionForm.circleCurvature :=
  A.isConnectionForm.circleCurvature_eq_neg_of_mpullback_eq_neg _
    (s.mpullback_conjDetInl_detConnectionChargeConjEquiv A)

/-- **The inverse of conjugation negates the curvature**: `F_A = -F_Ā`. -/
@[simp]
theorem circleCurvature_detConnectionChargeConjEquiv_symm (A' : s.chargeConj.DetConnection IB) :
    (s.detConnectionChargeConjEquiv.symm A').isConnectionForm.circleCurvature =
      -A'.isConnectionForm.circleCurvature := by
  conv_rhs => rw [← s.detConnectionChargeConjEquiv.apply_symm_apply A']
  rw [circleCurvature_detConnectionChargeConjEquiv, neg_neg]

/-- **Conjugation reverses translations**: the conjugate of `A + π^* a` is `Ā - π^* a`, for a
`u(1)`-valued one-form `a` on the base. -/
theorem coe_detConnectionChargeConjEquiv_add_mpullback_proj (A : s.DetConnection IB)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    (s.detConnectionChargeConjEquiv
        ⟨_, mem_connectionForms_iff.2 (A.isConnectionForm.add_mpullback_proj a)⟩).val =
      (s.detConnectionChargeConjEquiv A).val +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) (-a) :=
  (s.existsUnique_conjugate _).unique
    ⟨(s.detConnectionChargeConjEquiv _).isConnectionForm,
      s.mpullback_conjDetInl_detConnectionChargeConjEquiv _⟩
    ⟨(s.detConnectionChargeConjEquiv A).isConnectionForm.add_mpullback_proj (-a),
      mpullback_add_mpullback_proj_neg_eq_neg_of_mpullback_eq_neg
        (s.mpullback_conjDetInl_detConnectionChargeConjEquiv A) a⟩

end TauCeti.SpinCStructure
