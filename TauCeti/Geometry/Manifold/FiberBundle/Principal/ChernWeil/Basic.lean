/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.MultilinearPow
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic

/-!
# Chern–Weil forms

Let `P → B` be a smooth principal `G`-bundle, `A` a connection form on `P` with curvature `F_A`, and
`f` an invariant polynomial of degree `k` on the Lie algebra `𝔤` of `G`
(`TauCeti.Lie.invariantPolynomials`). The `2k`-form `f(F_A ∧ ⋯ ∧ F_A)` on the total space vanishes
on vertical vectors, because the curvature does, and is invariant under the right action, because
`R_g^* F_A = Ad(g⁻¹) ∘ F_A` and `f` is invariant. So it is the pullback of a unique form on the
base, the **Chern–Weil form** `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm`. No factor
`2πi` is included, and no factorial beyond those of the wedge product.

**Closedness.** By the Bianchi identity `dF_A = -[A ∧ F_A]`, the form `dF_A` vanishes on horizontal
vectors, so by the Leibniz rule `d(f(F_A ∧ ⋯ ∧ F_A))` does as well. As every tangent vector of the
base is the image of a horizontal vector, the Chern–Weil form is closed
(`TauCeti.PrincipalBundle.IsConnectionForm.isClosed_chernWeilForm`).

**Naturality.** Let `Φ : P' → P` be a smooth map over `u : B' → B`, where `P'` is a principal bundle
for a group `G'` and `Φ (x · g) = Φ x · φ(g)` for a smooth homomorphism `φ : G' → G`. If connection
forms correspond, `Φ^* A = dφ ∘ A'`, then `u^* f(A) = (φ^* f)(A')`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_chernWeilForm_of_eq_mapCoeff`; the equivariance
of `Φ` is not needed for the identity). For `φ = id` this is the
naturality under pullback
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_chernWeilForm`), and for `u = id` and a gauge
transformation `Φ` it is gauge invariance
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_mpullback_gaugeMap`). For `u = id` there is
also a version for polynomials whose values are related by a linear map
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_mapCoeff`).

In degree one, an invariant polynomial is an `Ad`-invariant linear map `L`, and its Chern–Weil
form is the central curvature form `c_L(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_eq_chernWeilForm`).

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm hβ hA`: the linear map sending an
  invariant polynomial `f` of degree `k` to its Chern–Weil `2k`-form on the base.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Proposition 9.3.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §1.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k m : ℕ}

/-- **Invariant polynomials of tensorial forms are basic.** For a tensorial form `η` of type `Ad`
and an invariant polynomial `f`, the form `f(η ∧ ⋯ ∧ η)` vanishes on vertical vectors and is
invariant under the right action, so it is basic for the bundle projection. -/
theorem IsAdTensorialForm.isBasic_multilinearWedgePow
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG m} (hη : IsAdTensorialForm η)
    (f : Lie.invariantPolynomials IG G W k) :
    RoughForm.IsBasic (V := W) IB (proj G P) (SmoothForm.multilinearWedgePow f.val η).val := by
  refine isBasic_proj_of_mpullback_eq (fun x v j hj ↦ ?_) fun g ↦ ?_
  · rw [SmoothForm.multilinearWedgePow_apply]
    refine f.val.multilinearWedgePow_apply_eq_zero (E := EB × EG) j fun w i hw ↦ ?_
    exact hη.apply_eq_zero_of_mfderiv_proj_eq_zero w (j := i) (hw ▸ hj)
  · rw [← SmoothForm.coe_mpullback _ (contMDiff_const_smul (op g)),
      SmoothForm.mpullback_multilinearWedgePow, hη.mpullback_op_smul]
    refine congrArg Subtype.val ((SmoothForm.multilinearWedgePow_mapCoeff (V := EG) (V' := EG)
      f.val (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) η).trans ?_)
    exact congrArg (SmoothForm.multilinearWedgePow · η)
      (Lie.invariantPolynomials_compContinuousLinearMap_adjoint f g⁻¹)

namespace IsConnectionForm

variable [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- The **Chern–Weil form** of a connection form `A` and an invariant polynomial `f` of degree `k`:
the `2k`-form on the base whose pullback along the bundle projection is `f(F_A ∧ ⋯ ∧ F_A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_chernWeilForm`). It is linear in `f`.
Here `β` is the bracket of the Lie algebra, read on the model space. -/
def chernWeilForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    Lie.invariantPolynomials IG G W k →ₗ[ℝ] SmoothForm IB B W (2 * k) where
  toFun f := SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG)
    (ManifoldTotalSpace.proj_surjective G P) _
    ((hA.isAdTensorialForm_gaugeCurvature hβ).isBasic_multilinearWedgePow f)
  map_add' f f' := (SmoothForm.eq_descendedForm_iff.2 (by
    rw [map_add, SmoothForm.mpullback_descendedForm, SmoothForm.mpullback_descendedForm,
      Submodule.coe_add, SmoothForm.add_multilinearWedgePow])).symm
  map_smul' c f := (SmoothForm.eq_descendedForm_iff.2 (by
    rw [map_smul, SmoothForm.mpullback_descendedForm, Submodule.coe_smul, RingHom.id_apply,
      SmoothForm.smul_multilinearWedgePow])).symm

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-- The Chern–Weil form is the unique form on the base pulling back to `f(F_A ∧ ⋯ ∧ F_A)`. -/
theorem eq_chernWeilForm_iff (hA : IsConnectionForm A) {f : Lie.invariantPolynomials IG G W k}
    {φ : SmoothForm IB B W (2 * k)} :
    φ = hA.chernWeilForm hβ f ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) φ =
        SmoothForm.multilinearWedgePow f.val (gaugeCurvature β A) :=
  SmoothForm.eq_descendedForm_iff

/-- The Chern–Weil form pulls back to `f(F_A ∧ ⋯ ∧ F_A)` on the total space. -/
@[simp]
theorem mpullback_proj_chernWeilForm (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G W k) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.chernWeilForm hβ f) =
      SmoothForm.multilinearWedgePow f.val (gaugeCurvature β A) :=
  hA.eq_chernWeilForm_iff.1 rfl

/-- The Chern–Weil form, evaluated on images of tangent vectors of the total space under the
derivative of the projection, is `f(F_A ∧ ⋯ ∧ F_A)`. -/
theorem chernWeilForm_apply_mfderiv (hA : IsConnectionForm A)
    (f : Lie.invariantPolynomials IG G W k) (x : ManifoldTotalSpace G P)
    (v : Fin (2 * k) → TangentSpace (IB.prod IG) x) :
    (hA.chernWeilForm hβ f).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      (SmoothForm.multilinearWedgePow f.val (gaugeCurvature β A)).val x v :=
  SmoothForm.descendedForm_apply_mfderiv x v

/-- In degree zero, the Chern–Weil form is the constant function `f`. -/
theorem chernWeilForm_zero_val (hA : IsConnectionForm A) (f : Lie.invariantPolynomials IG G W 0) :
    (hA.chernWeilForm hβ f).val = RoughForm.ofFunction IB fun _ ↦ f.val 0 := by
  funext b
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  ext v
  have h := hA.chernWeilForm_apply_mfderiv (hβ := hβ) f x 0
  rw [SmoothForm.multilinearWedgePow_zero, RoughForm.ofFunction_apply] at h
  rw [RoughForm.ofFunction_apply, ← h]
  exact congrArg _ (Subsingleton.elim (α := Fin 0 → TangentSpace IB (proj G P x)) _ _)

/-- A continuous linear map `L` of the values of `f` moves out of the Chern–Weil form: the form of
`L ∘ f` is `L` applied to the form of `f`. For `L` the inclusion `ℝ → ℂ` this compares the real and
the complex Chern–Weil forms. -/
theorem chernWeilForm_invariantPolynomialMapCoeff {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] (hA : IsConnectionForm A) (L : W →L[ℝ] W')
    (f : Lie.invariantPolynomials IG G W k) :
    hA.chernWeilForm hβ (Lie.invariantPolynomialMapCoeff L f) =
      SmoothForm.mapCoeff L (hA.chernWeilForm hβ f) := by
  refine (hA.eq_chernWeilForm_iff.2 ?_).symm
  rw [SmoothForm.mpullback_mapCoeff, hA.mpullback_proj_chernWeilForm,
    SmoothForm.mapCoeff_multilinearWedgePow, Lie.coe_invariantPolynomialMapCoeff]

/-- The Chern–Weil form commutes with transport along an equality of degrees `k = l`. -/
theorem chernWeilForm_cast {l : ℕ} (hA : IsConnectionForm A) (h : k = l)
    (f : Lie.invariantPolynomials IG G W k) :
    hA.chernWeilForm hβ (LinearEquiv.cast (R := ℝ)
        (M := fun q : ℕ ↦ Lie.invariantPolynomials IG G W q) h f) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B W q) (congrArg (2 * ·) h)
        (hA.chernWeilForm hβ f) := by
  subst h
  rfl

/-- **Degree one.** For an invariant polynomial `f` of degree one given by an `Ad`-invariant
linear map `L`, `f(X) = L X`, the Chern–Weil form of `f` is the central curvature form `c_L(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`). -/
theorem curvaturePairing_eq_chernWeilForm (hA : IsConnectionForm A) {L : EG →L[ℝ] W}
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X)
    (f : Lie.invariantPolynomials IG G W 1) (hf : ∀ v, f.val v = L (v 0)) :
    hA.curvaturePairing hβ hL = hA.chernWeilForm hβ f := by
  refine (hA.eq_curvaturePairing_iff.2 ((hA.mpullback_proj_chernWeilForm f).trans ?_)).symm
  refine SmoothBundleForm.ext fun x v ↦ ?_
  rw [SmoothForm.multilinearWedgePow_apply]
  -- The tangent spaces of the total space are read in the model space `EB × EG`.
  refine (ContinuousMultilinearMap.multilinearWedgePow_one_apply (E := EB × EG) f.val
    ((gaugeCurvature β A).val x) v).trans ?_
  -- The degree `2 * 1` reduces to `2`, so the reindexing `Fin.cast` is the identity.
  rw [hf, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Fin.cast_refl]
  exact congrArg (fun w ↦ L ((gaugeCurvature β A).val x w)) (Function.comp_id v)

/-! ### Closedness -/

section Closed

/-- **Chern–Weil forms are closed** (Dupont, Proposition 9.3). -/
theorem isClosed_chernWeilForm (hA : IsConnectionForm A) (f : Lie.invariantPolynomials IG G W k) :
    (hA.chernWeilForm hβ f).IsClosed := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine SmoothBundleForm.ext fun b v ↦ ?_
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose w hw hwv using fun i ↦ hA.exists_mem_horizontalDistribution_mfderiv_proj_eq x (v i)
  obtain rfl : (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (w i)) = v := funext hwv
  rw [← SmoothForm.mpullback_apply _ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG),
    ← SmoothForm.mextDerivₗ_mpullback, hA.mpullback_proj_chernWeilForm]
  exact SmoothForm.mextDerivₗ_multilinearWedgePow_apply_eq_zero f.val
    (S := horizontalDistribution A x) (fun v hv ↦ mextDerivₗ_gaugeCurvature_apply_eq_zero β
      (Lie.skew_of_eq_lie hβ) (Lie.leibniz_of_eq_lie hβ) A fun i ↦
        mem_horizontalDistribution.1 (hv i)) hw

end Closed

/-! ### Naturality -/

section Naturality

variable {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] [IB'.Boundaryless]

omit [IB'.Boundaryless] in
/-- Pulling the Chern–Weil form of `A` back along `u : B' → B` and then to the total space of `P'`
gives `f(F ∧ ⋯ ∧ F)` for the curvature `F` of `Φ^* A`, where `Φ : P' → P` lies over `u`. -/
private theorem mpullback_proj_mpullback_chernWeilForm (hA : IsConnectionForm A)
    {EG' : Type*} [NormedAddCommGroup EG'] [NormedSpace ℝ EG']
    {HG' : Type*} [TopologicalSpace HG'] {IG' : ModelWithCorners ℝ EG' HG'}
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace HG' G'] [LieGroup IG' ∞ G']
    {P' : B' → Type*} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
    [FiberBundle G' P'] [ContMDiffFiberBundle ∞ G' P' IB' IG']
    {Φ : ManifoldTotalSpace G' P' → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB'.prod IG') (IB.prod IG) ∞ Φ) {u : B' → B} (hu : ContMDiff IB' IB ∞ u)
    (hΦu : ∀ x, proj G P (Φ x) = u (proj G' P' x)) (f : Lie.invariantPolynomials IG G W k) :
    SmoothForm.mpullback (proj G' P') (ManifoldTotalSpace.contMDiff_proj ∞ G' P' IB' IG')
        (SmoothForm.mpullback u hu (hA.chernWeilForm hβ f)) =
      SmoothForm.multilinearWedgePow f.val (gaugeCurvature β (SmoothForm.mpullback Φ hΦ A)) := by
  have hcomp : proj G P ∘ Φ = u ∘ proj G' P' := funext hΦu
  rw [SmoothForm.mpullback_mpullback,
    ← SmoothForm.mpullback_congr ((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).comp hΦ) _ hcomp,
    ← SmoothForm.mpullback_mpullback Φ (proj G P) hΦ
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG), hA.mpullback_proj_chernWeilForm,
    SmoothForm.mpullback_multilinearWedgePow, mpullback_gaugeCurvature]

/-- **Naturality of Chern–Weil forms under homomorphisms and bundle maps.** Let `P'` be a principal
`G'`-bundle over `B'` with connection form `A'`, let `φ : G' → G` be a smooth homomorphism, and let
`Φ : P' → P` be a smooth map over `u : B' → B` with `Φ^* A = dφ ∘ A'`. Then the Chern–Weil form of
`A` and `f` pulls back along `u` to that of `A'` and `φ^* f`. -/
theorem mpullback_chernWeilForm_of_eq_mapCoeff (hA : IsConnectionForm A)
    {EG' : Type*} [NormedAddCommGroup EG'] [NormedSpace ℝ EG'] [FiniteDimensional ℝ EG']
    {HG' : Type*} [TopologicalSpace HG'] {IG' : ModelWithCorners ℝ EG' HG'} [IG'.Boundaryless]
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace HG' G'] [LieGroup IG' ∞ G']
    {P' : B' → Type*} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
    [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
    [ContMDiffFiberBundle ∞ G' P' IB' IG']
    {A' : SmoothForm (IB'.prod IG') (ManifoldTotalSpace G' P') EG' 1} (hA' : IsConnectionForm A')
    {β' : EG' →L[ℝ] EG' →L[ℝ] EG'} (hβ' : ∀ a b : GroupLieAlgebra IG' G', β' a b = ⁅a, b⁆)
    (φ : ContMDiffMonoidMorphism IG' IG ∞ G' G)
    {Φ : ManifoldTotalSpace G' P' → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB'.prod IG') (IB.prod IG) ∞ Φ) {u : B' → B} (hu : ContMDiff IB' IB ∞ u)
    (hΦu : ∀ x, proj G P (Φ x) = u (proj G' P' x))
    (hΦA : SmoothForm.mpullback Φ hΦ A = SmoothForm.mapCoeff (F := EG') (G := EG)
      (φ.toMonoidHom.groupLieAlgebraMap IG' IG) A')
    (f : Lie.invariantPolynomials IG G W k) :
    SmoothForm.mpullback u hu (hA.chernWeilForm hβ f) =
      hA'.chernWeilForm hβ' (Lie.invariantPolynomialComap φ.toMonoidHom f) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EG' := FiniteDimensional.completeSpace ℝ EG'
  let L : EG' →L[ℝ] EG := φ.toMonoidHom.groupLieAlgebraMap IG' IG
  have hL (a b : EG') : L (β' a b) = β (L a) (L b) := by
    refine (congrArg L (hβ' a b)).trans (Eq.trans ?_ (hβ (L a) (L b)).symm)
    exact ContMDiffMonoidMorphism.groupLieAlgebraMap_lie φ a b
  rw [eq_chernWeilForm_iff, Lie.coe_invariantPolynomialComap,
    mpullback_proj_mpullback_chernWeilForm hA hΦ hu hΦu, hΦA]
  exact (congrArg (SmoothForm.multilinearWedgePow f.val) (mapCoeff_gaugeCurvature β' β L hL A').symm
    ).trans (SmoothForm.multilinearWedgePow_mapCoeff f.val L (gaugeCurvature β' A'))

/-- **Naturality of Chern–Weil forms under pullback.** For a smooth map `Φ : P' → P` of principal
`G`-bundles over `u : B' → B` such that `Φ^* A` is a connection form (for example, `Φ`
equivariant), the Chern–Weil forms of `A` pull back along `u` to those of `Φ^* A`. -/
theorem mpullback_chernWeilForm (hA : IsConnectionForm A)
    {P' : B' → Type*} [TopologicalSpace (TotalSpace G P')] [∀ b, TopologicalSpace (P' b)]
    [FiberBundle G P'] [∀ b, MulAction Gᵐᵒᵖ (P' b)] [PrincipalBundle G P']
    [ContMDiffFiberBundle ∞ G P' IB' IG]
    {Φ : ManifoldTotalSpace G P' → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB'.prod IG) (IB.prod IG) ∞ Φ) {u : B' → B} (hu : ContMDiff IB' IB ∞ u)
    (hΦu : ∀ x, proj G P (Φ x) = u (proj G P' x))
    (hA' : IsConnectionForm (SmoothForm.mpullback Φ hΦ A))
    (f : Lie.invariantPolynomials IG G W k) :
    SmoothForm.mpullback u hu (hA.chernWeilForm hβ f) = hA'.chernWeilForm hβ f :=
  (eq_chernWeilForm_iff hA').2 (mpullback_proj_mpullback_chernWeilForm hA hΦ hu hΦu f)

/-- **Naturality under the structure group.** Let `P'` be a principal `G'`-bundle over the same base
`B` with connection form `A'`, let `φ : G' → G` be a smooth homomorphism, and let `Φ : P' → P` be a
smooth map over the identity of `B` with `Φ^* A = dφ ∘ A'`; for instance, `A` is the pushforward of
`A'` along `Φ` (`TauCeti.PrincipalBundle.pushforwardForm`). Then the Chern–Weil form of `A` and `f`
is that of `A'` and `φ^* f`. -/
theorem chernWeilForm_eq_of_eq_mapCoeff (hA : IsConnectionForm A)
    {EG' : Type*} [NormedAddCommGroup EG'] [NormedSpace ℝ EG'] [FiniteDimensional ℝ EG']
    {HG' : Type*} [TopologicalSpace HG'] {IG' : ModelWithCorners ℝ EG' HG'} [IG'.Boundaryless]
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace HG' G'] [LieGroup IG' ∞ G']
    {P' : B → Type*} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
    [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
    [ContMDiffFiberBundle ∞ G' P' IB IG']
    {A' : SmoothForm (IB.prod IG') (ManifoldTotalSpace G' P') EG' 1} (hA' : IsConnectionForm A')
    {β' : EG' →L[ℝ] EG' →L[ℝ] EG'} (hβ' : ∀ a b : GroupLieAlgebra IG' G', β' a b = ⁅a, b⁆)
    (φ : ContMDiffMonoidMorphism IG' IG ∞ G' G)
    {Φ : ManifoldTotalSpace G' P' → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB.prod IG') (IB.prod IG) ∞ Φ)
    (hΦu : ∀ x, proj G P (Φ x) = proj G' P' x)
    (hΦA : SmoothForm.mpullback Φ hΦ A = SmoothForm.mapCoeff (F := EG') (G := EG)
      (φ.toMonoidHom.groupLieAlgebraMap IG' IG) A')
    (f : Lie.invariantPolynomials IG G W k) :
    hA.chernWeilForm hβ f =
      hA'.chernWeilForm hβ' (Lie.invariantPolynomialComap φ.toMonoidHom f) := by
  rw [← hA.mpullback_chernWeilForm_of_eq_mapCoeff hA' hβ' φ hΦ contMDiff_id hΦu hΦA f,
    SmoothForm.mpullback_id, LinearMap.id_apply]

/-- **Chern–Weil forms of an extension with other values.** Let `Φ^* A = dφ ∘ A'` as in
`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm_eq_of_eq_mapCoeff`, and let `L : W → W'` be
a continuous linear map. If the `W'`-valued invariant polynomial `f` satisfies `f(dφ X) = L (f'(X))`
for a `W`-valued invariant polynomial `f'` on the Lie algebra of `G'`, then the Chern–Weil form of
`A` and `f` is `L` applied to that of `A'` and `f'`. For `L` the inclusion `ℝ → ℂ` and `A` the
complexification of a real connection `A'`, this compares the real and complex Chern–Weil forms. -/
theorem chernWeilForm_eq_mapCoeff (hA : IsConnectionForm A)
    {EG' : Type*} [NormedAddCommGroup EG'] [NormedSpace ℝ EG'] [FiniteDimensional ℝ EG']
    {HG' : Type*} [TopologicalSpace HG'] {IG' : ModelWithCorners ℝ EG' HG'} [IG'.Boundaryless]
    {G' : Type*} [Group G'] [TopologicalSpace G'] [ChartedSpace HG' G'] [LieGroup IG' ∞ G']
    {P' : B → Type*} [TopologicalSpace (TotalSpace G' P')] [∀ b, TopologicalSpace (P' b)]
    [FiberBundle G' P'] [∀ b, MulAction G'ᵐᵒᵖ (P' b)] [PrincipalBundle G' P']
    [ContMDiffFiberBundle ∞ G' P' IB IG']
    {A' : SmoothForm (IB.prod IG') (ManifoldTotalSpace G' P') EG' 1} (hA' : IsConnectionForm A')
    {β' : EG' →L[ℝ] EG' →L[ℝ] EG'} (hβ' : ∀ a b : GroupLieAlgebra IG' G', β' a b = ⁅a, b⁆)
    (φ : ContMDiffMonoidMorphism IG' IG ∞ G' G)
    {Φ : ManifoldTotalSpace G' P' → ManifoldTotalSpace G P}
    (hΦ : ContMDiff (IB.prod IG') (IB.prod IG) ∞ Φ)
    (hΦu : ∀ x, proj G P (Φ x) = proj G' P' x)
    (hΦA : SmoothForm.mpullback Φ hΦ A = SmoothForm.mapCoeff (F := EG') (G := EG)
      (φ.toMonoidHom.groupLieAlgebraMap IG' IG) A')
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (L : W →L[ℝ] W')
    (f : Lie.invariantPolynomials IG G W' k) (f' : Lie.invariantPolynomials IG' G' W k)
    (hf : ∀ X : EG', f.val (fun _ ↦ φ.toMonoidHom.groupLieAlgebraMap IG' IG X) =
      L (f'.val fun _ ↦ X)) :
    hA.chernWeilForm hβ f = SmoothForm.mapCoeff L (hA'.chernWeilForm hβ' f') := by
  rw [hA.chernWeilForm_eq_of_eq_mapCoeff hA' hβ' φ hΦ hΦu hΦA,
    ← chernWeilForm_invariantPolynomialMapCoeff]
  refine congrArg _ (Lie.invariantPolynomials_ext fun X ↦ ?_)
  rw [Lie.invariantPolynomialComap_apply, hf X, Lie.invariantPolynomialMapCoeff_apply]

end Naturality

/-- **Gauge invariance of Chern–Weil forms**: the pullback of `A` along the gauge transformation
`x ↦ x · u(x)` has the same Chern–Weil forms as `A`. -/
@[simp]
theorem chernWeilForm_mpullback_gaugeMap (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG)
    (f : Lie.invariantPolynomials IG G W k) :
    (hA.mpullback_gaugeMap hu).chernWeilForm hβ f = hA.chernWeilForm hβ f := by
  rw [← hA.mpullback_chernWeilForm (hβ := hβ)
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup hu)) contMDiff_id (proj_gaugeMap u)
    (hA.mpullback_gaugeMap hu) f, SmoothForm.mpullback_id, LinearMap.id_apply]

end IsConnectionForm

end TauCeti.PrincipalBundle
