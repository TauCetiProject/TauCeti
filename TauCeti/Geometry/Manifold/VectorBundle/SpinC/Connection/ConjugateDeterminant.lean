/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Conjugate
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward.Inversion
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ChargeConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.SmoothConjugate

/-!
# The conjugate connection on the determinant of the charge conjugate

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle of rank `n`, with principal
bundle `P` and determinant circle bundle `P ×_det U(1)`, and let `s' = s.chargeConj` be its charge
conjugate, with principal bundle `P ×_χ Spinᶜ(n)`. Charge conjugation `χ` inverts the determinant,
`det (χ g) = (det g)⁻¹`, so

`[p, z] ↦ [[p, 1], z⁻¹]`

is a well-defined map from the determinant circle bundle of `s` to that of `s'` which inverts the
circle (`TauCeti.SpinCStructure.detCircleChargeConj`). It is smooth, and a connection form `A` on
the determinant circle bundle of `s` has a unique conjugate `Ā` on that of `s'`, pulling back to
`-A` (`TauCeti.SpinCStructure.conjDetConnection`). It satisfies the relation between determinant
connections under which charge conjugation of spinors intertwines the `Spinᶜ` connections
(`TauCeti.SpinCStructure.mpullback_conjDetConnection_inl_chargeConjInl`,
`TauCeti.SpinCStructure.covariantDerivative_halfSpinorBundleChargeConjEquiv`), its curvature is
`F_Ā = -F_A`, and the conjugate of `A + i θ` is `Ā - i θ`. Conjugation is a bijection from the
connections on the determinant of `s` to those on the determinant of `s'`
(`TauCeti.SpinCStructure.detConnectionChargeConjEquiv`).

## Main definitions

* `TauCeti.SpinCStructure.detCircleChargeConj`: the map `[p, z] ↦ [[p, 1], z⁻¹]`.
* `TauCeti.SpinCStructure.conjDetConnection`: the conjugate connection `Ā`.
* `TauCeti.SpinCStructure.detConnectionChargeConjEquiv`: the bijection `A ↦ Ā` of the connection
  forms on the determinant circle bundles (`TauCeti.SpinCStructure.DetConnection`).

## Main results

* `TauCeti.SpinCStructure.contMDiff_fiberwiseMap_detCircleChargeConj`: `[p, z] ↦ [[p, 1], z⁻¹]` is
  smooth.
* `TauCeti.SpinCStructure.isConnectionForm_conjDetConnection`,
  `TauCeti.SpinCStructure.eq_conjDetConnection_iff`: the conjugate connection is the unique
  connection form pulling back to `-A`.
* `TauCeti.SpinCStructure.bijOn_conjDetConnection`: `A ↦ Ā` is a bijection of connection forms.
* `TauCeti.SpinCStructure.circleCurvature_conjDetConnection`: `F_Ā = -F_A`.
* `TauCeti.SpinCStructure.conjDetConnection_add_mpullback_proj_mapCoeff`: the conjugate of
  `A + i θ` is `Ā - i θ`.
* `TauCeti.SpinCStructure.conjDetConnection_add_mpullback_proj_circleLogDeriv`: conjugation is
  equivariant for the gauge actions on connections along `u ↦ u⁻¹`.
* `TauCeti.SpinCStructure.mpullback_detConnectionChargeConjEquiv` and
  `TauCeti.SpinCStructure.eq_detConnectionChargeConjEquiv`: `Ā` is characterized by its pullback
  along `p ↦ [[p, 1], 1]`, which is minus the pullback of `A` along `p ↦ [p, 1]`;
  `TauCeti.SpinCStructure.mpullback_detConnectionChargeConjEquiv_symm` is the same equation for the
  inverse.
* `TauCeti.SpinCStructure.circleCurvature_detConnectionChargeConjEquiv`,
  `TauCeti.SpinCStructure.circleCurvature_detConnectionChargeConjEquiv_symm`: the bijection and its
  inverse negate the curvature.
* `TauCeti.SpinCStructure.coe_detConnectionChargeConjEquiv_add_mpullback_proj`: the conjugate of
  `A + π^* a` is `Ā - π^* a`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- `Spinᶜ(n)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ

/-- Charge conjugation of `Spinᶜ(n)` as a homomorphism. -/
local notation "χ" => MonoidHom.ofClass (spinCGroup.chargeConj (realCliffordForm n 0) hQ)

/-- The determinant character `det : Spinᶜ(n) → U(1)` as a homomorphism. -/
local notation "δ" =>
  ContinuousMonoidHom.toMonoidHom (detContinuousMonoidHom (realCliffordForm n 0) hQ)

/-- The determinant character is continuous. -/
local notation "hδ" =>
  ContinuousMonoidHom.continuous_toFun (detContinuousMonoidHom (realCliffordForm n 0) hQ)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  (s : SpinCStructure F E n)

/-! ### The conjugation of determinant circle bundles -/

/-- `p ↦ [[p, 1], 1]` is equivariant along the inverse of the determinant character, since
`det (χ g) = (det g)⁻¹`. -/
private theorem inl_chargeConjInl_op_smul (x : B) (p : s.P x) (g : SpinC) :
    (Extend.inl δ hδ (s.chargeConjInl x (op g • p)) :
        spinCDetCircleBundle n hQ s.chargeConj.P x) =
      op (invMonoidHom (δ g)) • Extend.inl δ hδ (s.chargeConjInl x p) := by
  rw [chargeConjInl_smul]
  refine (inl_op_smul_spinCDetCircleBundle n hQ (s.chargeConjInl x p) (χ g)).trans ?_
  refine congrArg (fun z : Circle ↦ op z • Extend.inl δ hδ (s.chargeConjInl x p))
    ((det_chargeConj (realCliffordForm n 0) hQ g).trans ?_)
  exact (congrArg Inv.inv (detContinuousMonoidHom_apply (realCliffordForm n 0) hQ g)).symm

/-- **The conjugation of determinant circle bundles** `[p, z] ↦ [[p, 1], z⁻¹]`, from the determinant
circle bundle of a `Spinᶜ` structure to that of its charge conjugate. It is well defined because
charge conjugation inverts the determinant, and it inverts the action of the circle
(`TauCeti.SpinCStructure.detCircleChargeConj_op_smul`). -/
def detCircleChargeConj (x : B) (q : spinCDetCircleBundle n hQ s.P x) :
    spinCDetCircleBundle n hQ s.chargeConj.P x :=
  Extend.mapOfEquivariant δ hδ invMonoidHom (fun x p ↦ Extend.inl δ hδ (s.chargeConjInl x p))
    s.inl_chargeConjInl_op_smul x q

-- The evaluation lemmas are tried before `ContinuousMonoidHom.coe_toMonoidHom` rewrites the
-- determinant homomorphism inside the point `[p, z]`.
/-- **The conjugation of determinant circle bundles in a frame**: `[p, z] ↦ [[p, 1], z⁻¹]`. -/
@[simp↓]
theorem detCircleChargeConj_mk {x : B} (p : s.P x) (z : Circle) :
    s.detCircleChargeConj x (Extend.mk δ hδ p z) = Extend.mk δ hδ (s.chargeConjInl x p) z⁻¹ :=
  (Extend.mapOfEquivariant_mk _ _ _ _ _ p z).trans (Extend.smul_inl _ _ _ _)

/-- The conjugation of determinant circle bundles sends `[p, 1]` to `[[p, 1], 1]`. -/
@[simp↓]
theorem detCircleChargeConj_inl {x : B} (p : s.P x) :
    s.detCircleChargeConj x (Extend.inl δ hδ p) = Extend.inl δ hδ (s.chargeConjInl x p) := by
  rw [Extend.inl_def, Extend.inl_def, detCircleChargeConj_mk, inv_one]

/-- **The conjugation of determinant circle bundles inverts the circle**: it sends `q · z` to the
image of `q` acted on by `z⁻¹`. -/
@[simp↓]
theorem detCircleChargeConj_op_smul (x : B) (q : spinCDetCircleBundle n hQ s.P x) (z : Circle) :
    s.detCircleChargeConj x (op z • q) = op z⁻¹ • s.detCircleChargeConj x q := by
  obtain ⟨p, w, rfl⟩ := Extend.exists_mk q
  rw [Extend.op_smul_mk, detCircleChargeConj_mk, detCircleChargeConj_mk, Extend.op_smul_mk, mul_inv]

/-- **The conjugation of determinant circle bundles is smooth.** -/
theorem contMDiff_fiberwiseMap_detCircleChargeConj :
    ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) s.detCircleChargeConj) := by
  refine Extend.contMDiff_fiberwiseMap_of_apply_mk (IG := IC(n)) (σ := fun z : Circle ↦ z⁻¹)
    (φ := fun x p ↦ Extend.inl δ hδ (s.chargeConjInl x p)) (contMDiff_inv (𝓡 1) ∞) ?_
    fun x p z ↦ (s.detCircleChargeConj_mk p z).trans (Extend.smul_inl _ _ _ _).symm
  exact (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
    (R := s.chargeConj.P) n hQ).fiberwiseMap_comp s.contMDiff_fiberwiseMap_chargeConjInl

/-! ### The conjugate connection -/

section Connection

variable [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  (A : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The conjugate connection** `Ā` on the determinant circle bundle of the charge conjugate of a
`Spinᶜ` structure `s`: the pushforward of the connection form `A` on the determinant circle bundle
of `s` along `[p, z] ↦ [[p, 1], z⁻¹]`. For a connection form `A` it is the unique connection form
pulling back to `-A` (`TauCeti.SpinCStructure.eq_conjDetConnection_iff`). -/
def conjDetConnection :
    SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
      (EuclideanSpace ℝ (Fin 1)) 1 :=
  pushforwardForm (𝓡 1) (𝓡 1) s.detCircleChargeConj s.contMDiff_fiberwiseMap_detCircleChargeConj
    invMonoidHom A

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
/-- The conjugate connection is the pushforward of `A` along `[p, z] ↦ [[p, 1], z⁻¹]` and the
inversion of the circle. -/
theorem conjDetConnection_def :
    s.conjDetConnection A =
      pushforwardForm (𝓡 1) (𝓡 1) s.detCircleChargeConj
        s.contMDiff_fiberwiseMap_detCircleChargeConj invMonoidHom A :=
  (rfl)

variable {A}

/-- The conjugate of a connection form on the determinant circle bundle is a connection form. -/
theorem isConnectionForm_conjDetConnection (hA : IsConnectionForm A) :
    IsConnectionForm (s.conjDetConnection A) :=
  hA.pushforwardForm (hf := s.contMDiff_fiberwiseMap_detCircleChargeConj) (φ := invMonoidHom)
    (contMDiff_inv (𝓡 1) ∞) s.detCircleChargeConj_op_smul

/-- **The conjugate connection pulls back to `-A`** along `[p, z] ↦ [[p, 1], z⁻¹]`. -/
@[simp]
theorem mpullback_detCircleChargeConj_conjDetConnection (hA : IsConnectionForm A) :
    SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_detCircleChargeConj (s.conjDetConnection A) =
      -A :=
  hA.mpullback_pushforwardForm_invMonoidHom s.detCircleChargeConj_op_smul

/-- **Uniqueness of the conjugate connection**: a connection form on the determinant circle bundle
of the charge conjugate is the conjugate of `A` exactly when it pulls back to `-A` along
`[p, z] ↦ [[p, 1], z⁻¹]`. -/
theorem eq_conjDetConnection_iff (hA : IsConnectionForm A)
    {A' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
      (EuclideanSpace ℝ (Fin 1)) 1} (hA' : IsConnectionForm A') :
    A' = s.conjDetConnection A ↔
      SmoothForm.mpullback _ s.contMDiff_fiberwiseMap_detCircleChargeConj A' = -A :=
  hA.eq_pushforwardForm_invMonoidHom_iff s.detCircleChargeConj_op_smul hA'

/-- **The conjugate connection on the principal bundle of `s`**: the pullback of `Ā` along
`p ↦ [[p, 1], 1]` is minus the pullback of `A` along `p ↦ [p, 1]`. This is the relation between
determinant connections under which charge conjugation intertwines the `Spinᶜ` connections of `s`
and of its charge conjugate
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_chargeConjInl_connectionForm`). -/
theorem mpullback_conjDetConnection_inl_chargeConjInl (hA : IsConnectionForm A) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl)
        (s.conjDetConnection A) =
      -SmoothForm.mpullback _
        (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (IB := IB) (R := s.P) n hQ) A := by
  rw [← map_neg, ← s.mpullback_detCircleChargeConj_conjDetConnection hA,
    SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ ?_ _
  -- Both composites send `p` to `[[p, 1], 1]`.
  rw [← ManifoldTotalSpace.fiberwiseMap_comp, ← ManifoldTotalSpace.fiberwiseMap_comp]
  exact congrArg _ (funext fun x ↦ funext fun p ↦ (s.detCircleChargeConj_inl p).symm)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] in
/-- The map `p ↦ [[p, 1], 1]` as one map of fibres and as a composite of maps of total spaces give
the same pullback. -/
private theorem mpullback_inl_comp_chargeConjInl
    (A' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.chargeConj.P))
      (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).fiberwiseMap_comp s.contMDiff_fiberwiseMap_chargeConjInl) A' =
      SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl) A' :=
  SmoothForm.mpullback_congr _ _
    (ManifoldTotalSpace.fiberwiseMap_comp (E' := s.chargeConj.P) _ s.chargeConjInl) _

/-- **Conjugation reverses translations**: the conjugate of `A + i θ`, for a real one-form `θ` on
the base, is `Ā - i θ`, written as the translate of `Ā` by `i (-θ)`. -/
theorem conjDetConnection_add_mpullback_proj_mapCoeff (hA : IsConnectionForm A)
    (θ : SmoothForm IB B ℝ 1) :
    s.conjDetConnection (A + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ)) =
      s.conjDetConnection A + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra (-θ)) := by
  rw [map_neg, map_neg, ← sub_eq_add_neg]
  exact hA.pushforwardForm_invMonoidHom_add_mpullback_proj s.detCircleChargeConj_op_smul _

/-- **Charge conjugation reverses gauge transformations of connections**: the conjugate of
`A - 2 u⁻¹ du` is `Ā - 2 v⁻¹ dv` for `v = u⁻¹`, where `u⁻¹ du = i λ_u`. Together with
`Θ (u ψ) = u⁻¹ Θ ψ` (`TauCeti.SpinCStructure.halfSpinorBundleChargeConjEquiv_circle_smul`), charge
conjugation of configurations is equivariant for the gauge actions along `u ↦ u⁻¹`. -/
theorem conjDetConnection_add_mpullback_proj_circleLogDeriv (hA : IsConnectionForm A)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    s.conjDetConnection (A + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • u.circleLogDeriv))) =
      s.conjDetConnection A + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra ((-2 : ℝ) • (u⁻¹).circleLogDeriv)) := by
  rw [conjDetConnection_add_mpullback_proj_mapCoeff s hA, ContMDiffMap.circleLogDeriv_inv, smul_neg]

/-- **Conjugation of determinant connections is a bijection**: `A ↦ Ā` is a bijection from the
connection forms on the determinant circle bundle of a `Spinᶜ` structure to those on the determinant
circle bundle of its charge conjugate. -/
theorem bijOn_conjDetConnection [IB.Boundaryless] :
    Set.BijOn s.conjDetConnection
      {A : SmoothForm (IB.prod (𝓡 1))
        (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P)) (EuclideanSpace ℝ (Fin 1)) 1 |
          IsConnectionForm A}
      {A' | IsConnectionForm A'} :=
  IsConnectionForm.bijOn_pushforwardForm_invMonoidHom
    (hf := s.contMDiff_fiberwiseMap_detCircleChargeConj) s.detCircleChargeConj_op_smul

/-- **The conjugate connection has the opposite curvature**: `F_Ā = -F_A` for the real curvature
two-forms on the base. -/
@[simp]
theorem circleCurvature_conjDetConnection [IB.Boundaryless] (hA : IsConnectionForm A) :
    (s.isConnectionForm_conjDetConnection hA).circleCurvature = -hA.circleCurvature :=
  hA.circleCurvature_eq_neg_of_mpullback_eq_neg _
    ((s.mpullback_inl_comp_chargeConjInl _).trans
      (s.mpullback_conjDetConnection_inl_chargeConjInl hA))

/-! ### The bijection of connections -/

section Equiv

variable [IB.Boundaryless]

/-- **Conjugation of connections on the determinant line**: the bijection `A ↦ Ā` from the
connection forms on the determinant circle bundle of `s` to those on that of the charge conjugate,
characterized by `ι'^* Ā = -ι^* A` for `ι : p ↦ [p, 1]` and `ι' : p ↦ [[p, 1], 1]`. Its values are
`TauCeti.SpinCStructure.conjDetConnection`
(`TauCeti.SpinCStructure.coe_detConnectionChargeConjEquiv`). -/
def detConnectionChargeConjEquiv : s.DetConnection IB ≃ s.chargeConj.DetConnection IB :=
  .ofBijective (fun A ↦ ⟨s.conjDetConnection A.val,
      mem_connectionForms_iff.2 (s.isConnectionForm_conjDetConnection A.isConnectionForm)⟩)
    ⟨fun A A₁ h ↦ Subtype.ext <| s.bijOn_conjDetConnection.injOn A.isConnectionForm
        A₁.isConnectionForm (congrArg Subtype.val h),
      fun A' ↦ (s.bijOn_conjDetConnection.surjOn A'.isConnectionForm).elim fun A hA ↦
        ⟨⟨A, mem_connectionForms_iff.2 hA.1⟩, Subtype.ext hA.2⟩⟩

/-- The bijection of connections sends `A` to the conjugate connection `Ā`. -/
theorem coe_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    (s.detConnectionChargeConjEquiv A).val = s.conjDetConnection A.val :=
  (rfl)

/-- **The defining property of the conjugate connection**: the pullback of `Ā` along
`p ↦ [[p, 1], 1]` is minus the pullback of `A` along `p ↦ [p, 1]`. -/
theorem mpullback_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl)
          (s.detConnectionChargeConjEquiv A).val =
      -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A.val :=
  s.mpullback_conjDetConnection_inl_chargeConjInl A.isConnectionForm

/-- **The defining property of the inverse of conjugation**: the pullback of `A` along
`p ↦ [p, 1]` is minus the pullback of its conjugate `Ā` along `p ↦ [[p, 1], 1]`. -/
theorem mpullback_detConnectionChargeConjEquiv_symm (A' : s.chargeConj.DetConnection IB) :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        (s.detConnectionChargeConjEquiv.symm A').val =
      -SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
        (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl) A'.val := by
  rw [← neg_eq_iff_eq_neg, ← mpullback_detConnectionChargeConjEquiv,
    _root_.Equiv.apply_symm_apply]

/-- **Uniqueness of the conjugate connection**: a connection form whose pullback along
`p ↦ [[p, 1], 1]` is minus the pullback of `A` along `p ↦ [p, 1]` is `Ā`. -/
theorem eq_detConnectionChargeConjEquiv {A : s.DetConnection IB}
    {A' : s.chargeConj.DetConnection IB}
    (h : SmoothForm.mpullback _ ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
          (R := s.chargeConj.P) n hQ).comp s.contMDiff_fiberwiseMap_chargeConjInl) A'.val =
        -SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
          A.val) :
    A' = s.detConnectionChargeConjEquiv A := by
  refine Subtype.ext (A'.isConnectionForm.eq_of_mpullback_fiberwiseMap_eq
    (s.detConnectionChargeConjEquiv A).isConnectionForm
    ((contMDiff_fiberwiseMap_inl_spinCDetCircleBundle
      (R := s.chargeConj.P) n hQ).fiberwiseMap_comp s.contMDiff_fiberwiseMap_chargeConjInl) ?_)
  rw [mpullback_inl_comp_chargeConjInl, mpullback_inl_comp_chargeConjInl, h,
    mpullback_detConnectionChargeConjEquiv]

/-- **Conjugation negates the curvature**: `F_Ā = -F_A`. -/
@[simp]
theorem circleCurvature_detConnectionChargeConjEquiv (A : s.DetConnection IB) :
    (s.detConnectionChargeConjEquiv A).isConnectionForm.circleCurvature =
      -A.isConnectionForm.circleCurvature :=
  s.circleCurvature_conjDetConnection A.isConnectionForm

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
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ IB (𝓡 1)) (-a) := by
  rw [coe_detConnectionChargeConjEquiv, coe_detConnectionChargeConjEquiv, map_neg, ← sub_eq_add_neg]
  exact A.isConnectionForm.pushforwardForm_invMonoidHom_add_mpullback_proj
    s.detCircleChargeConj_op_smul a

end Equiv

end Connection

end TauCeti.SpinCStructure
