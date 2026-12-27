/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward.Inversion
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.ChargeConjugation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle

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
`F_Ā = -F_A`, and the conjugate of `A + i θ` is `Ā - i θ`.

## Main definitions

* `TauCeti.SpinCStructure.detCircleChargeConj`: the map `[p, z] ↦ [[p, 1], z⁻¹]`.
* `TauCeti.SpinCStructure.conjDetConnection`: the conjugate connection `Ā`.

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

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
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
      {A' | IsConnectionForm A'} := by
  refine ⟨fun A hA ↦ s.isConnectionForm_conjDetConnection hA, fun A hA A₁ hA₁ h ↦ ?_,
    fun A' hA' ↦ ?_⟩
  · -- `Ā` pulls back to `-A`.
    rw [← neg_inj, ← s.mpullback_detCircleChargeConj_conjDetConnection hA, h,
      s.mpullback_detCircleChargeConj_conjDetConnection hA₁]
  · -- For a connection form `A₀`, write `A' = Ā₀ + i θ`. Then `A'` is the conjugate of `A₀ - i θ`.
    obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := IB) (IG := 𝓡 1) (G := Circle)
      (P := spinCDetCircleBundle n hQ s.P)
    obtain ⟨θ, hθ, -⟩ := (s.isConnectionForm_conjDetConnection
      hA₀).existsUnique_eq_add_mpullback_proj_mapCoeff hA'
    refine ⟨_, hA₀.add_mpullback_proj (SmoothForm.mapCoeff realToCircleLieAlgebra (-θ)), ?_⟩
    rw [s.conjDetConnection_add_mpullback_proj_mapCoeff hA₀, neg_neg, hθ]

/-- **The conjugate connection has the opposite curvature**: `F_Ā = -F_A` for the real curvature
two-forms on the base. -/
@[simp]
theorem circleCurvature_conjDetConnection [IB.Boundaryless] (hA : IsConnectionForm A) :
    (s.isConnectionForm_conjDetConnection hA).circleCurvature = -hA.circleCurvature :=
  hA.circleCurvature_eq_neg_of_mpullback_eq_neg _ s.contMDiff_fiberwiseMap_detCircleChargeConj
    (s.mpullback_detCircleChargeConj_conjDetConnection hA)

end Connection

end TauCeti.SpinCStructure
