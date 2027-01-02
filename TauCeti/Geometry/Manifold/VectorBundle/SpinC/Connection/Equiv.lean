/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Equiv
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.LiftEquiv
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Determinant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Uniqueness

/-!
# `Spinᶜ` connections and equivalences of `Spinᶜ` structures

Let `φ : s ≃ t` be an equivalence of smooth `Spinᶜ` structures on a Riemannian vector bundle of rank
`n` (`TauCeti.OrthonormalFrameLift.Equiv`) whose map of principal bundles is smooth. It induces a
smooth equivalence `[p, z] ↦ [φ p, z]` of determinant circle bundles, and hence a bijection
`A ↦ φ_* A` from the connections on the determinant line of `s` to those on the determinant line of
`t` (`TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv`). This bijection preserves the
curvature, is functorial in `φ` and commutes with translation by one-forms on the base.

The equivalence `φ` covers the identity on orthonormal frames. So, for a connection form `A₀` on the
orthonormal frame bundle, the `Spinᶜ` connection form of `t` built from `A₀` and `φ_* A` pulls back
along `φ` to the `Spinᶜ` connection form of `s` built from `A₀` and `A`
(`TauCeti.OrthonormalFrameLift.Equiv.mpullback_connectionForm`): both have the same rotation and
determinant parts, which determine a `spinᶜ(n)`-valued form.

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.detCircleBundleEquiv`: the equivalence `[p, z] ↦ [φ p, z]`
  of determinant circle bundles.
* `TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv`: the bijection `A ↦ φ_* A` of the
  connections on the determinant lines.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.detCircleBundleEquiv_toEquiv_mk`: the induced equivalence of
  determinant circle bundles is `[p, z] ↦ [φ p, z]`.
* `TauCeti.OrthonormalFrameLift.Equiv.detCircleBundleEquiv_refl`,
  `TauCeti.OrthonormalFrameLift.Equiv.detCircleBundleEquiv_symm`,
  `TauCeti.OrthonormalFrameLift.Equiv.detCircleBundleEquiv_trans`: it is functorial in `φ`.
* `TauCeti.OrthonormalFrameLift.Equiv.contMDiff_fiberwiseMap_detCircleBundleEquiv`: it is smooth.
* `TauCeti.OrthonormalFrameLift.Equiv.mpullback_detConnectionEquiv`,
  `TauCeti.OrthonormalFrameLift.Equiv.eq_detConnectionEquiv_iff`: `φ_* A` is the unique connection
  pulling back to `A` along `[p, z] ↦ [φ p, z]`.
* `TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv_refl`,
  `TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv_symm`,
  `TauCeti.OrthonormalFrameLift.Equiv.detConnectionEquiv_trans`: functoriality.
* `TauCeti.OrthonormalFrameLift.Equiv.mpullback_inl_detConnectionEquiv`: along `p ↦ [φ p, 1]`,
  `φ_* A` pulls back to the pullback of `A` along `p ↦ [p, 1]`.
* `TauCeti.OrthonormalFrameLift.Equiv.circleCurvature_detConnectionEquiv`: `F_{φ_* A} = F_A`.
* `TauCeti.OrthonormalFrameLift.Equiv.mpullback_connectionForm`: `φ` relates the `Spinᶜ`
  connection forms.
* `TauCeti.OrthonormalFrameLift.Equiv.covariantDerivative_connectionForm`: the induced isomorphisms
  of associated bundles intertwine the `Spinᶜ` covariant derivatives.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 3.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- `Spinᶜ(n)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm n 0) hQ

/-- The determinant character `det : Spinᶜ(n) → U(1)` as a homomorphism. -/
local notation "δ" =>
  ContinuousMonoidHom.toMonoidHom (detContinuousMonoidHom (realCliffordForm n 0) hQ)

/-- The determinant character is continuous. -/
local notation "hδ" =>
  ContinuousMonoidHom.continuous_toFun (detContinuousMonoidHom (realCliffordForm n 0) hQ)

variable {s t : SpinCStructure F E n} (φ : s.Equiv t)
  (hφ : ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := spinCGroup (realCliffordForm n 0)
        (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      fun b ↦ φ.toEquiv b))

/-! ### The determinant circle bundles -/

/-- **The equivalence of determinant circle bundles** `[p, z] ↦ [φ p, z]` induced by an equivalence
`φ` of `Spinᶜ` structures. -/
def detCircleBundleEquiv :
    PrincipalBundle.Equiv Circle (spinCDetCircleBundle n hQ s.P) (spinCDetCircleBundle n hQ t.P) :=
  φ.toPrincipalBundleEquiv.extend δ hδ

/-- The equivalence of determinant circle bundles is the extension of `φ` along the determinant
character. -/
theorem detCircleBundleEquiv_def :
    φ.detCircleBundleEquiv = φ.toPrincipalBundleEquiv.extend δ hδ :=
  (rfl)

-- Not a `simp` lemma: simp rewrites the determinant character in its left-hand side to a coercion.
/-- The equivalence of determinant circle bundles sends `[p, z]` to `[φ p, z]`. -/
theorem detCircleBundleEquiv_toEquiv_mk {b : B} (p : s.P b) (z : Circle) :
    φ.detCircleBundleEquiv.toEquiv b (Extend.mk δ hδ p z) = Extend.mk δ hδ (φ.toEquiv b p) z :=
  φ.toPrincipalBundleEquiv.extend_toEquiv_mk δ hδ p z

/-- The equivalence of determinant circle bundles sends `[p, 1]` to `[φ p, 1]`. -/
theorem detCircleBundleEquiv_toEquiv_inl {b : B} (p : s.P b) :
    φ.detCircleBundleEquiv.toEquiv b (Extend.inl δ hδ p) = Extend.inl δ hδ (φ.toEquiv b p) :=
  φ.toPrincipalBundleEquiv.extend_toEquiv_inl δ hδ p

/-- The identity equivalence induces the identity of the determinant circle bundle. -/
@[simp]
theorem detCircleBundleEquiv_refl :
    (Equiv.refl s).detCircleBundleEquiv =
      PrincipalBundle.Equiv.refl Circle (spinCDetCircleBundle n hQ s.P) := by
  rw [detCircleBundleEquiv_def, refl_toPrincipalBundleEquiv, PrincipalBundle.Equiv.extend_refl]

/-- The inverse equivalence induces the inverse equivalence of determinant circle bundles. -/
@[simp]
theorem detCircleBundleEquiv_symm : φ.symm.detCircleBundleEquiv = φ.detCircleBundleEquiv.symm := by
  rw [detCircleBundleEquiv_def, detCircleBundleEquiv_def, symm_toPrincipalBundleEquiv,
    PrincipalBundle.Equiv.extend_symm]

/-- A composite equivalence induces the composite equivalence of determinant circle bundles. -/
@[simp]
theorem detCircleBundleEquiv_trans {u : SpinCStructure F E n} (ψ : t.Equiv u) :
    (φ.trans ψ).detCircleBundleEquiv = φ.detCircleBundleEquiv.trans ψ.detCircleBundleEquiv := by
  rw [detCircleBundleEquiv_def, detCircleBundleEquiv_def, detCircleBundleEquiv_def,
    trans_toPrincipalBundleEquiv, PrincipalBundle.Equiv.extend_trans]

include hφ in
/-- **The equivalence of determinant circle bundles is smooth** when that of `Spinᶜ` structures
is. -/
theorem contMDiff_fiberwiseMap_detCircleBundleEquiv :
    ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) fun b ↦ φ.detCircleBundleEquiv.toEquiv b) := by
  refine Extend.contMDiff_fiberwiseMap_of_apply_mk (IG := IC(n)) (σ := id)
    (φ := fun b p ↦ Extend.inl δ hδ (φ.toEquiv b p)) contMDiff_id ?_ fun b p z ↦ ?_
  · exact (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := t.P) n hQ).fiberwiseMap_comp hφ
  · rw [id, Extend.smul_inl]
    exact φ.detCircleBundleEquiv_toEquiv_mk p z

/-! ### Connections on the determinant lines -/

section DetConnection

variable [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) t.P IB IC(n)]

/-- **Transport of determinant connections along a smooth equivalence of `Spinᶜ` structures**: the
bijection `A ↦ φ_* A` from the connections on the determinant line of `s` to those on that of `t`,
characterized by `[φ, id]^* (φ_* A) = A` on the determinant circle bundles. -/
def detConnectionEquiv : s.DetConnection IB ≃ t.DetConnection IB :=
  φ.detCircleBundleEquiv.connectionFormsEquiv (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ)

/-- The transport of a determinant connection is its pullback along the inverse of the induced
equivalence of determinant circle bundles. -/
theorem coe_detConnectionEquiv (A : s.DetConnection IB) :
    (φ.detConnectionEquiv hφ A).val =
      SmoothForm.mpullback _ (φ.detCircleBundleEquiv.contMDiff_fiberwiseMap_symm
        (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ)) A.val :=
  φ.detCircleBundleEquiv.coe_connectionFormsEquiv
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A

/-- The transport of determinant connections is the transport of connection forms along the induced
equivalence of determinant circle bundles. -/
theorem detConnectionEquiv_def :
    φ.detConnectionEquiv hφ =
      φ.detCircleBundleEquiv.connectionFormsEquiv
        (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) :=
  (rfl)

/-- The inverse transport of a determinant connection is its pullback along the induced equivalence
of determinant circle bundles. -/
theorem coe_detConnectionEquiv_symm (A' : t.DetConnection IB) :
    ((φ.detConnectionEquiv hφ).symm A').val =
      SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A'.val :=
  φ.detCircleBundleEquiv.coe_connectionFormsEquiv_symm
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A'

/-- **The transported determinant connection pulls back to the original one**: `[φ, id]^* (φ_* A)`
is `A`. -/
theorem mpullback_detConnectionEquiv (A : s.DetConnection IB) :
    SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ)
      (φ.detConnectionEquiv hφ A).val = A.val :=
  φ.detCircleBundleEquiv.mpullback_connectionFormsEquiv
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A

/-- **Uniqueness of the transported determinant connection**: `φ_* A` is the only connection on the
determinant line of `t` pulling back to `A`. -/
theorem eq_detConnectionEquiv_iff {A : s.DetConnection IB} {A' : t.DetConnection IB} :
    A' = φ.detConnectionEquiv hφ A ↔
      SmoothForm.mpullback _ (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A'.val = A.val :=
  φ.detCircleBundleEquiv.eq_connectionFormsEquiv_iff
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ)

/-- Transport of determinant connections along the identity equivalence is the identity. -/
@[simp]
theorem detConnectionEquiv_refl :
    (Equiv.refl s).detConnectionEquiv contMDiff_fiberwiseMap_refl =
      _root_.Equiv.refl (s.DetConnection IB) := by
  simp only [detConnectionEquiv_def, detCircleBundleEquiv_refl,
    PrincipalBundle.Equiv.connectionFormsEquiv_refl]

/-- Transport of determinant connections along the inverse equivalence is the inverse transport. -/
theorem detConnectionEquiv_symm :
    φ.symm.detConnectionEquiv (φ.contMDiff_fiberwiseMap_symm hφ) =
      (φ.detConnectionEquiv hφ).symm := by
  rw [detConnectionEquiv_def, detConnectionEquiv_def,
    ← PrincipalBundle.Equiv.connectionFormsEquiv_symm]
  simp only [detCircleBundleEquiv_symm]

/-- Transport of determinant connections along a composite equivalence is the composite of the
transports. -/
theorem detConnectionEquiv_trans {u : SpinCStructure F E n}
    [ContMDiffFiberBundle ∞ SpinC u.P IB IC(n)] (ψ : t.Equiv u)
    (hψ : ContMDiff (IB.prod IC(n)) (IB.prod IC(n)) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun b ↦ ψ.toEquiv b)) :
    (φ.trans ψ).detConnectionEquiv (φ.contMDiff_fiberwiseMap_trans ψ hφ hψ) =
      (φ.detConnectionEquiv hφ).trans (ψ.detConnectionEquiv hψ) := by
  rw [detConnectionEquiv_def, detConnectionEquiv_def, detConnectionEquiv_def,
    ← PrincipalBundle.Equiv.connectionFormsEquiv_trans]
  simp only [detCircleBundleEquiv_trans]

/-- **The transported connection on the principal bundles**: the pullback of `φ_* A` along
`p ↦ [φ p, 1]` is the pullback of `A` along `p ↦ [p, 1]`. -/
theorem mpullback_inl_detConnectionEquiv (A : s.DetConnection IB) :
    SmoothForm.mpullback _ hφ
        (SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := t.P) n hQ)
          (φ.detConnectionEquiv hφ A).val) =
      SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A.val := by
  conv_rhs => rw [← φ.mpullback_detConnectionEquiv hφ A]
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  refine SmoothForm.mpullback_congr _ _ ?_ _
  -- Both composites send `p` to `[φ p, 1]`.
  rw [← ManifoldTotalSpace.fiberwiseMap_comp, ← ManifoldTotalSpace.fiberwiseMap_comp]
  exact congrArg _ (funext fun b ↦ funext fun p ↦
    (φ.detCircleBundleEquiv_toEquiv_inl p).symm)

/-- **Transport of determinant connections commutes with translations**: if `A' = A + π^* a` for a
`u(1)`-valued one-form `a` on the base, then `φ_* A' = φ_* A + π^* a`. -/
theorem coe_detConnectionEquiv_eq_add {A A' : s.DetConnection IB}
    {a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1}
    (h : A'.val = A.val + SmoothForm.mpullback _
      (ManifoldTotalSpace.contMDiff_proj ∞ Circle (spinCDetCircleBundle n hQ s.P) IB (𝓡 1)) a) :
    (φ.detConnectionEquiv hφ A').val = (φ.detConnectionEquiv hφ A).val + SmoothForm.mpullback _
      (ManifoldTotalSpace.contMDiff_proj ∞ Circle (spinCDetCircleBundle n hQ t.P) IB (𝓡 1)) a :=
  φ.detCircleBundleEquiv.coe_connectionFormsEquiv_eq_add
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) h

-- Not a `simp` lemma: processing the attribute exceeds the default heartbeat limit.
/-- **Transport of determinant connections preserves the curvature**: `F_{φ_* A} = F_A`. -/
theorem circleCurvature_detConnectionEquiv [IB.Boundaryless] (A : s.DetConnection IB) :
    (φ.detConnectionEquiv hφ A).isConnectionForm.circleCurvature =
      A.isConnectionForm.circleCurvature :=
  φ.detCircleBundleEquiv.circleCurvature_connectionFormsEquiv
    (φ.contMDiff_fiberwiseMap_detCircleBundleEquiv hφ) A

end DetConnection

/-! ### The `Spinᶜ` connection forms -/

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The rotation part `π : Spinᶜ(n) → SO(n) ⊆ O(n)`. -/
local notation "rot(" n ")" =>
  ContinuousMonoidHom.toMonoidHom (ContinuousMonoidHom.comp
    (realCliffordSpecialOrthogonalToOrthogonal n) (realToSpecialOrthogonalRange n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) t.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (ht : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) t.frameFiber))
  (A₀ : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)

/-- **Equivalences of `Spinᶜ` structures relate the `Spinᶜ` connection forms.** Let `ω_s` be the
`Spinᶜ` connection form of `s` built from a form `A₀` on the orthonormal frame bundle and a
connection `A` on the determinant line, and `ω_t` that of `t` built from `A₀` and `φ_* A`. Then
`φ^* ω_t = ω_s`. -/
theorem mpullback_connectionForm (A : s.DetConnection IB) :
    SmoothForm.mpullback _ hφ (t.connectionForm ht A₀ (φ.detConnectionEquiv hφ A).val) =
      s.connectionForm hs A₀ A.val := by
  obtain ⟨h₁, h₂⟩ := (t.eq_connectionForm_iff ht A₀ (φ.detConnectionEquiv hφ A).val).1 rfl
  refine (s.eq_connectionForm_iff hs A₀ A.val).2 ⟨?_, ?_⟩
  · -- The frame map of `s` is the frame map of `t` after `φ`.
    have hframe : fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) s.frameFiber =
        fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(n)) t.frameFiber ∘
          fiberwiseMap (F := SpinC) (F' := SpinC) fun b ↦ φ.toEquiv b := by
      rw [← ManifoldTotalSpace.fiberwiseMap_comp]
      exact congrArg _ (funext fun b ↦ funext fun p ↦
        OrthonormalFrameBundle.Fiber.ext <| by simp)
    rw [SmoothForm.mpullback_congr hs (ht.comp hφ) hframe A₀,
      ← SmoothForm.mpullback_mpullback _ _ hφ ht A₀, h₁,
      SmoothForm.mpullback_mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := OrthogonalLieAlgebra(n)) (rot(n).groupLieAlgebraMap IC(n) IO(n))]
  · rw [← φ.mpullback_inl_detConnectionEquiv hφ A, h₂,
      SmoothForm.mpullback_mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1))]

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) M]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ M]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) M]
  [ContMDiffSMul IC(n) 𝓘(ℝ, M) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) M]

/-- **Equivalences of `Spinᶜ` structures intertwine the `Spinᶜ` covariant derivatives.** Let `Φ` be
the isomorphism `[p, m] ↦ [φ p, m]` of the bundles associated to a representation `M` of `Spinᶜ(n)`,
and let `∇^A` and `∇^{φ_* A}` be the covariant derivatives of the `Spinᶜ` connections built from a
connection form `A₀` on the orthonormal frame bundle. For a section `σ` differentiable at `x`,
`∇^{φ_* A}_v (Φ σ) = Φ (∇^A_v σ)`. -/
theorem covariantDerivative_connectionForm (hA₀ : IsConnectionForm A₀) (A : s.DetConnection IB)
    {σ : ∀ y, AssociatedBundle SpinC s.P M y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, M)) (fun y ↦ TotalSpace.mk' M y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative
        (t.connectionForm ht A₀ (φ.detConnectionEquiv hφ A).val)
        (fun y ↦ φ.associatedContinuousLinearEquiv ℝ M y (σ y)) x v =
      φ.associatedContinuousLinearEquiv ℝ M x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A₀ A.val) σ x v) :=
  φ.covariantDerivative_associatedContinuousLinearEquiv hφ
    (t.isConnectionForm_connectionForm ht _ _ hA₀ (φ.detConnectionEquiv hφ A).isConnectionForm)
    (φ.mpullback_connectionForm hφ hs ht A₀ A) hσ v

end TauCeti.OrthonormalFrameLift.Equiv
