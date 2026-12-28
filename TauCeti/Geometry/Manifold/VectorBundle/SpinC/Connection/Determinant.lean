/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Equivariant
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Form
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor

/-!
# `Spinᶜ` connections are compatible with the connection on the determinant line

Let `E → B` be a smooth Riemannian vector bundle of rank `n`, with orthonormal frame bundle
`Fr(E)`, and let `s` be a smooth `Spinᶜ` structure on `E`: a principal `Spinᶜ(n)`-bundle `P` with
a smooth frame map `f : P → Fr(E)`, equivariant along the rotation part `π : Spinᶜ(n) → O(n)`. Its
determinant circle bundle is `Q = P ×_det U(1)` (`TauCeti.PrincipalBundle.spinCDetCircleBundle`),
the extension of `P` along the determinant character `det [s, z] = z²`, and `ι : p ↦ [p, 1]` is
the canonical map `P → Q`, equivariant along `det`. A connection form `A` on `Fr(E)` and a
connection form `A'` on `Q` give the `Spinᶜ` connection form `ω` on `P`
(`TauCeti.SpinCStructure.connectionForm`).

**The determinant part of `ω`.** Reading `ω` through the differential `d det` of the determinant
gives the pullback of `A'` along `ι`:

`ι^* A' = d det ∘ ω`

(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm`). This is the
determinant counterpart of the rotation part `f^* A = dπ ∘ ω`
(`TauCeti.SpinCStructure.mpullback_fiberwiseMap_frameFiber_eq_mapCoeff_connectionForm`). Since `A'`
is the only connection form on `Q` with this property, it is the pushforward of `ω` along `ι`
and `det`, the determinant connection of `ω` (`TauCeti.SpinCStructure.detConnectionForm`,
`TauCeti.SpinCStructure.detConnectionForm_connectionForm`).

**The determinant line.** For every representation `W` of `U(1)` on which `Spinᶜ(n)` acts through
`det`, the map `ι` identifies `P ×_{Spinᶜ(n)} W` with `Q ×_{U(1)} W`, `[p, w] ↦ [[p, 1], w]`
(`TauCeti.AssociatedBundle.equivOfEquivariant`), and the covariant derivatives induced by `ω` and
by `A'` agree under this identification
(`TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_inl_connectionForm`). The
determinant line `L = P ×_det ℂ` of `s` (`TauCeti.SpinCStructure.determinantLine`) is such a
bundle: its model `ℂ` is the standard line of `U(1)`, on which `Spinᶜ(n)` acts through `det`
(`TauCeti.SpinCStructure.DeterminantModel.smul_eq_det_smul`). So the connection that the
`Spinᶜ` connection induces on `L` is the connection of `A'` on the line `Q ×_{U(1)} ℂ`
associated with `Q` by the standard character
(`TauCeti.SpinCStructure.covariantDerivative_determinantLine_connectionForm`): the `Spinᶜ`
connection is compatible with the unitary connection on the determinant line.

## Main definitions

* `TauCeti.SpinCStructure.DetConnection`: the connection forms on the determinant circle bundle,
  with the action of its gauge group.
* `TauCeti.SpinCStructure.detConnectionForm`: the determinant connection of a connection form on
  the principal bundle of a `Spinᶜ` structure, its pushforward to the determinant circle bundle.

## Main results

* `TauCeti.SpinCStructure.mpullback_detConnectionForm`,
  `TauCeti.SpinCStructure.eq_detConnectionForm`: the determinant connection of a connection form
  `C` is the only connection form on the determinant circle bundle whose pullback along
  `p ↦ [p, 1]` is `d det ∘ C`.
* `TauCeti.SpinCStructure.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm`: the determinant
  part of the `Spinᶜ` connection form is the pullback of the circle connection.
* `TauCeti.SpinCStructure.detConnectionForm_connectionForm`: the circle connection is the
  determinant connection of the `Spinᶜ` connection form.
* `TauCeti.SpinCStructure.covariantDerivative_equivOfEquivariant_inl_connectionForm`: the `Spinᶜ`
  connection and the circle connection induce the same covariant derivative on representations
  of `U(1)`.
* `TauCeti.SpinCStructure.covariantDerivative_determinantLine_connectionForm`: the `Spinᶜ`
  connection induces the circle connection on the determinant line.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- The canonical map `p ↦ [p, 1]` from the principal bundle of a `Spinᶜ` structure to its
determinant circle bundle. -/
local notation "detInl(" n ")" =>
  fun b p ↦ Extend.inl (ContinuousMonoidHom.toMonoidHom (detContinuousMonoidHom
    (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))
    (ContinuousMonoidHom.continuous_toFun (detContinuousMonoidHom (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))
    (b := b) p

-- Forms on the frame bundles need `IsManifold _ 1`, which instance search reaches from `∞` through
-- `minSmoothness ℝ 1 = 1`.
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section DetConnection

variable [IsManifold IB ∞ B] (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]

variable (IB) in
/-- **The connections on the determinant line** of a smooth `Spinᶜ` structure `s`: the connection
forms on its determinant circle bundle, the first unknown of the Seiberg–Witten equations, with the
action of the gauge group of that bundle. -/
abbrev DetConnection : Type _ :=
  connectionForms Circle (spinCDetCircleBundle n hQ s.P) IB (𝓡 1)

/-- **The gauge action on the connections on the determinant line**, the action of the gauge group
of the determinant circle bundle on its connection forms. It is the action of the sub-action
`TauCeti.PrincipalBundle.connectionForms`, stated for `DetConnection` so that instance search finds
it without unfolding the bundle. -/
instance : MulAction (gaugeGroup Circle (spinCDetCircleBundle n hQ s.P) IB (𝓡 1))
    (s.DetConnection IB) :=
  SubMulAction.mulAction _

/-- The scalar action underlying the gauge action on the connections on the determinant line,
stated directly so that instance search finds it without unfolding the bundle. -/
instance : SMul (gaugeGroup Circle (spinCDetCircleBundle n hQ s.P) IB (𝓡 1)) (s.DetConnection IB) :=
  SemigroupAction.toSMul

variable {s} in
/-- A connection on the determinant line is a connection form. -/
theorem DetConnection.isConnectionForm (A : s.DetConnection IB) : IsConnectionForm A.val :=
  mem_connectionForms_iff.1 A.property

end DetConnection

/-! ### The determinant connection -/

section DetConnectionForm

variable [IsManifold IB ∞ B] {s : SpinCStructure F E n}
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  {C : SmoothForm (IB.prod IC(n)) (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P)
    (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}

variable (s C) in
/-- The **determinant connection** of a connection form `C` on the principal bundle `P` of a
`Spinᶜ` structure `s`: the pushforward of `C` along the canonical map `ι : p ↦ [p, 1]` to the
determinant circle bundle and the determinant `det : Spinᶜ(n) → U(1)`. When `C` is a connection
form, it is the only connection form on the determinant circle bundle whose pullback along `ι` is
`d det ∘ C` (`TauCeti.SpinCStructure.isConnectionForm_detConnectionForm`,
`TauCeti.SpinCStructure.mpullback_detConnectionForm`,
`TauCeti.SpinCStructure.eq_detConnectionForm`). -/
def detConnectionForm : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P)) (EuclideanSpace ℝ (Fin 1)) 1 :=
  pushforwardForm IC(n) (𝓡 1) detInl(n)
    (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) (det _ hQ) C

variable (s C) in
/-- The determinant connection of `C` is the pushforward of `C` along `p ↦ [p, 1]` and `det`. -/
theorem detConnectionForm_def :
    s.detConnectionForm C = pushforwardForm IC(n) (𝓡 1) detInl(n)
      (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) (det _ hQ) C :=
  (rfl)

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] (hC : IsConnectionForm C)
include hC

/-- **The determinant connection of a connection form is a connection form.** -/
theorem isConnectionForm_detConnectionForm : IsConnectionForm (s.detConnectionForm C) :=
  hC.pushforwardForm (contMDiff_realDet n hQ) fun _ _ _ ↦ inl_op_smul_spinCDetCircleBundle n hQ _ _

/-- **The determinant connection pulls back to the determinant part**: its pullback along
`ι : p ↦ [p, 1]` is `d det ∘ C`. -/
theorem mpullback_detConnectionForm :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        (s.detConnectionForm C) =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1)) C :=
  hC.mpullback_pushforwardForm (contMDiff_realDet n hQ)
    fun _ _ _ ↦ inl_op_smul_spinCDetCircleBundle n hQ _ _

/-- **Uniqueness of the determinant connection**: a connection form on the determinant circle
bundle whose pullback along `ι : p ↦ [p, 1]` is `d det ∘ C` is the determinant connection of
`C`. -/
theorem eq_detConnectionForm {A' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle n hQ s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA' : IsConnectionForm A')
    (h : SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
        A' =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1)) C) :
    A' = s.detConnectionForm C :=
  hC.eq_pushforwardForm (contMDiff_realDet n hQ)
    (fun _ _ _ ↦ inl_op_smul_spinCDetCircleBundle n hQ _ _) hA' h

end DetConnectionForm

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  (A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1)
  (A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1)

/-- **The determinant part of the `Spinᶜ` connection form is the circle connection.** The
`Spinᶜ` connection form `ω` of `A` and `A'`, read through the differential `d det` of the
determinant character `det : Spinᶜ(n) → U(1)`, is the pullback of `A'` along the canonical map
`ι : p ↦ [p, 1]` from `P` to the determinant circle bundle:

`ι^* A' = d det ∘ ω`.

So `ω` and `A'` are related by `ι` in the sense of
`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`. -/
theorem mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm :
    SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) A' =
      SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
        (G := EuclideanSpace ℝ (Fin 1))
        ((det (realCliffordForm n 0) hQ).groupLieAlgebraMap IC(n) (𝓡 1))
        (s.connectionForm hs A A') := by
  have hf := (contMDiff_fiberwiseMap_spinCToProdDetCircle_iff n hQ s.frameFiber).2 hs
  -- The second component of `e ∘ ω` is the pullback of `A'` along `p ↦ (frame of p, [p, 1])`
  -- followed by the second projection, which is `ι`.
  have h₁ : SmoothForm.mapCoeff (F := realSpinLieModel n × EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (realToOrthogonalProdDetGroupLieAlgebraEquiv n hQ).toContinuousLinearMap)
      (s.connectionForm hs A A') =
        SmoothForm.mpullback _ hf
          (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd A') :=
    (congrArg _ (s.connectionForm_eq_liftForm hs A A')).trans
      (FiberProd.mapCoeff_snd_comp_liftForm hf _ A A')
  have h₂ : SmoothForm.mpullback _ (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ)
      A' = SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ FiberProd.contMDiff_fiberwiseMap_snd A') := by
    rw [SmoothForm.mpullback_mpullback]
    refine SmoothForm.mpullback_congr _ _ ?_ _
    rw [← ManifoldTotalSpace.fiberwiseMap_comp]
    exact congrArg fiberwiseMap (funext fun b ↦ funext fun p ↦
      (snd_spinCToProdDetCircle n hQ s.frameFiber b p).symm)
  -- `d det` is the second component of `e`.
  exact h₂.trans (h₁.symm.trans (congrArg (fun L ↦ SmoothForm.mapCoeff L
    (s.connectionForm hs A A')) (groupLieAlgebraMap_det n hQ).symm))

/-- **The determinant connection of a `Spinᶜ` connection form is the circle connection.** For
connection forms `A` on `Fr(E)` and `A'` on the determinant circle bundle `Q`, the pushforward of
the `Spinᶜ` connection form `ω` along `ι : p ↦ [p, 1]` and the determinant `det : Spinᶜ(n) → U(1)`
is `A'`: it is the only connection form on `Q` whose pullback along `ι` is `d det ∘ ω`. -/
theorem detConnectionForm_connectionForm [FiniteDimensional ℝ EB] [T2Space B]
    [SigmaCompactSpace B] (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    s.detConnectionForm (s.connectionForm hs A A') = A' :=
  (eq_detConnectionForm (s.isConnectionForm_connectionForm hs A A' hA hA') hA'
    (s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm hs A A')).symm

section Representation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [SMulCommClass (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) ℝ W]
  [ContinuousSMul (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [ContMDiffSMul IC(n) 𝓘(ℝ, W) 1 (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) W]
  [DistribMulAction Circle W] [SMulCommClass Circle ℝ W] [ContinuousSMul Circle W]
  [ContMDiffSMul (𝓡 1) 𝓘(ℝ, W) 1 Circle W]

/-- **The `Spinᶜ` connection induces the circle connection.** Let `W` be a representation of
`U(1)` on which `Spinᶜ(n)` acts through its determinant `det`. The canonical map
`ι : p ↦ [p, 1]` identifies `P ×_{Spinᶜ(n)} W` with `Q ×_{U(1)} W`, `[p, w] ↦ [[p, 1], w]`
(`TauCeti.AssociatedBundle.equivOfEquivariant`), where `Q` is the determinant circle bundle. For a
one-form `A` on `Fr(E)` and a connection form `A'` on `Q`, with `Spinᶜ` form `ω`, and a section `σ`
of `P ×_{Spinᶜ(n)} W` differentiable at `x`,

`∇^{A'}_X (ι_* σ) = ι_* (∇^ω_X σ)`. -/
theorem covariantDerivative_equivOfEquivariant_inl_connectionForm
    (hW : ∀ (g : spinCGroup (realCliffordForm n 0) hQ) (w : W), g • w = det _ hQ g • w)
    (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) s.P W y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, W)) (fun y ↦ TotalSpace.mk' W y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A'
        (fun y ↦ AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
          (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ) hW y (σ y)) x X =
      AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
        (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ) hW x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  AssociatedBundle.covariantDerivative_equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
    (det _ hQ) ((contMDiff_realDet n hQ).mdifferentiableAt (by simp)) detInl(n)
    (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
    (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle (R := s.P) n hQ) hW
    hA' (s.mpullback_fiberwiseMap_inl_eq_mapCoeff_connectionForm hs A A') hσ X

end Representation

/-- **The `Spinᶜ` connection induces the circle connection on the determinant line.** The
canonical map `ι : p ↦ [p, 1]` identifies the determinant line `L = P ×_det ℂ` of `s` with the line
`Q ×_{U(1)} ℂ` associated with the determinant circle bundle `Q` by the standard character,
`[p, w] ↦ [[p, 1], w]`. For a one-form `A` on `Fr(E)` and a connection form `A'` on `Q`, with
`Spinᶜ` form `ω`, and a section `σ` of `L` differentiable at `x`,

`∇^{A'}_X (ι_* σ) = ι_* (∇^ω_X σ)`:

the connection that the `Spinᶜ` connection induces on its determinant line is `A'`. -/
theorem covariantDerivative_determinantLine_connectionForm
    (hA' : IsConnectionForm A') {σ : ∀ y, s.determinantLine y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DeterminantModel n))
      (fun y ↦ TotalSpace.mk' (DeterminantModel n) y (σ y)) x)
    (X : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A'
        (fun y ↦ AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
          (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
          DeterminantModel.smul_eq_det_smul y (σ y)) x X =
      AssociatedBundle.equivOfEquivariant (Q := spinCDetCircleBundle n hQ s.P)
        (det _ hQ) detInl(n) (fun _ ↦ inl_op_smul_spinCDetCircleBundle n hQ)
        DeterminantModel.smul_eq_det_smul x
        (AssociatedBundle.covariantDerivative (s.connectionForm hs A A') σ x X) :=
  covariantDerivative_equivOfEquivariant_inl_connectionForm s hs A A'
    DeterminantModel.smul_eq_det_smul hA' hσ X

end TauCeti.SpinCStructure
