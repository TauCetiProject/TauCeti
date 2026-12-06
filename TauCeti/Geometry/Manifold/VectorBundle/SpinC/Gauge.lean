/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.MaurerCartan
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection

/-!
# Circle-valued gauge transformations of `Spinᶜ` connections

Let `P` be a smooth principal `Spinᶜ(n)`-bundle over `B`. A smooth map `u : B → U(1)` acts on `P`
through the central circle `z ↦ [1, z]` of `Spinᶜ(n)`, by the gauge transformation
`p ↦ p · [1, u(π p)]` (`CliffordAlgebra.spinCGroup.centralGauge`, defined in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.SpinC`), a group homomorphism from the
smooth circle-valued maps into the gauge group, compatible with products and inverses.

**Action on connection forms.** The gauge transformation `Φ_u` changes a connection form `A` by
`Φ_u^* A = Ad(u⁻¹) A + u^* θ`. The adjoint action of a central element is trivial, and the pullback
of the Maurer–Cartan form of `Spinᶜ(n)` along `[1, u ∘ π]` is the logarithmic derivative
`u⁻¹ du = i λ_u` carried into the central direction
(`CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`), where
`λ_u = ContMDiffMap.circleLogDeriv u`. In terms of the central lift `ã = ζ_(a / 2)` of a real
one-form `a` (`CliffordAlgebra.spinCGroup.realDetLiftForm`), whose action on the determinant line
is multiplication by `i a`, this reads

`Φ_u^* A = A + π^* (central lift of 2 λ_u)`

(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_centralGauge`). So the connection
that `u` transports `A` to, `Φ_{u⁻¹}^* A = A + π^* (central lift of -2 λ_u)`, induces on the
determinant line `L` the connection `A_L - 2 u⁻¹ du`: the weight-two action of the central circle
on `L` doubles the logarithmic derivative.

**Covariance.** On a representation on which the central circle acts with weight `k`, the gauge
transformation acts on sections of the associated bundle by `σ ↦ u^k σ`
(`CliffordAlgebra.spinCGroup.gaugeAction_centralGauge`). By the gauge covariance of induced
covariant derivatives
(`TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction`),
`∇_(A - 2 u⁻¹ du) (u^k σ) = u^k ∇_A σ`
(`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`).
The central circle acts on half-spinors with weight one and on `L` with weight two, so

`∇_(A - 2 u⁻¹ du) (u ψ) = u ∇_A ψ`

on spinors
(`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul`) and
`∇_(A - 2 u⁻¹ du) (u² λ) = u² ∇_A λ` on the determinant line
(`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul`),
where the `Spinᶜ` connections are indexed by the connections they induce on `L`.

**Curvature and pullback.** A gauge transformation changes the curvature of a connection form by
the adjoint action of its values, which is trivial for the central values `[1, u(π p)]`, so
`F_{Φ_u^* A} = F_A` (`TauCeti.PrincipalBundle.IsConnectionForm.`
`gaugeCurvature_mpullback_gaugeMap_centralGauge`). Hence the connection `A - 2 u⁻¹ du` to which `u`
transports `A` has the curvature of `A`, `F_{A - 2 u⁻¹ du} = F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.`
`gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv`). Since the real logarithmic
derivative is natural, `λ_{u ∘ f} = f^* λ_u` (`ContMDiffMap.circleLogDeriv_comp`), this transport is
compatible with pullback: along a smooth map `F` of total spaces of principal `Spinᶜ(n)`-bundles
covering `f`, `F^* (A - 2 u⁻¹ du) = F^* A - 2 (u ∘ f)⁻¹ d(u ∘ f)`
(`spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv`). Its compatibility
with products and inverses of gauge transformations is `ContMDiffMap.circleLogDeriv_mul` and
`ContMDiffMap.circleLogDeriv_inv`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_centralGauge`:
  `Φ_u^* A = A + π^* (central lift of 2 λ_u)`.
* `CliffordAlgebra.spinCGroup.gaugeAction_centralGauge`: on a representation on which the central
  circle acts with weight `k`, the gauge transformation acts by `u^k`.
* `spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`:
  `∇_(A - 2 u⁻¹ du) (u^k σ) = u^k ∇_A σ` on a representation of central weight `k`.
* `Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul`:
  `∇_(A - 2 u⁻¹ du) (u ψ) = u ∇_A ψ` on spinors.
* `spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul`:
  `∇_(A - 2 u⁻¹ du) (u² λ) = u² ∇_A λ` on the determinant line.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_centralGauge`:
  `F_{Φ_u^* A} = F_A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv`: `F_{A - 2 u⁻¹ du} = F_A`.
* `spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv`: pulling back the
  translate of `A` by the central lift of `c λ_u` along a bundle map covering `f` gives the
  translate of the pullback by the central lift of `c λ_{u ∘ f}`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, p. 4
  (the gauge group `Map(X, S¹)` of a `Spinᶜ` structure and its action on connections and spinors).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 and §11.8 (the gauge group, and connections induced on associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

attribute [local instance] finrank_real_complex_fact'

/-! ### The action on connection forms -/

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- **A circle-valued gauge transformation of a `Spinᶜ` connection form.** For a smooth map
`u : B → U(1)`, the central gauge transformation `Φ_u : p ↦ p · [1, u(π p)]` pulls a connection form
`A` back to `A + π^* ã`, where `ã` is the central lift of `2 λ_u`, with `u⁻¹ du = i λ_u`: on the
determinant line the induced connection changes by `2 u⁻¹ du`. -/
theorem mpullback_gaugeMap_centralGauge
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    SmoothForm.mpullback (gaugeMap (spinCGroup.centralGauge n hQ P u :
        ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
          spinCGroup (realCliffordForm n 0) hQ))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (spinCGroup.centralGauge n hQ P u).property)) A =
      A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((2 : ℝ) • u.circleLogDeriv)) := by
  -- `SmoothBundleForm.ext_eval₁` picks the product-bundle topology on the trivial bundle with
  -- fibre `𝔤 = 𝔰𝔭𝔦𝔫(n) × ℝ`, so extensionality is applied to the underlying rough forms.
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [show w = ![w 0] from (FinVec.etaExpand_eq w).symm]
  set v := w 0
  have hu := contMDiff_of_mem_gaugeGroup (spinCGroup.centralGauge n hQ P u).property
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu x v
  -- The central element `[1, u(π x)]` acts trivially on the Lie algebra.
  have hAd := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_eq_id_of_mem_center
    («I» := 𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
    (Subgroup.inv_mem _ (spinCGroup.ofCircle_mem_center _ hQ (u (ManifoldTotalSpace.proj _ P x)))))
    (A.val x ![v])
  have hproj : MDifferentiableAt (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) IB
      (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P) x :=
    (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _ x).mdifferentiableAt (by simp)
  have hofu : MDifferentiableAt IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (fun b ↦ spinCGroup.ofCircle _ hQ (u b)) (ManifoldTotalSpace.proj _ P x) :=
    ((spinCGroup.contMDiff_realOfCircle n hQ).comp u.contMDiff _).mdifferentiableAt (by simp)
  -- The pullback of the Maurer–Cartan form along `[1, u ∘ π]` is the central lift of `λ_u`.
  have hθ := (mfderiv_comp_apply x hofu hproj v).symm ▸
    spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle n hQ u _
      (mfderiv (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) IB
        (ManifoldTotalSpace.proj _ P) x v)
  -- The gauge function of `u` is `[1, u ∘ π]`.
  have hcoe : (spinCGroup.centralGauge n hQ P u :
      ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
        spinCGroup (realCliffordForm n 0) hQ) =
      (fun b ↦ spinCGroup.ofCircle _ hQ (u b)) ∘ ManifoldTotalSpace.proj _ P :=
    funext (spinCGroup.centralGauge_apply n hQ P u)
  rw [← hcoe, ← spinCGroup.centralGauge_apply n hQ P u x] at hθ
  rw [← spinCGroup.centralGauge_apply n hQ P u x] at hAd
  have hR : (A + SmoothForm.mpullback
      (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
      (spinCGroup.realDetLiftForm n hQ ((2 : ℝ) • u.circleLogDeriv))).val x ![v] =
      A.val x ![v] + spinCGroup.realCentralLift n hQ (u.circleLogDeriv.val
        (ManifoldTotalSpace.proj _ P x) ![mfderiv (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
          IB (ManifoldTotalSpace.proj _ P) x v]) := by
    simp [spinCGroup.realDetLiftForm_apply, Matrix.cons_fin_one, -spinCGroup.realDetLiftForm_smul]
  exact (sub_eq_iff_eq_add.mp (h.trans hAd)).trans
    ((congrArg (A.val x ![v] + ·) ((SmoothForm.mpullback_apply_one _ hu _ x v).trans hθ)).trans
      hR.symm)

end TauCeti.PrincipalBundle.IsConnectionForm

/-! ### Gauge invariance of the curvature -/

namespace TauCeti.PrincipalBundle.IsConnectionForm

/-- **The curvature is invariant under the central gauge transformations.** For a smooth map
`u : B → U(1)`, the central gauge transformation `Φ_u : p ↦ p · [1, u(π p)]` does not change the
curvature of a connection form: `F_{Φ_u^* A} = F_A`, since its values `[1, u(π p)]` are
central. -/
theorem gaugeCurvature_mpullback_gaugeMap_centralGauge
    {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
    [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
    [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    {β : (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (realSpinLieModel n × EuclideanSpace ℝ (Fin 1))}
    (hβ : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    gaugeCurvature β (SmoothForm.mpullback (gaugeMap (spinCGroup.centralGauge n hQ P u :
        ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
          spinCGroup (realCliffordForm n 0) hQ))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (spinCGroup.centralGauge n hQ P u).property)) A) =
      gaugeCurvature β A :=
  hA.gaugeCurvature_mpullback_gaugeMap_of_forall_mem_center hβ
    (contMDiff_of_mem_gaugeGroup (spinCGroup.centralGauge n hQ P u).property) fun x ↦
      (spinCGroup.centralGauge_apply n hQ P u x).symm ▸ spinCGroup.ofCircle_mem_center _ hQ _

/-- **The curvature is gauge invariant.** For a smooth map `u : B → U(1)` with `u⁻¹ du = i λ_u`,
the connection form `A + π^* ã` with `ã` the central lift of `-2 λ_u`, to which `u` transports `A`
and which induces on the determinant line the connection `A - 2 u⁻¹ du`, has the curvature of `A`:
`F_{A - 2 u⁻¹ du} = F_A`. -/
theorem gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv
    {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
    [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
    [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    {β : (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (realSpinLieModel n × EuclideanSpace ℝ (Fin 1))}
    (hβ : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    gaugeCurvature β (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv))) =
      gaugeCurvature β A := by
  -- The connection is the pullback of `A` along the central gauge transformation of `u⁻¹`.
  have h := hA.gaugeCurvature_mpullback_gaugeMap_centralGauge hβ u⁻¹
  rwa [hA.mpullback_gaugeMap_centralGauge, ContMDiffMap.circleLogDeriv_inv, smul_neg,
    ← neg_smul] at h

end TauCeti.PrincipalBundle.IsConnectionForm

/-! ### Covariance of the induced connections -/

namespace CliffordAlgebra.spinCGroup

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
  (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))] in
/-- **The central gauge transformations act with the weight of a representation.** If the central
circle acts on a complex representation `V` of `Spinᶜ(n)` with weight `k`,
`[1, z] • w = z ^ k • w`, then the central gauge transformation of `u : B → U(1)` acts on the fibre
of `P ×_{Spinᶜ(n)} V` over `b` by multiplication by `u(b) ^ k`. -/
theorem gaugeAction_centralGauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hQ z • w = ((z : ℂ) ^ k) • w)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) {b : B}
    (w : AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P V b) :
    AssociatedBundle.gaugeAction ℝ V b (centralGauge n hQ P u) w = ((u b : ℂ) ^ k) • w := by
  obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk (G := spinCGroup (realCliffordForm n 0) hQ) w
  rw [AssociatedBundle.gaugeAction_mk, centralGauge_apply, ManifoldTotalSpace.proj_homeomorph, hk,
    AssociatedBundle.mk_smul_scalar]

/-- **Gauge covariance of the induced connections, with central weight `k`.** Let the central
circle act on a complex representation `V` of `Spinᶜ(n)` with weight `k`, `[1, z] • w = z ^ k • w`.
For a smooth map `u : B → U(1)`, with `u⁻¹ du = i λ_u`, translating a `Spinᶜ` connection form `A`
by the central lift of `-2 λ_u`, which changes the connection it induces on the determinant line by
`-2 u⁻¹ du`, intertwines multiplication by `u ^ k` on sections of `P ×_{Spinᶜ(n)} V`:
`∇^(A + π^* ã)_v (u ^ k σ) = u(x) ^ k ∇^A_v σ` for a section `σ` differentiable at `x`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) V]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, V) 1
      (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hQ z • w = ((z : ℂ) ^ k) • w)
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P V y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ ((u y : ℂ) ^ k) • σ y) x v =
      ((u x : ℂ) ^ k) • AssociatedBundle.covariantDerivative A σ x v := by
  have key := AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA
    (centralGauge n hQ P u) hσ v
  rw [← map_inv, hA.mpullback_gaugeMap_centralGauge, ContMDiffMap.circleLogDeriv_inv, smul_neg,
    ← neg_smul] at key
  simpa only [gaugeAction_centralGauge k hk] using key

/-- **Gauge covariance of the connection on the determinant line.** For a smooth map
`u : B → U(1)`, with `u⁻¹ du = i λ_u`, translating a `Spinᶜ` connection form `A` by the central lift
of `-2 λ_u`, which changes the connection it induces on the determinant line `L` by `-2 u⁻¹ du`,
intertwines multiplication by `u²` on sections of `L`:
`∇^(A + π^* ã)_v (u² λ) = u(x)² ∇^A_v λ` for a section `λ` differentiable at `x`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {σ : ∀ y, detLineBundle n hQ P y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ ((u y : ℂ) ^ 2) • σ y) x v =
      ((u x : ℂ) ^ 2) • AssociatedBundle.covariantDerivative A σ x v := by
  simpa only [zpow_ofNat] using
    covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 2
      (fun z w ↦ by rw [DetFiber.ofCircle_smul, zpow_ofNat]) hA u hσ v

omit [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P] in
/-- **The transported connections are compatible with pullback.** Let `F` be a smooth map from the
total space of a principal `Spinᶜ(n)`-bundle `P'` over `B'` to that of `P`, covering a smooth map
`f : B' → B`, such as the canonical map from the pullback bundle `f *ᵖ P`. For a smooth map
`u : B → U(1)` with `u⁻¹ du = i λ_u` and any real `c`, pulling back along `F` the translate of a
connection form `A` by the central lift of `c λ_u` gives the translate of `F^* A` by the central
lift of `c λ_{u ∘ f}`. For `c = -2` this says that the gauge action of `u` on connections pulls
back to that of `u ∘ f`: `F^* (A - 2 u⁻¹ du) = F^* A - 2 (u ∘ f)⁻¹ d(u ∘ f)`. -/
theorem mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv
    {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
    {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
    {P' : B' → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P')]
    [∀ x, TopologicalSpace (P' x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P']
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P' IB'
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (c : ℝ) (f : C^∞⟮IB', B'; IB, B⟯)
    {F : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P' →
      ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P}
    (hF : ContMDiff (IB'.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) ∞ F)
    (hFf : ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P ∘ F =
      f ∘ ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P') :
    SmoothForm.mpullback F hF (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ (c • u.circleLogDeriv))) =
      SmoothForm.mpullback F hF A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P')
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P' IB' _)
        (realDetLiftForm n hQ (c • (u.comp f).circleLogDeriv)) := by
  rw [map_add, SmoothForm.mpullback_mpullback_of_comp_eq hF
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P' IB' _) f.contMDiff hFf,
    mpullback_realDetLiftForm, map_smul, ContMDiffMap.circleLogDeriv_comp]

end CliffordAlgebra.spinCGroup

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {ε : ℂ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]
  [ContMDiffFiberBundle ∞ SpinC P IB I]

/-- **Gauge covariance of the `Spinᶜ` connection on spinors.** For a smooth map `u : B → U(1)`,
with `u⁻¹ du = i λ_u`, translating a connection form `A` on a principal `Spinᶜ(4)`-bundle by the
central lift of `-2 λ_u`, which changes the connection on the determinant line by `-2 u⁻¹ du`,
intertwines multiplication by `u` on sections of the spinor bundle `W^ε`:
`∇^(A + π^* ã)_v (u ψ) = u(x) ∇^A_v ψ` for a section `ψ` differentiable at `x`. In the notation in
which `Spinᶜ` connections are indexed by the connections they induce on the determinant line, this
is `∇_(A - 2 u⁻¹ du) (u ψ) = u ∇_A ψ`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul
    {A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, o.spinorBundle hQ b ρ ε P y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε))
      (fun y ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ (u y : ℂ) • ψ y) x v =
      (u x : ℂ) • AssociatedBundle.covariantDerivative A ψ x v := by
  simpa only [zpow_one] using
    spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 1
      (fun z ψ ↦ by rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]) hA u hψ v

end Orientation
