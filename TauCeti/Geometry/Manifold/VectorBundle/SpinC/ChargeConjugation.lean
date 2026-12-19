/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.ChargeConjugation
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Gauge

/-!
# Charge conjugation of `Spinᶜ` connections

Let `P` be a smooth principal `Spinᶜ(4)`-bundle over `B`, with spinor bundle
`W^ε = P ×_{Spinᶜ(4)} W^ε` (`Orientation.spinorBundle`). The charge conjugate of `P` is its
extension along charge conjugation `χ : [s, z] ↦ [s, z⁻¹]` of `Spinᶜ(4)`, whose associated bundles
are those of `P` itself through representations composed with `χ`. Here the spinor bundle of the
charge conjugate is taken in that form, as the bundle `P ×_{Spinᶜ(4)} W'^ε'` associated with `P`
through the half-spin representation composed with `χ` (`Orientation.chargeConjSpinorBundle`, with
model fibre `Orientation.SpinCConjHalfSpinor`). A connection form `A` on `P` induces covariant
derivatives on both bundles (`TauCeti.AssociatedBundle.covariantDerivative`). The central circle
acts on the charge-conjugate spinors with weight `-1` instead of `1`, so on them `A` induces the
conjugate connection `Ā`: translating `A` by the central lift of `a` changes it by `-i a / 2`
instead of `i a / 2`. This file shows that charge conjugation of spinors
`(A, ψ, u) ↦ (Ā, j ψ, ū)` is compatible with the connections and the gauge actions.

Let `j : W → W'` be a conjugate-linear map of Clifford modules commuting with Clifford
multiplication, such as the quaternionic structure of the spinors, and `ε' = conj ε`.

* **Spinors.** Since `j` intertwines the half-spin representation with its charge conjugate
  (`Orientation.SpinCHalfSpinor.chargeConjCLM_smul`), `[p, ψ] ↦ [p, j ψ]` is a well-defined
  real-linear map `Θ : W^ε_x → W'^ε'_x` of the fibres (`Orientation.spinorBundleChargeConj`,
  `Orientation.spinorBundleChargeConj_mk`). It is conjugate-linear,
  `Θ (c ψ) = conj c Θ ψ` (`Orientation.spinorBundleChargeConj_smul_complex`).
* **Connections.** Induced connections commute with descended equivariant real-linear maps
  (`TauCeti.AssociatedBundle.covariantDerivative_continuousLinearMap`), so
  `∇^A_v (Θ ψ) = Θ (∇^A_v ψ)` for every connection form `A`
  (`Orientation.covariantDerivative_spinorBundleChargeConj`): charge conjugation carries the
  `Spinᶜ` connection of `A` on `W^ε` to the conjugate connection on the charge-conjugate spinors.
* **Changing the determinant connection.** Translating `A` by the central lift `ã` of a real
  one-form `a`, which changes the connection on the determinant line of `P` by `i a` and the
  connection on `W^ε` by `i a / 2`
  (`TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`), changes
  the connection on the charge-conjugate spinors, of central weight `-1`, by `-i a / 2`
  (`Orientation.SpinCConjHalfSpinor.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`),
  as the conjugate of a connection must.
* **Gauge transformations.** The central gauge transformation of a smooth `u : B → U(1)` acts on
  the charge-conjugate spinors by `ū = u⁻¹`
  (`Orientation.SpinCConjHalfSpinor.gaugeAction_centralGauge`), and `Θ` intertwines the gauge
  actions (`Orientation.spinorBundleChargeConj_gaugeAction_centralGauge`):
  `Θ (u ψ) = ū Θ ψ`. Translating `A` by the central lift of `-2 λ_u`, `u⁻¹ du = i λ_u`, which is
  the gauge transform `A - 2 u⁻¹ du` of `A` on the determinant line, intertwines multiplication by
  `ū` on the charge-conjugate spinors
  (`Orientation.SpinCConjHalfSpinor.`
  `covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_inv_smul`).

## Main definitions

* `Orientation.chargeConjSpinorBundle`: the spinor bundle of the charge conjugate, associated with
  `P` through the charge-conjugate half-spin representation.
* `Orientation.spinorBundleChargeConj`: charge conjugation of spinors `[p, ψ] ↦ [p, j ψ]`.

## Main results

* `Orientation.covariantDerivative_spinorBundleChargeConj`: `∇^A (Θ ψ) = Θ (∇^A ψ)`.
* `Orientation.SpinCConjHalfSpinor.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`:
  the central translate by `ã` changes the connection on charge-conjugate spinors by `-i a / 2`.
* `Orientation.spinorBundleChargeConj_gaugeAction_centralGauge`: `Θ (u ψ) = ū Θ ψ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8 (charge
  conjugation `(A, ψ) ↦ (Ā, j ψ)` of Seiberg–Witten configurations).
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.CliffordAlgebra CliffordAlgebra TauCeti.PrincipalBundle
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (ε : ℂ)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (P : B → Type*) [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]

/-- The spinor bundle `W^ε` of the charge conjugate of a principal `Spinᶜ(4)`-bundle `P`, read on
`P` itself: the bundle `P ×_{Spinᶜ(4)} W^ε` associated with `P` through the half-spin
representation composed with charge conjugation `χ [s, z] = [s, z⁻¹]`. -/
abbrev chargeConjSpinorBundle : B → Type _ :=
  AssociatedBundle SpinC P (SpinCConjHalfSpinor o hQ b ρ ε)

/-- The spinor bundle of the charge conjugate of a `C^k` principal `Spinᶜ(4)`-bundle is a `C^k`
vector bundle. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffFiberBundle k SpinC P IB I] :
    ContMDiffVectorBundle k (SpinCConjHalfSpinor o hQ b ρ ε) (o.chargeConjSpinorBundle hQ b ρ ε P)
      IB :=
  AssociatedBundle.contMDiffVectorBundle (𝕜 := ℝ) I

variable {o hQ b ρ ε P}
variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'} {ε' : ℂ} (j : W →ₛₗ[starRingEnd ℂ] W')
  (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε')

/-! ### Charge conjugation of spinors -/

/-- **Charge conjugation of spinors** `Θ : W^ε_x → W'^ε'_x`, `[p, ψ] ↦ [p, j ψ]`, from the spinor
bundle of `P` to the spinor bundle of its charge conjugate, for a conjugate-linear map `j` of
Clifford modules commuting with Clifford multiplication. It is well defined because `j`
intertwines the half-spin representation with its charge conjugate. -/
def spinorBundleChargeConj (x : B) :
    o.spinorBundle hQ b ρ ε P x →L[ℝ] o.chargeConjSpinorBundle hQ b ρ' ε' P x :=
  AssociatedBundle.continuousLinearMap (SpinCHalfSpinor.chargeConjCLM j hj hε)
    (SpinCHalfSpinor.chargeConjCLM_smul j hj hε) x

/-- Charge conjugation of spinors is the map of associated bundles descended from charge
conjugation of half-spinors, so the general API of `TauCeti.AssociatedBundle.continuousLinearMap`
(smoothness on sections, chart formulas) applies to it. -/
theorem spinorBundleChargeConj_def (x : B) :
    spinorBundleChargeConj (o := o) (hQ := hQ) (b := b) (P := P) j hj hε x =
      AssociatedBundle.continuousLinearMap (SpinCHalfSpinor.chargeConjCLM j hj hε)
        (SpinCHalfSpinor.chargeConjCLM_smul j hj hε) x :=
  (rfl)

/-- Charge conjugation of spinors in a frame: `[p, ψ] ↦ [p, j ψ]`. -/
@[simp]
theorem spinorBundleChargeConj_mk {x : B} (p : P x) (ψ : SpinCHalfSpinor o hQ b ρ ε) :
    spinorBundleChargeConj j hj hε x (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p (SpinCHalfSpinor.chargeConjCLM j hj hε ψ) :=
  AssociatedBundle.continuousLinearMap_mk _ _ p ψ

/-- **Charge conjugation of spinors is conjugate-linear**: `Θ (c ψ) = conj c Θ ψ`. -/
@[simp]
theorem spinorBundleChargeConj_smul_complex {x : B} (c : ℂ) (ψ : o.spinorBundle hQ b ρ ε P x) :
    spinorBundleChargeConj j hj hε x (c • ψ) =
      starRingEnd ℂ c • spinorBundleChargeConj j hj hε x ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk (G := SpinC) ψ
  rw [← AssociatedBundle.mk_smul_scalar, spinorBundleChargeConj_mk, spinorBundleChargeConj_mk,
    SpinCHalfSpinor.chargeConjCLM_smul_complex, AssociatedBundle.mk_smul_scalar]

/-! ### Connections -/

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ SpinC P IB I]

/-- **Charge conjugation of `Spinᶜ` connections.** For a connection form `A` on `P`, charge
conjugation of spinors carries the covariant derivative that `A` induces on the spinor bundle
`W^ε` to the covariant derivative that `A` induces on the spinor bundle of the charge conjugate:
`∇^A_v (Θ ψ) = Θ (∇^A_v ψ)` for a section `ψ` differentiable at `x`. The latter connection is the
conjugate connection `Ā`, which changes by `-i a / 2` where the former changes by `i a / 2`
(`Orientation.SpinCConjHalfSpinor.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply`). -/
theorem covariantDerivative_spinorBundleChargeConj
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    {ψ : ∀ y, o.spinorBundle hQ b ρ ε P y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε))
      (fun y ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative A (fun y ↦ spinorBundleChargeConj j hj hε y (ψ y)) x v =
      spinorBundleChargeConj j hj hε x (AssociatedBundle.covariantDerivative A ψ x v) :=
  AssociatedBundle.covariantDerivative_continuousLinearMap A _ _ hψ v

namespace SpinCConjHalfSpinor

/-- The central lift of `a` acts on charge-conjugate half-spinors by multiplication by
`-i a(v) / 2`. -/
theorem fundamentalLinearMap_realDetLiftForm_apply (a : SmoothForm IB B ℝ 1)
    (x : B) (v : Fin 1 → TangentSpace IB x) (ψ : SpinCConjHalfSpinor o hQ b ρ ε) :
    fundamentalLinearMap I SpinC (SpinCConjHalfSpinor o hQ b ρ ε)
        ((spinCGroup.realDetLiftForm 4 hpos a).val x v) ψ =
      (-((a.val x v : ℂ) / 2 * Complex.I)) • ψ := by
  rw [spinCGroup.fundamentalLinearMap_realDetLiftForm_apply 4 hpos (-1)
    (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) a x v ψ, Int.cast_neg, Int.cast_one]
  congr 1
  ring

/-- **The conjugate connection changes by `-i a / 2`.** Translating a connection form `A` on a
principal `Spinᶜ(4)`-bundle by the central lift of a real one-form `a`, which changes the
connection on the determinant line by `i a` and the `Spinᶜ` connection on spinors by `i a / 2`,
translates the covariant derivative induced on the charge-conjugate spinors by `-i a / 2`:
`∇^(A + π^* ã)_v ψ = ∇^A_v ψ - (i a(v) / 2) ψ(x)`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_apply
    (A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1)
    (a : SmoothForm IB B ℝ 1) (ψ : ∀ y, o.chargeConjSpinorBundle hQ b ρ ε P y) {x : B}
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos a)) ψ x v =
      AssociatedBundle.covariantDerivative A ψ x v -
        ((a.val x ![v] : ℂ) / 2 * Complex.I) • ψ x := by
  rw [AssociatedBundle.covariantDerivative_add_mpullback_proj_realDetLiftForm_apply (-1)
    (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) A a ψ v, sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  ring

/-! ### Gauge transformations -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ SpinC P IB I] in
/-- **The central gauge transformations act on charge-conjugate spinors by `ū`.** The central
gauge transformation of a smooth `u : B → U(1)` acts on the fibre of the charge-conjugate spinor
bundle over `x` by multiplication by `u(x)⁻¹ = conj u(x)`. -/
@[simp]
theorem gaugeAction_centralGauge (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) {x : B}
    (ψ : o.chargeConjSpinorBundle hQ b ρ ε P x) :
    AssociatedBundle.gaugeAction ℝ (SpinCConjHalfSpinor o hQ b ρ ε) x
        (spinCGroup.centralGauge 4 hpos P u) ψ = ((u x : ℂ))⁻¹ • ψ := by
  rw [spinCGroup.gaugeAction_centralGauge (-1) (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) u ψ,
    zpow_neg_one]

/-- **Gauge covariance of the conjugate connection.** For a smooth map `u : B → U(1)`, with
`u⁻¹ du = i λ_u`, translating a connection form `A` on a principal `Spinᶜ(4)`-bundle by the central
lift of `-2 λ_u`, which changes the connection on the determinant line by `-2 u⁻¹ du`, intertwines
multiplication by `ū = u⁻¹` on sections of the charge-conjugate spinor bundle:
`∇^(A + π^* ã)_v (u⁻¹ ψ) = u(x)⁻¹ ∇^A_v ψ` for a section `ψ` differentiable at `x`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_inv_smul
    {A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, o.chargeConjSpinorBundle hQ b ρ ε P y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, SpinCConjHalfSpinor o hQ b ρ ε))
      (fun y ↦ TotalSpace.mk' (SpinCConjHalfSpinor o hQ b ρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ ((u y : ℂ))⁻¹ • ψ y) x v =
      ((u x : ℂ))⁻¹ • AssociatedBundle.covariantDerivative A ψ x v := by
  simpa only [zpow_neg_one] using
    spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul (-1)
      (fun z ψ ↦ by rw [ofCircle_smul, zpow_neg_one]) hA u hψ v

end SpinCConjHalfSpinor

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ SpinC P IB I] in
/-- **Charge conjugation intertwines the gauge actions**: the central gauge transformation of a
smooth `u : B → U(1)` acts on spinors by `u` and on charge-conjugate spinors by `ū`, and
`Θ (u ψ) = ū Θ ψ`. -/
theorem spinorBundleChargeConj_gaugeAction_centralGauge (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) {x : B}
    (ψ : o.spinorBundle hQ b ρ ε P x) :
    spinorBundleChargeConj j hj hε x (AssociatedBundle.gaugeAction ℝ (SpinCHalfSpinor o hQ b ρ ε) x
        (spinCGroup.centralGauge 4 hpos P u) ψ) =
      AssociatedBundle.gaugeAction ℝ (SpinCConjHalfSpinor o hQ b ρ' ε') x
        (spinCGroup.centralGauge 4 hpos P u) (spinorBundleChargeConj j hj hε x ψ) := by
  rw [SpinCConjHalfSpinor.gaugeAction_centralGauge,
    spinCGroup.gaugeAction_centralGauge 1
      (fun z ψ ↦ by rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]) u ψ, zpow_one,
    spinorBundleChargeConj_smul_complex, ← Circle.coe_inv_eq_conj, Circle.coe_inv]

end Orientation
