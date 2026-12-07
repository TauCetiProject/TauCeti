/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge

/-!
# The central gauge transformations of a principal `Spinᶜ` bundle

Let `P` be a principal `Spinᶜ(n)`-bundle over `B`. A smooth map `u : B → U(1)` acts on `P`
through the central circle `z ↦ [1, z]` of `Spinᶜ(n)`, by the gauge transformation
`p ↦ p · [1, u(π p)]` (`CliffordAlgebra.spinCGroup.centralGauge`). Since `[1, z]` is central, this
is a gauge transformation, and `u ↦ [1, u ∘ π]` is a group homomorphism from the smooth
circle-valued maps into the gauge group, compatible with products and inverses.

## Main definitions

* `CliffordAlgebra.spinCGroup.centralGauge n hQ P`: the gauge transformation `[1, u ∘ π]` of a
  smooth map `u : B → U(1)`, as a group homomorphism into the gauge group of `P`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_centralGauge`: the
  central gauge transformations preserve the curvature of connection forms, `F_{Φ_u^* A} = F_A`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants and the Van de Ven conjecture*, 1995, p. 4
  (the gauge group `Map(X, S¹)` of a `Spinᶜ` structure).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped Manifold ContDiff

namespace CliffordAlgebra.spinCGroup

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (P : B → Type*) [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]

/-- The **central gauge transformation** of a smooth map `u : B → U(1)`: the gauge transformation
`p ↦ p · [1, u(π p)]` of a principal `Spinᶜ(n)`-bundle `P`, through the central circle
`z ↦ [1, z]`. It is a group homomorphism from the smooth circle-valued maps on the base into the
gauge group. -/
def centralGauge : C^∞⟮IB, B; 𝓡 1, Circle⟯ →*
    gaugeGroup (spinCGroup (realCliffordForm n 0) hQ) P IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) where
  toFun u := ⟨(ofCircle _ hQ ∘ u) ∘ ManifoldTotalSpace.proj _ P,
    comp_proj_mem_gaugeGroup ((contMDiff_realOfCircle n hQ).comp u.contMDiff)
      fun _ ↦ ofCircle_mem_center _ hQ _⟩
  map_one' := Subtype.ext <| funext fun _ ↦ by simp
  map_mul' u v := Subtype.ext <| funext fun _ ↦ by simp

/-- The central gauge transformation of `u` takes the value `[1, u(π x)]` at `x`. -/
@[simp]
theorem centralGauge_apply (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    (x : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P) :
    (centralGauge n hQ P u : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
        spinCGroup (realCliffordForm n 0) hQ) x =
      ofCircle _ hQ (u (ManifoldTotalSpace.proj _ P x)) :=
  (rfl)

end CliffordAlgebra.spinCGroup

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

end TauCeti.PrincipalBundle.IsConnectionForm
