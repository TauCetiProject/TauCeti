/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
public import TauCeti.Geometry.Sphere.Circle
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Reparametrization of filling area

A bi-Lipschitz homeomorphism of the unit sphere preserves the filling area of a boundary map.
Its cone is Lipschitz and carries the closed unit ball bijectively onto itself. Precomposing a
filling with this extension preserves its area and gives exactly the reparametrized boundary.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Metric Set
open scoped Manifold NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {σ : sphere (0 : F) 1 ≃ₜ sphere (0 : F) 1} {L : ℝ≥0}

section Circle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The standard identification of the Euclidean unit circle with the complex unit circle
preserves the filling area of any boundary map. -/
@[simp]
theorem fillingArea_comp_sphereHomeomorphCircle (γ : Circle → M) :
    fillingArea I (γ ∘ EuclideanSpace.sphereHomeomorphCircle) = fillingArea I γ := by
  convert fillingArea_comp_linearIsometryEquiv (I := I) γ
    Complex.orthonormalBasisOneI.repr.symm using 2
  funext x
  exact congrArg γ (Subtype.ext (EuclideanSpace.coe_sphereHomeomorphCircle_apply x))

end Circle

section Transport

variable {M : Type*} [PseudoEMetricSpace M]
  {γ : sphere (0 : F) 1 → M} {g : F → M}

/-- A Lipschitz change of boundary parameters transports fillings by precomposition with its
radial extension. -/
theorem IsLipschitzFilling.comp_sphereCone (hg : IsLipschitzFilling γ g)
    (hσ : LipschitzWith L σ) : IsLipschitzFilling (γ ∘ σ) (g ∘ σ.sphereCone) := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  exact ⟨⟨K * (1 + 2 * L), hK.comp (σ.lipschitzWith_sphereCone hσ).lipschitzOnWith
    (σ.bijOn_sphereCone_closedBall 1).mapsTo⟩,
    fun u ↦ by simpa only [comp_apply, Homeomorph.sphereCone_apply_coe] using hg.apply_eq (σ u)⟩

end Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace M] [MeasurableSpace M]
  [BorelSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section Area

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {γ : sphere (0 : V) 1 → M} {g : V → M} {σ : sphere (0 : V) 1 ≃ₜ sphere (0 : V) 1}
  {L L' : ℝ≥0}

/-- Precomposition with the radial extension of a Lipschitz boundary homeomorphism preserves
the area of a filling. -/
theorem IsLipschitzFilling.parametricAreaOn_comp_sphereCone (hg : IsLipschitzFilling γ g)
    (hσ : LipschitzWith L σ) :
    parametricAreaOn I (g ∘ σ.sphereCone) (closedBall 0 1) =
      parametricAreaOn I g (closedBall 0 1) := by
  have hball : closedBall (0 : V) 1 =ᵐ[volume] interior (closedBall 0 1) := by
    rw [interior_closedBall _ one_ne_zero]
    exact volume.addHaar_closedBall_ae_eq_ball_of_ne_zero _ _ one_ne_zero
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  exact parametricAreaOn_comp_eq_of_bijOn hball hball
    (locallyLipschitzOn_iff_restrict.mpr hK.to_restrict.locallyLipschitz)
    (σ.lipschitzWith_sphereCone hσ).locallyLipschitz.locallyLipschitzOn
    (σ.bijOn_sphereCone_closedBall 1)

private theorem fillingArea_comp_homeomorph_le (γ : sphere (0 : V) 1 → M)
    (hσ : LipschitzWith L σ) : fillingArea I (γ ∘ σ) ≤ fillingArea I γ :=
  le_fillingArea_iff.2 fun _ hg ↦
    (fillingArea_le (hg.comp_sphereCone hσ)).trans_eq (hg.parametricAreaOn_comp_sphereCone hσ)

/-- A bi-Lipschitz homeomorphism of the unit sphere preserves the filling area of a boundary
map. This applies to nonlinear changes of speed of a loop. -/
theorem fillingArea_comp_homeomorph (γ : sphere (0 : V) 1 → M)
    (hσ : LipschitzWith L σ) (hσ' : LipschitzWith L' σ.symm) :
    fillingArea I (γ ∘ σ) = fillingArea I γ := by
  refine le_antisymm (fillingArea_comp_homeomorph_le γ hσ) ?_
  have hcancel : (γ ∘ σ) ∘ σ.symm = γ := funext fun u ↦
    congrArg γ (σ.apply_symm_apply u)
  simpa only [hcancel] using (fillingArea_comp_homeomorph_le (I := I) (γ ∘ σ) hσ')

end Area

end TauCeti
