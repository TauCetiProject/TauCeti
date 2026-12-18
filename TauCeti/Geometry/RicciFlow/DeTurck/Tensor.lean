/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Symmetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.RicciFlow.DeTurck

/-!
# The Ricci–DeTurck tensor

For a smooth metric and a background metric, the Ricci–DeTurck tensor is the symmetric
bilinear section `-2 Ric(g) + 𝓛_W g`, where `W` is the DeTurck field of `g` relative to the
background. The tensor reduces to `-2 Ric(g)` when both metrics agree and when `g` is a positive
constant multiple of the background.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g gbar : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

variable [T2Space M]

/-- The Ricci–DeTurck tensor as a smooth section of the symmetric bilinear bundle. -/
def ricciDeTurckTensor :
    Cₛ^∞⟮I; symmetricBilinearMaps ℝ E ℝ,
      fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace I x) ℝ⟯ :=
  (symmetricBilinearSectionEquiv I ∞).symm
    ⟨(-2 : ℝ) • g.ricciBilinearSection + g.lieDerivative (g.deTurckSection gbar),
      (mem_symmetricBilinearSections _).2 fun x u v ↦ by
        simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
          add_apply, smul_apply,
          g.ricciBilinearSection_comm x u v,
          g.lieDerivative_comm (g.deTurckSection gbar) x u v]⟩

/-- The Ricci–DeTurck tensor pairs tangent vectors as minus twice Ricci plus the metric Lie
derivative along the DeTurck field. -/
@[simp]
theorem ricciDeTurckTensor_apply (x : M) (u v : TangentSpace I x) :
    (g.ricciDeTurckTensor gbar x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v =
      -2 * g.ricciTensor x u v + g.lieDerivative (g.deTurckSection gbar) x u v := by
  rw [ricciDeTurckTensor, coe_symmetricBilinearSectionEquiv_symm_apply]
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, smul_eq_mul,
    ricciBilinearSection_apply]

/-- The Ricci–DeTurck tensor with identical metrics is minus twice the Ricci tensor. -/
theorem ricciDeTurckTensor_self_apply (x : M) (u v : TangentSpace I x) :
    (g.ricciDeTurckTensor g x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v =
      -2 * g.ricciTensor x u v := by
  simp [ricciDeTurckTensor_apply]

/-- The Ricci–DeTurck correction vanishes on positive constant rescalings of the background. -/
theorem ricciDeTurckTensor_rescale_const_apply {a : ℝ} (ha : 0 < a)
    (x : M) (u v : TangentSpace I x) :
    let g' := g.rescale (fun _ ↦ a) contMDiff_const fun _ ↦ ha
    (g'.ricciDeTurckTensor g x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) u v =
      -2 * g'.ricciTensor x u v := by
  dsimp only
  rw [ricciDeTurckTensor_apply, deTurckSection_rescale_const, lieDerivative_zero]
  simp

end Bundle.ContMDiffRiemannianMetric
