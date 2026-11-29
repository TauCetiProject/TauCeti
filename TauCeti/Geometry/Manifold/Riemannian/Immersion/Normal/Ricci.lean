/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.NormalBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.TwoSided

/-!
# Normal contraction of the ambient Ricci tensor

The trace of the ambient Ricci tensor restricted to the normal space makes sense in every
codimension. On a hypersurface it is the Ricci curvature in any unit normal direction, so
the scalar is defined globally even for a one-sided hypersurface.
-/

public noncomputable section

open Bundle Filter Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The metric trace of the ambient Ricci tensor on the orthogonal complement of the
differential of `f`. -/
def normalRicciTrace (f : M → N) (x : M) : ℝ :=
  let ι := (orthogonalNormalSpace I J f x).subtype
  LinearMap.BilinMap.metricTrace ((cov.ricciTensor (f x)).compl₁₂ ι ι)

/-- In an orthonormal normal frame, the normal Ricci trace is the sum of diagonal Ricci values. -/
theorem normalRicciTrace_eq_sum {ι : Type*} [Fintype ι] {f : M → N} {x : M}
    (b : OrthonormalBasis ι ℝ (orthogonalNormalSpace I J f x)) :
    normalRicciTrace (I := I) cov f x = ∑ i, cov.ricciTensor (f x) (b i) (b i) := by
  unfold normalRicciTrace
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ b]
  rfl

/-- If the normal space is a line, either unit normal gives the same Ricci contraction. -/
theorem normalRicciTrace_eq_ricciTensor_of_finrank_eq_one {f : M → N} {x : M}
    (hline : finrank ℝ (orthogonalNormalSpace I J f x) = 1)
    (ν : orthogonalNormalSpace I J f x) (hν : ‖ν‖ = 1) :
    normalRicciTrace (I := I) cov f x = cov.ricciTensor (f x) ν ν := by
  unfold normalRicciTrace
  rw [LinearMap.BilinMap.metricTrace_eq_apply_of_finrank_eq_one _ hline hν]
  rfl

/-- For a codimension-one immersion, the normal Ricci trace is the Ricci tensor evaluated on
any unit normal. -/
theorem normalRicciTrace_eq_ricciTensor_of_codim_one [FiniteDimensional ℝ E] {f : M → N} {x : M}
    (hinj : Function.Injective (mfderiv I J f x)) (hr : finrank ℝ V = finrank ℝ E + 1)
    (ν : orthogonalNormalSpace I J f x) (hν : ‖ν‖ = 1) :
    normalRicciTrace (I := I) cov f x = cov.ricciTensor (f x) ν ν :=
  normalRicciTrace_eq_ricciTensor_of_finrank_eq_one cov
    (finrank_orthogonalNormalSpace_eq_one hinj hr) ν hν

/-- The normal Ricci scalar of a `C¹` hypersurface immersion is continuous. A local unit
normal supplies the expression near each point, including on one-sided hypersurfaces. -/
theorem continuous_normalRicciTrace_of_codim_one [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle J 0 V (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) (hr : finrank ℝ V = finrank ℝ E + 1) :
    Continuous (normalRicciTrace (I := I) cov f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let g : C^1⟮I, M; J, N⟯ := ⟨f, hf⟩
  have : IsManifold J ((0 : ℕ∞ω) + 1) N := by
    simpa only [zero_add] using (inferInstance : IsManifold J 1 N)
  obtain ⟨U, hU, hx₀, ν, hν, hνmem, hνnorm⟩ :=
    exists_contMDiffOn_unit_orthogonalNormalSpace (f := g) (m := 0)
      hf hinj (by simp) (r := 0) hr x₀
  have hv : ContinuousAt (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) x₀ :=
    (Pullback.continuous_lift V (TangentSpace J) g).continuousAt.comp
      (hν.continuousOn.continuousAt (hU.mem_nhds hx₀))
  have hc : ContinuousAt (fun x ↦ cov.ricciTensor (f x) (ν x) (ν x)) x₀ :=
    cov.continuous_ricciTensor_apply_self_tangentBundle.continuousAt.comp hv
  refine hc.congr ?_
  filter_upwards [hU.mem_nhds hx₀] with x hx
  exact (normalRicciTrace_eq_ricciTensor_of_codim_one cov (hinj x) hr
    ⟨ν x, hνmem x⟩ (hνnorm x hx)).symm

end TauCeti
