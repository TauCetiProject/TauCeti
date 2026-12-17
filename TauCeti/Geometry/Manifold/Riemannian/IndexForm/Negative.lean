/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic

/-!
# A negative index-form direction from a parallel normal field

If a smooth field `V` along a curve is parallel, nonzero and orthogonal to the curve velocity on
an interval `[a, b]`, and the curvature is positive for every independent pair of tangent vectors
at the points of `γ` on `[a, b]`, then the index form of `V` is strictly negative.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Part II (second variation and the
  index form).
-/

public section

open Bundle CovariantDerivative Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}

/-- A nonzero parallel normal field gives a strictly negative index-form direction under positive
curvature. -/
theorem indexForm_neg_of_parallel_normal {a b : ℝ} (hab : a < b)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t ∈ Icc a b, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t ∈ Icc a b, inner ℝ (V t) (curveVelocity I γ t) = 0)
    (hVne : ∀ t ∈ Icc a b, V t ≠ 0)
    (hvelne : ∀ t ∈ Icc a b, curveVelocity I γ t ≠ 0)
    (hK : ∀ t ∈ Icc a b, ∀ u v : TangentSpace I (γ t), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) u v v) u) :
    TauCeti.Manifold.indexForm I γ V V a b < 0 := by
  have hcont : Continuous (TauCeti.Manifold.indexFormIntegrand I γ V V) :=
    TauCeti.Manifold.continuous_indexFormIntegrand hVsmooth hVsmooth
  have hlt : ∀ t ∈ Icc a b, TauCeti.Manifold.indexFormIntegrand I γ V V t < 0 := by
    intro t ht
    rw [TauCeti.Manifold.indexFormIntegrand_def, hVpar t ht]
    simp only [inner_zero_left, zero_sub]
    have hli : LinearIndependent ℝ ![V t, curveVelocity I γ t] := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero
      · intro i
        fin_cases i
        · exact hVne t ht
        · exact hvelne t ht
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [hVnormal t ht, real_inner_comm]
    have hpos := hK t ht (V t) (curveVelocity I γ t) hli
    exact neg_lt_zero.mpr hpos
  have hle : ∀ t ∈ Ioc a b,
      TauCeti.Manifold.indexFormIntegrand I γ V V t ≤ (0 : ℝ) :=
    fun t ht ↦ (hlt t (Ioc_subset_Icc_self ht)).le
  have hex : ∃ c ∈ Icc a b,
      TauCeti.Manifold.indexFormIntegrand I γ V V c < (0 : ℝ) :=
    ⟨a, ⟨le_rfl, hab.le⟩, hlt a ⟨le_rfl, hab.le⟩⟩
  have hltint : (∫ t in a..b, TauCeti.Manifold.indexFormIntegrand I γ V V t) <
      ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (hcont.continuousOn.mono (subset_univ _)) continuousOn_const hle hex
  simpa [TauCeti.Manifold.indexForm_def] using hltint

end TauCeti.Manifold
