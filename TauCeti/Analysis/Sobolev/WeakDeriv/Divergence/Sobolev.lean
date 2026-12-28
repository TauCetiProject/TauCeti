/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.Sobolev.W1p.Symmetry

/-!
# Weak divergence of a field with Sobolev components

The diagonal sum of the weak gradients represents the weak divergence. This identifies
the scalar datum in a divergence constraint directly from scalar Sobolev representatives,
without requiring a choice of vector-valued Sobolev norm.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti.W1p

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ENNReal} [Fact (1 ≤ p)]

/-- A field with components in `W^{1,p}` has the sum of the diagonal weak derivatives as
its weak divergence. The components may be specified up to almost everywhere equality. -/
theorem hasWeakDivergenceOn_sum_gradient {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (v : ι → W1p μ Ω p)
    (hv : ∀ i, value (v i) =ᵐ[μ.restrict Ω] fun x ↦ u x i) :
    HasWeakDivergenceOn μ Ω u (fun x ↦ ∑ i, gradient (v i) x i) := by
  classical
  have h := HasWeakDivergenceOn.sum Finset.univ fun i _ ↦
    (hasWeakLineDerivOn_inner_gradient (v i)
      (EuclideanSpace.single i 1)).hasWeakDivergenceOn_smul_const
  simp only [Finset.sum_fn, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h
  refine h.congr_ae ?_ Filter.EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr hv] with x hx
  simpa only [hx, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun ι ℝ).sum_repr (u x)

end TauCeti.W1p
