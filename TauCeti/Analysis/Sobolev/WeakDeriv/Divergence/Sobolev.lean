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
open scoped RealInnerProductSpace

namespace TauCeti.W1p

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- In any orthonormal basis, the weak divergence of a field with components in
`W^{1,p}` is the sum of their weak derivatives along the corresponding basis vectors.
The components may be specified up to almost everywhere equality. -/
theorem hasWeakDivergenceOn_sum_gradient {u : E → E} (v : ι → W1p μ Ω p)
    (b : OrthonormalBasis ι ℝ E)
    (hv : ∀ i, value (v i) =ᵐ[μ.restrict Ω] fun x ↦ b.repr (u x) i) :
    HasWeakDivergenceOn μ Ω u (fun x ↦ ∑ i, ⟪gradient (v i) x, b i⟫) := by
  have h := HasWeakDivergenceOn.sum Finset.univ fun i _ ↦
    (hasWeakLineDerivOn_inner_gradient (v i) (b i)).hasWeakDivergenceOn_smul_const
  simp only [Finset.sum_fn] at h
  refine h.congr_ae ?_ Filter.EventuallyEq.rfl
  filter_upwards [ae_all_iff.mpr hv] with x hx
  simpa only [hx] using b.sum_repr (u x)

end TauCeti.W1p
