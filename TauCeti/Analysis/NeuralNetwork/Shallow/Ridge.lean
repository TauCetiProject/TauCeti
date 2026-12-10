/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Analysis.InnerProductSpace.RidgeFunction

/-!
# Reduction of network density to one variable

Substituting `t = ⟪a, x⟫` into a univariate network gives a network on a real inner product space
`E`: the unit `σ (w * t + b)` becomes `σ (⟪w • a, x⟫ + b)`. So whatever univariate networks
approximate on compact sets of `ℝ`, composed with `⟪a, ·⟫`, is approximated on compact sets of
`E` by networks on `E`. If univariate networks are dense on compact sets, networks on `E` therefore
approximate every ridge function `x ↦ h ⟪a, x⟫`, and since the ridge functions are themselves
dense on compact sets, networks on `E` are dense on compact sets. This holds for every activation
`σ`, with no regularity assumption: density for networks of every input space follows from
density for networks of one variable.

## Main results

* `TauCeti.comp_inner_mem_closureOnCompacts_shallowNetFunctions`: functions approximated by
  univariate networks, composed with `⟪a, ·⟫`, are approximated by networks on `E`.
* `TauCeti.denseOnCompacts_shallowNetFunctions_of_real`: if univariate networks with activation
  `σ` are dense on compact sets, so are networks with activation `σ` on every real inner product
  space.

## References

* Allan Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8
  (1999), 143–195: Proposition 3.3, pp. 155–156.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ → ℝ}

/-- A function approximated by univariate networks uniformly on compact sets, composed with the
inner product with `a`, is approximated by networks on `E` uniformly on compact sets. -/
theorem comp_inner_mem_closureOnCompacts_shallowNetFunctions {h : ℝ → ℝ}
    (hh : h ∈ closureOnCompacts (shallowNetFunctions σ ℝ)) (a : E) :
    (fun x => h ⟪a, x⟫) ∈ closureOnCompacts (shallowNetFunctions σ E) :=
  comp_mem_closureOnCompacts (f := h) (e := fun x : E => ⟪a, x⟫) (by fun_prop)
    (fun _ hg => compInner_mem_shallowNetFunctions hg a) hh

/-- **Reduction to one variable.** If networks with activation `σ` are dense on compact sets of
the real line, then networks with activation `σ` are dense on compact sets of every real inner
product space. -/
theorem denseOnCompacts_shallowNetFunctions_of_real
    (hσ : DenseOnCompacts (shallowNetFunctions σ ℝ)) :
    DenseOnCompacts (shallowNetFunctions σ E) := by
  have h : ridgeSpan (Set.univ : Set E) ≤ (shallowNetSubmodule σ E).closureOnCompacts :=
    ridgeSpan_le_iff.mpr fun a _ _ hh => by
      rw [Submodule.mem_closureOnCompacts, coe_shallowNetSubmodule]
      exact comp_inner_mem_closureOnCompacts_shallowNetFunctions (hσ.mem_closureOnCompacts hh) a
  rw [← SetLike.coe_subset_coe, Submodule.coe_closureOnCompacts, coe_shallowNetSubmodule] at h
  exact denseOnCompacts_ridgeSpan_univ.of_approx h

end TauCeti
