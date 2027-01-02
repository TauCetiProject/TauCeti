/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Operators whose range has a closed complement

Let `f : E → F` be a continuous linear map between Banach spaces. If the range of `f` has a closed
algebraic complement, then it is closed. Mathlib proves this for injective `f`
(`ContinuousLinearMap.closed_complemented_range_of_isCompl_of_ker_eq_bot`); the general case follows
by passing to the quotient of `E` by the kernel of `f`.

The kernel of a continuous linear map `g : F → G` is closed. So a purely algebraic splitting
`F = range f ⊕ ker g` is a topological one: both summands are closed, and the projections onto them
are bounded.

## Main results

* `ContinuousLinearMap.isClosed_range_of_isCompl`: a range with a closed complement is closed.
* `ContinuousLinearMap.isTopCompl_range_ker_of_isCompl`: if `range f` and `ker g` are
  complementary, they are topologically complementary.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **A range with a closed complement is closed**, for a continuous linear map between Banach
spaces. The map need not be injective. -/
theorem isClosed_range_of_isCompl (f : E →L[𝕜] F) {K : Submodule 𝕜 F} (h : IsCompl f.range K)
    (hK : IsClosed (K : Set F)) : IsClosed (f.range : Set F) := by
  have : IsClosed (f.ker : Set E) := f.isClosed_ker
  let g : (E ⧸ f.ker) →L[𝕜] F := f.ker.liftQL f le_rfl
  have hrange : g.range = f.range := Submodule.range_liftQ _ _ _
  rw [← hrange] at h ⊢
  exact closed_complemented_range_of_isCompl_of_ker_eq_bot (E := E ⧸ f.ker) g K h hK
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- **An algebraic splitting into a range and a kernel is topological.** Let `f : E → F` and
`g : F → G` be continuous linear maps, with `E` and `F` Banach spaces. If the range of `f` and the
kernel of `g` are complementary, then they are topologically complementary. -/
theorem isTopCompl_range_ker_of_isCompl [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [T1Space G] {f : E →L[𝕜] F} {g : F →L[𝕜] G} (h : IsCompl f.range g.ker) :
    f.range.IsTopCompl g.ker :=
  Submodule.IsCompl.isTopCompl_of_isClosed h (f.isClosed_range_of_isCompl h g.isClosed_ker)
    g.isClosed_ker

end ContinuousLinearMap
