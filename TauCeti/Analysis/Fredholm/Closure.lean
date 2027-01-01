/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open

/-!
# Limits of Fredholm operators

The Fredholm operators between two Banach spaces form an open set, which is not closed: in infinite
dimensions `0` is a limit of Fredholm operators `ε • 1`. This file gives a condition under which a
limit `T` of Fredholm operators is Fredholm: it suffices that `T ∘ S` is Fredholm for some bounded
operator `S` (`ContinuousLinearMap.IsFredholm.of_mem_closure_of_comp`). So a right parametrix of
`T`, which alone only bounds the cokernel, also gives a finite-dimensional kernel. This proves the
Fredholm property of an operator with a right parametrix without an estimate for its kernel, if the
operator is approximated by operators already known to be Fredholm.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]

/-- **A limit of Fredholm operators with a right parametrix is Fredholm.** Let `T` be in the closure
of the set of Fredholm operators, and let `S` be a bounded operator for which `T ∘ S` is Fredholm.
Then `T` is Fredholm. -/
theorem IsFredholm.of_mem_closure_of_comp {T : E →L[𝕜] F} {S : G →L[𝕜] E}
    (hT : T ∈ closure {T : E →L[𝕜] F | T.IsFredholm}) (hTS : (T ∘L S).IsFredholm) :
    T.IsFredholm := by
  -- For a Fredholm operator `T'` close to `T` the operator `T' ∘ S` is still Fredholm, so `S` is
  -- Fredholm, and so is `T`.
  have hcont : Continuous fun T' : E →L[𝕜] F ↦ T' ∘L S := by fun_prop
  obtain ⟨T', hT'S, hT'⟩ := mem_closure_iff_nhds.1 hT _
    (hcont.continuousAt.eventually hTS.eventually_nhds)
  exact ((hT'.comp_iff_right.1 hT'S).comp_iff_left).1 hTS

end ContinuousLinearMap
