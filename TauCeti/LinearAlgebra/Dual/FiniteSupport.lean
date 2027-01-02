/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.LinearAlgebra.LinearIndependent.Extend

/-!
# Linear forms detect finite support

A family of vectors in a vector space has finite support as soon as its image under every linear
form has finite support. The space need not be finite-dimensional, and the bound on the support may
depend on the linear form.

## Main results

* `Module.Dual.finite_support_of_forall`: if `i ↦ l (v i)` has finite support for every linear form
  `l`, then `v` has finite support.
-/

public section

open Function

namespace Module.Dual

/-- **Linear forms detect finite support.** If for every linear form `l` the function `i ↦ l (v i)`
has finite support, then the family of vectors `v` has finite support. -/
theorem finite_support_of_forall {k V ι : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
    {v : ι → V} (h : ∀ l : Dual k V, (support fun i ↦ l (v i)).Finite) : (support v).Finite := by
  -- Choose a basis `v j`, `j ∈ s`, of the span of the family, and let `f` extend the coordinates.
  obtain ⟨s, hs, hspan⟩ := TauCeti.exists_linearIndepOn_span_image_eq (K := k) v
  obtain ⟨f, hf⟩ := LinearIndependent.exists_linearMap_forall_apply_eq (v := fun j : s ↦ v j) hs
    fun j ↦ Finsupp.single j (1 : k)
  -- The sum of the coordinates is `1` on the basis, so the basis is finite.
  have : Finite s := (h (Finsupp.linearCombination k (fun _ ↦ (1 : k)) ∘ₗ f)).subset fun i hi ↦ by
    simp [hf ⟨i, hi⟩]
  -- At each `i` in the support of `v`, one of the finitely many coordinates does not vanish.
  refine (Set.finite_iUnion fun j : s ↦
    h (FunLike.evalLinearMap k (s →₀ k) j ∘ₗ f)).subset fun i hi ↦ ?_
  have hi' : v i ∈ Submodule.span k (Set.range fun j : s ↦ v j) := by
    rw [← Set.image_eq_range, hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hi'
  have hfc : f (v i) = c := by
    rw [← hc, map_finsuppSum]
    simp [hf]
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fun h0 : c = 0 ↦ hi (by simp [← hc, h0])
  exact Set.mem_iUnion.2 ⟨j, by simpa [hfc] using hj⟩

end Module.Dual
