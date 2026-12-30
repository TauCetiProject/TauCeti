/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import TauCeti.GroupTheory.Exponent
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Exterior powers of finite modules are finite

If the module `M` is finite as a set, so is `⋀[R]^n M` for `n ≠ 0`, over any commutative ring `R`.
The ring `R` may be infinite, which is why `n = 0`, where `⋀[R]^0 M` is a copy of `R`, is excluded.

## Main results

* `exteriorPower.finite`: `⋀[R]^n M` is finite if `M` is finite and `n ≠ 0`.
-/

public section

namespace exteriorPower

/-- The exterior power `⋀[R]^n M` of a finite module is finite if `n ≠ 0`. -/
instance finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite M]
    {n : ℕ} [NeZero n] : Finite (⋀[R]^n M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  -- Scalars can be absorbed into the first factor, so the finitely many wedges generate `⋀[R]^n M`
  -- as an additive group.
  have hsmul (r : R) (x) (hx : x ∈ Set.range (ιMulti R (k + 1) (M := M))) :
      r • x ∈ Set.range (ιMulti R (k + 1) (M := M)) := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨Function.update v 0 (r • v 0), by
      rw [AlternatingMap.map_update_smul, Function.update_eq_self]⟩
  have hspan := Submodule.span_eq_addSubgroupClosure_of_smul_mem (M := ⋀[R]^(k + 1) M) hsmul
  rw [ιMulti_span, Submodule.top_toAddSubgroup] at hspan
  -- A wedge has finite order, because it is the image of its first factor under a linear map.
  have hfin : Finite (AddSubgroup.closure (Set.range (ιMulti R (k + 1) (M := M)))) := by
    refine AddSubgroup.finite_closure_of_isOfFinAddOrder (Set.finite_range _) ?_
    rintro _ ⟨v, rfl⟩
    simpa using ((ιMulti R (k + 1)).toMultilinearMap.toLinearMap v 0).toAddMonoidHom.isOfFinAddOrder
      (isOfFinAddOrder_of_finite (v 0))
  rw [← hspan] at hfin
  exact Finite.of_equiv _ AddSubgroup.topEquiv.toEquiv

end exteriorPower
