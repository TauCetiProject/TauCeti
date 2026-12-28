/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers of finite modules are finite

If the module `M` is finite as a set, so is `⋀[R]^n M` for `n ≠ 0`, over any commutative ring `R`.
The ring `R` may be infinite, which is why `n = 0`, where `⋀[R]^0 M` is a copy of `R`, is excluded.

## Main results

* `exteriorPower.finite_of_finite`: `⋀[R]^n M` is finite if `M` is finite and `n ≠ 0`.
-/

public section

namespace exteriorPower

/-- The exterior power `⋀[R]^n M` of a finite module is finite if `n ≠ 0`. -/
theorem finite_of_finite {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite M]
    {n : ℕ} (hn : n ≠ 0) : Finite (⋀[R]^n M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  -- Scalars can be absorbed into the first factor, so the wedges already span over `ℤ`.
  have hspan : Submodule.span ℤ (Set.range (ιMulti R (k + 1) (M := M))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x ↦ ?_
    induction mem_span_ιMulti x using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul_mem r x hx =>
      obtain ⟨v, rfl⟩ := hx
      refine Submodule.subset_span ⟨Function.update v 0 (r • v 0), ?_⟩
      rw [AlternatingMap.map_update_smul, Function.update_eq_self]
  have : Module.Finite ℤ (⋀[R]^(k + 1) M) := ⟨⟨(Set.finite_range _).toFinset, by simpa using hspan⟩⟩
  -- The order of `M` kills the exterior power, since it kills the first factor of every wedge.
  have hcard : (Nat.card M : R) • (LinearMap.id : ⋀[R]^(k + 1) M →ₗ[R] _) = 0 := by
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    have h0 : (Nat.card M : R) • v 0 = 0 := by rw [Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
    have h := (ιMulti R (k + 1)).map_update_smul v 0 (Nat.card M : R) (v 0)
    rw [h0, AlternatingMap.map_update_zero, Function.update_eq_self] at h
    simpa using h.symm
  refine Module.finite_of_fg_torsion _ fun x ↦
    ⟨⟨Nat.card M, mem_nonZeroDivisors_of_ne_zero (mod_cast Nat.card_pos.ne')⟩, ?_⟩
  have := LinearMap.congr_fun hcard x
  simpa [Submonoid.smul_def, Nat.cast_smul_eq_nsmul] using this

end exteriorPower
