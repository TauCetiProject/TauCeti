/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite torsion layers

For a finitely generated ideal `I`, finiteness of `M[I]` implies finiteness of all
`M[I^n]`. This allows one to test the finiteness condition on a discrete coefficient
module at the first layer and then use finite duality at every layer.
-/

public section

open Submodule

namespace Ideal.FG

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- For a finitely generated ideal, finite ideal torsion implies finite torsion
by each power. The module need not itself be ideal-power torsion. -/
theorem finite_torsionBySet_pow (hI : I.FG) [Finite (torsionBySet R M I)] (n : ℕ) :
    Finite (torsionBySet R M ↑(I ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_coe, torsionBySet_univ]
    infer_instance
  | succ n ih =>
    obtain ⟨k, a, ha⟩ := fg_iff_exists_fin_generating_family.mp hI
    have haI (i : Fin k) : a i ∈ I := ha ▸ subset_span (Set.mem_range_self i)
    -- Multiplication by the generators sends the next layer into copies of this one.
    let f : torsionBySet R M ↑(I ^ (n + 1)) → Fin k → torsionBySet R M ↑(I ^ n) :=
      fun x i ↦ ⟨a i • x.val, (mem_torsionBySet_iff _ _).mpr fun b ↦ by
        rw [smul_smul]
        exact (mem_torsionBySet_iff _ _).mp x.property
          ⟨_, pow_succ I n ▸ Ideal.mul_mem_mul b.property (haI i)⟩⟩
    -- Two elements in a fiber differ by an element of the first layer.
    refine Finite.of_finite_univ (Set.Finite.of_finite_fibers f (Set.toFinite _) ?_)
    rintro _ ⟨y, -, rfl⟩
    have hk (x : ↥(Set.univ ∩ f ⁻¹' {f y})) : x.val.val - y.val ∈ torsionBySet R M I := by
      have he : torsionBySet R M I = torsionBySet R M (Set.range a) := by
        rw [← ha, ← torsionBySet_eq_torsionBySet_span]
      rw [he, mem_torsionBySet_iff]
      rintro ⟨_, i, rfl⟩
      rw [smul_sub, sub_eq_zero]
      have he : f x.val = f y := x.property.2
      exact congrArg Subtype.val (congrFun he i)
    exact Finite.of_injective (fun x ↦ (⟨_, hk x⟩ : torsionBySet R M I))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (sub_left_inj.mp (Subtype.mk.inj h)))

end Ideal.FG
