/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.Span.AddMonoidHom

/-!
# A root pairing with a base is crystallographic

In Mathlib a base of a root pairing expresses every root as an integral combination of the simple
roots, and every coroot as one of the simple coroots. The simple roots are linearly independent
over the ring of scalars, so a scalar multiple of a simple root which is an integral combination of
simple roots is an integral multiple of it. For a root `α` and a simple root `αⱼ` this applies to
`α - sⱼ α = ⟨α, αⱼ^∨⟩ αⱼ`, so `α` pairs integrally with the simple coroots, and therefore with every
coroot.

## Main results

* `RootPairing.Base.exists_intCast_eq_of_smul_root_mem_span_int`: a scalar multiple of a simple
  root which lies in the `ℤ`-span of the simple roots is an integral multiple.
* `RootPairing.Base.isCrystallographic`: a root pairing with a base is crystallographic.
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- If a scalar multiple `c • αᵢ` of a simple root lies in the `ℤ`-span of the simple roots, then
`c` is an integer. -/
theorem exists_intCast_eq_of_smul_root_mem_span_int {i : ι} (hi : i ∈ b.support) {c : R}
    (h : c • P.root i ∈ Submodule.span ℤ (P.root '' b.support)) : ∃ z : ℤ, c = (z : R) := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).mp h
  -- compare the coefficients at `αᵢ`
  have hsum : ∑ j ∈ b.support, ((f j : R) - if j = i then c else 0) • P.root j = 0 := by
    simp only [sub_smul, ite_smul, zero_smul, Int.cast_smul_eq_zsmul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', hi, ite_true, hf, sub_self]
  have hcoeff := linearIndepOn_iff'.mp b.linearIndepOn_root b.support _ subset_rfl hsum i hi
  rw [ite_eq_left rfl, sub_eq_zero] at hcoeff
  exact ⟨f i, hcoeff.symm⟩

include b in
/-- **A root pairing with a base is crystallographic.** -/
theorem isCrystallographic : P.IsCrystallographic where
  exists_value i j := by
    -- a root pairs integrally with the simple coroots
    have hsimple : ∀ k ∈ b.support, ∃ z : ℤ, P.root' i (P.coroot k) = (z : R) := fun k hk ↦ by
      refine b.exists_intCast_eq_of_smul_root_mem_span_int hk ?_
      have h : P.root' i (P.coroot k) • P.root k = P.root i - P.root (P.reflectionPerm k i) := by
        rw [root_reflectionPerm, reflection_apply_root, root'_coroot_eq_pairing, sub_sub_cancel]
      rw [h]
      exact sub_mem (b.root_mem_span_int i) (b.root_mem_span_int _)
    obtain ⟨z, hz⟩ := Submodule.exists_intCast_eq_of_mem_span_int
      (Set.forall_mem_image.mpr hsimple) (b.coroot_mem_span_int j)
    exact ⟨z, by rw [← root'_coroot_eq_pairing, hz, eq_intCast]⟩

end RootPairing.Base
