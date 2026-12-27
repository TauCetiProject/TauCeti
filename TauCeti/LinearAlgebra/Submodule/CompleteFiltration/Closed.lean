/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Closed submodules of complete filtered modules

For a descending filtration `F`, the closure of a submodule `K` is the intersection of
the sums `K + F n`. When this equals `K`, both the induced filtration on `K` and the
quotient filtration are complete and separated. This allows successive approximation
in the kernels and cokernels of filtered presentations.
-/

public section

namespace TauCeti.IsCompleteFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {F : ℕ → Submodule R M}
  (hF : IsCompleteFiltration F) {K : Submodule R M} (hK : (⨅ n, K ⊔ F n) = K)

include hF hK

/-- A closed submodule inherits completeness and separatedness. -/
theorem comap_subtype : IsCompleteFiltration fun n => (F n).comap K.subtype where
  antitone _ _ h := Submodule.comap_mono (hF.antitone h)
  eq_zero_of_forall_mem x hx := Subtype.ext (hF.eq_zero_of_forall_mem x.val hx)
  exists_limit x hx := by
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n => (x n).val) hx
    have h : L ∈ K := by
      rw [← hK]
      exact (Submodule.mem_iInf _).2 fun n => Submodule.mem_sup.2
        ⟨_, (x n).property, _, hL n, add_sub_cancel ..⟩
    exact ⟨⟨L, h⟩, hL⟩

/-- The quotient by a closed submodule is complete and separated for the image filtration. -/
theorem map_mkQ : IsCompleteFiltration fun n => (F n).map K.mkQ where
  antitone _ _ h := Submodule.map_mono (hF.antitone h)
  eq_zero_of_forall_mem y hy := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, ← hK]
    refine (Submodule.mem_iInf _).2 fun n => ?_
    have h := Submodule.mem_comap.2 (hy n)
    rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm] at h
  exists_limit y hy := by
    choose a ha e using fun n => Submodule.mem_map.1 (hy n)
    obtain ⟨L, hL⟩ := hF.exists_limit (fun n => ∑ i ∈ Finset.range n, a i) fun n => by
      simpa only [Finset.sum_range_succ, add_sub_cancel_left] using ha n
    refine ⟨K.mkQ L + y 0, fun n => ⟨_, hL n, ?_⟩⟩
    rw [map_sub, map_sum]
    simp only [e, Finset.sum_range_sub]
    rw [sub_sub_eq_add_sub]

end TauCeti.IsCompleteFiltration
