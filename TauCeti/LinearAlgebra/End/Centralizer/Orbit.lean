/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Separation.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Projectivization
public import TauCeti.LinearAlgebra.End.CyclicVector
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Group.Submonoid.MulAction

/-!
# Centralizer orbits on the projective line

On a plane the centralizer has dimension four for a scalar operator and two otherwise.
In the nonscalar case, every eigenline is fixed and the other lines form a single orbit.
By `Module.End.encard_eigenlines_eq_encard_spectrum`, the complement has one point per
distinct eigenvalue in the ground field, hence at most two points.
The orbit is open in any T₁ topology on the projective line. No splitting or separability
hypothesis on the characteristic polynomial is needed.
-/

public section

open Module Submodule
open scoped LinearAlgebra.Projectivization

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T : End K V}

local notation "Z" => Subalgebra.centralizer K (singleton T)

open scoped Classical in
/-- The centralizer of a plane operator has dimension four in the scalar case
and dimension two otherwise. -/
theorem finrank_centralizer_of_finrank_eq_two (hV : finrank K V = 2) :
    finrank K Z = if ∃ a : K, T = a • 1 then 4 else 2 := by
  split_ifs with hT
  · have := Module.finite_of_finrank_eq_succ hV
    obtain ⟨a, rfl⟩ := hT
    have ht : Subalgebra.centralizer K ({a • 1} : Set (End K V)) = ⊤ :=
      (Subalgebra.centralizer_eq_top_iff_subset K).mpr
        (Set.singleton_subset_iff.mpr ((Subalgebra.center K _).smul_mem (one_mem _) a))
    rw [ht, (Subalgebra.topEquiv (R := K) (A := End K V)).toLinearEquiv.finrank_eq,
      Module.finrank_linearMap K K V V, hV]
  obtain ⟨x, hx⟩ : ∃ x, LinearIndependent K ![x, T x] := by
    by_contra! h
    obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
    exact hT ⟨a, ha⟩
  have hc := span_pow_eq_top_of_finrank_eq_two hV hx
  exact (centralizerEvalEquiv (T := T) (x := x) hc).finrank_eq.trans hV

/-- Every invertible map commuting with a nonscalar operator on a plane fixes
each of its eigenlines. -/
theorem centralizer_smul_eq_of_mem_eigenlines (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1)
    {p : ℙ K V} (hp : p ∈ T.eigenlines) (u : (Z)ˣ) : u • p = p := by
  obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
  have he := eigenspace_eq_submodule_of_le hV (hT a) ha
  rw [p.submodule_eq, span_singleton_le_iff_mem, mem_eigenspace_iff] at ha
  have hm : u • p.rep ∈ p.submodule := by
    rw [← he, mem_eigenspace_iff, TauCeti.setLike_units_smul_def, Module.End.smul_def,
      (Subalgebra.mem_centralizer_singleton_iff.mp u.val.property).apply_apply, ha, map_smul]
  rw [p.submodule_eq, mem_span_singleton] at hm
  rw [← p.mk_rep, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact hm

/-- The non-eigenlines form a single orbit under the units of the centralizer. -/
theorem orbit_eq_compl_eigenlines (hV : finrank K V = 2)
    {p : ℙ K V} (hp : p ∉ T.eigenlines) :
    MulAction.orbit (Z)ˣ p = T.eigenlinesᶜ := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩ hu
    have h := centralizer_smul_eq_of_mem_eigenlines hV (ne_smul_one_of_notMem_eigenlines hp) hu u⁻¹
    rw [inv_smul_smul] at h
    exact hp (h.symm ▸ hu)
  · intro hq
    have hc (r : ℙ K V) (hr : r ∉ T.eigenlines) :=
      span_pow_eq_top_of_finrank_eq_two hV ((notMem_eigenlines_iff r).mp hr)
    obtain ⟨u, hu, _⟩ := existsUnique_unit_smul_eq_of_span_pow_eq_top
      (T := T) (x := p.rep) (y := q.rep) (hc p hp) (hc q hq)
    refine MulAction.mem_orbit_iff.mpr ⟨u, ?_⟩
    rw [← p.mk_rep, Projectivization.smul_mk]
    simp only [hu, Projectivization.mk_rep]

/-- In any T₁ topology on the projective line, the orbit of a non-eigenline is open. -/
theorem isOpen_centralizer_orbit_of_notMem_eigenlines [TopologicalSpace (ℙ K V)] [T1Space (ℙ K V)]
    (hV : finrank K V = 2) {p : ℙ K V} (hp : p ∉ T.eigenlines) :
    IsOpen (MulAction.orbit (Z)ˣ p) := by
  rw [orbit_eq_compl_eigenlines hV hp]
  have h := encard_eigenlines_le_two hV (ne_smul_one_of_notMem_eigenlines hp)
  exact (Set.finite_of_encard_le_coe (k := 2) h).isClosed.isOpen_compl

/-- The orbit is open precisely for non-eigenlines and isolated points. -/
theorem isOpen_centralizer_orbit_iff [TopologicalSpace (ℙ K V)] [T1Space (ℙ K V)]
    (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1) (p : ℙ K V) :
    IsOpen (MulAction.orbit (Z)ˣ p) ↔ p ∉ T.eigenlines ∨ IsOpen {p} := by
  by_cases hp : p ∈ T.eigenlines
  · have h : MulAction.orbit (Z)ˣ p = {p} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact centralizer_smul_eq_of_mem_eigenlines hV hT hp u
    simp [hp, h]
  · exact iff_of_true (isOpen_centralizer_orbit_of_notMem_eigenlines hV hp) (Or.inl hp)

end Module.End
