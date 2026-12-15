/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Separation.Basic
public import TauCeti.LinearAlgebra.End.CyclicVector
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Group.Center
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Eigenspace.Finite

/-!
# Centralizer orbits on the projective line

On a plane the centralizer has dimension four for a scalar operator and two otherwise.
In the nonscalar case, every eigenline is fixed and the other lines form a single orbit.
Its complement has one point per distinct eigenvalue in the ground field, hence at most
two points. The orbit is open in any T₁ topology on the projective line. No splitting or
separability hypothesis on the characteristic polynomial is needed.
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

/-- The lines contained in an eigenspace of `T`. -/
def eigenlines (T : End K V) : Set (ℙ K V) := {p | ∃ a : K, p.submodule ≤ T.eigenspace a}

/-- A projective point is an eigenline if and only if its line lies in an eigenspace. -/
theorem mem_eigenlines_iff {p : ℙ K V} :
    p ∈ T.eigenlines ↔ ∃ a : K, p.submodule ≤ T.eigenspace a := by
  rw [eigenlines, Set.mem_ofPred_eq]

/-- A vector represents an eigenline precisely when it is an eigenvector. -/
@[simp]
theorem mk_mem_eigenlines_iff {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ T.eigenlines ↔ ∃ a : K, T v = a • v := by
  simp only [mem_eigenlines_iff, Projectivization.submodule_mk,
    span_singleton_le_iff_mem, mem_eigenspace_iff]

/-- A line is an eigenline if and only if its representative and its image are dependent. -/
theorem notMem_eigenlines_iff (p : ℙ K V) :
    p ∉ T.eigenlines ↔ LinearIndependent K ![p.rep, T p.rep] := by
  simp only [mem_eigenlines_iff, p.submodule_eq, span_singleton_le_iff_mem,
    mem_eigenspace_iff, LinearIndependent.pair_iff' p.rep_ne_zero, not_exists, ne_eq, eq_comm]

/-- An eigenspace of a plane operator containing a line equals that line unless the operator
is scalar multiplication by the given eigenvalue. -/
theorem eigenspace_eq_submodule_of_le (hV : finrank K V = 2) {a : K} (hT : T ≠ a • 1)
    {p : ℙ K V} (h : p.submodule ≤ T.eigenspace a) :
    T.eigenspace a = p.submodule := by
  have := Module.finite_of_finrank_eq_succ hV
  symm
  apply Submodule.eq_of_le_of_finrank_le h
  rw [p.finrank_submodule]
  apply Nat.le_of_lt_succ
  apply lt_of_lt_of_eq _ hV
  apply Submodule.finrank_lt
  intro htop
  apply hT
  ext x
  rw [LinearMap.smul_apply, one_apply_eq_self, ← mem_eigenspace_iff, htop]
  exact Submodule.mem_top

/-- For a nonscalar operator on a plane, the number of eigenlines is exactly
the number of distinct eigenvalues in the ground field. -/
theorem encard_eigenlines_eq_encard_spectrum (hV : finrank K V = 2)
    (hT : ∀ a : K, T ≠ a • 1) : T.eigenlines.encard = (spectrum K T).encard := by
  have := Module.finite_of_finrank_eq_succ hV
  have he : Projectivization.submodule '' T.eigenlines = T.eigenspace '' spectrum K T := by
    ext W
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
      refine ⟨a, ?_, eigenspace_eq_submodule_of_le hV (hT a) ha⟩
      rw [p.submodule_eq, span_singleton_le_iff_mem] at ha
      exact (hasEigenvalue_of_hasEigenvector ⟨ha, p.rep_ne_zero⟩).mem_spectrum
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
      have h : (Projectivization.mk K v hv.2).submodule ≤ T.eigenspace a :=
        (span_singleton_le_iff_mem v _).mpr hv.1
      exact ⟨_, mem_eigenlines_iff.mpr ⟨a, h⟩, (eigenspace_eq_submodule_of_le hV (hT a) h).symm⟩
  have hi : Set.InjOn T.eigenspace (spectrum K T) := by
    intro a ha b _ hab
    obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
    have hb : v ∈ T.eigenspace b := hab ▸ hv.1
    exact smul_left_injective K hv.2 (hv.apply_eq_smul.symm.trans (mem_eigenspace_iff.mp hb))
  rw [← Projectivization.submodule_injective.injOn.encard_image, he, hi.encard_image]

/-- A nonscalar operator on a plane has at most two eigenlines over the ground field. -/
theorem encard_eigenlines_le_two (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1) :
    T.eigenlines.encard ≤ 2 := by
  have := Module.finite_of_finrank_eq_succ hV
  rw [encard_eigenlines_eq_encard_spectrum hV hT, ← T.finite_spectrum.cast_ncard_eq]
  exact_mod_cast T.ncard_spectrum_le_finrank.trans_eq hV

/-- Every invertible map commuting with a nonscalar operator on a plane fixes
each of its eigenlines. -/
theorem centralizer_smul_eq_of_mem_eigenlines (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1)
    {p : ℙ K V} (hp : p ∈ T.eigenlines) (u : (Z)ˣ) : u • p = p := by
  obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
  have he := eigenspace_eq_submodule_of_le hV (hT a) ha
  rw [p.submodule_eq, span_singleton_le_iff_mem, mem_eigenspace_iff] at ha
  have hc : Commute T u.val.val :=
    Set.mem_centralizer_singleton_iff.mp u.val.property
  have hm : u • p.rep ∈ p.submodule := by
    rw [← he, mem_eigenspace_iff, Units.smul_def, Subalgebra.smul_def, Module.End.smul_def,
      hc.apply_apply, ha, map_smul]
  rw [p.submodule_eq, mem_span_singleton] at hm
  rw [← p.mk_rep, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact hm

/-- An operator with a non-eigenline cannot be scalar. -/
theorem ne_smul_one_of_notMem_eigenlines {p : ℙ K V} (hp : p ∉ T.eigenlines) :
    ∀ a : K, T ≠ a • 1 := by
  intro a ha
  refine hp (mem_eigenlines_iff.mpr ⟨a, fun x _ ↦ mem_eigenspace_iff.mpr ?_⟩)
  rw [ha, LinearMap.smul_apply, one_apply_eq_self]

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
