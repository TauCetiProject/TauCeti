/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Topology.Separation.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.End.CyclicVector

/-!
# Centralizer orbits on the projective line

The centralizer of a linear endomorphism `T` identifies with the ambient module by evaluation
at any cyclic vector. Its units act simply transitively on cyclic vectors.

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

section Cyclic

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {T : End R M} {x y : M}

local notation "Z" => Subalgebra.centralizer R (singleton T)

/-- Evaluation at a cyclic vector identifies the centralizer with the module. -/
noncomputable def centralizerEvalEquiv
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) : Z ≃ₗ[R] M := by
  let e : Z →ₗ[R] M := (LinearMap.applyₗ x).comp (Z).val.toLinearMap
  have hc (f : Z) : Commute T f.val :=
    (Subalgebra.mem_centralizer_iff R).mp f.property T rfl
  refine LinearEquiv.ofBijective e ⟨?_, ?_⟩
  · intro f g h
    exact Subtype.ext (eq_of_commute_of_span_eq_top (f := fun n : ℕ ↦ T ^ n) (v := x) hx
      (hc f).pow_left (hc g).pow_left h)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hx]
    refine span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨T ^ n, (Subalgebra.mem_centralizer_iff R).mpr ?_⟩, rfl⟩
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact (Commute.self_pow T n).eq

/-- The centralizer equivalence sends a commuting endomorphism to its value at `x`. -/
@[simp]
theorem centralizerEvalEquiv_apply
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) (f : Z) :
    centralizerEvalEquiv (T := T) (x := x) hx f = f.val x :=
  (rfl)

/-- The units of the centralizer act simply transitively on cyclic vectors. -/
theorem existsUnique_unit_smul_eq_of_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤)
    (hy : span R (Set.range fun n : ℕ ↦ (T ^ n) y) = ⊤) :
    ∃! u : (Z)ˣ, u • x = y := by
  let ex := centralizerEvalEquiv (T := T) (x := x) hx
  let ey := centralizerEvalEquiv (T := T) (x := y) hy
  obtain ⟨f, hf⟩ := ex.surjective y
  obtain ⟨g, hg⟩ := ey.surjective x
  change f.val x = y at hf
  change g.val y = x at hg
  have hfg : f * g = 1 := ey.injective (show f.val (g.val y) = y by rw [hg, hf])
  have hgf : g * f = 1 := ex.injective (show g.val (f.val x) = x by rw [hf, hg])
  refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
  intro u hu
  exact Units.ext (ex.injective (hu.trans hf.symm))

/-- A centralizer orbit containing a cyclic vector consists of all cyclic vectors. -/
theorem orbit_eq_setOf_span_pow_eq_top
    (hx : span R (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤) :
    MulAction.orbit (Z)ˣ x = {z | span R (Set.range fun n : ℕ ↦ (T ^ n) z) = ⊤} := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    let e := DistribMulAction.toLinearEquiv R M u
    have hc : Commute T u.val.val :=
      (Subalgebra.mem_centralizer_iff R).mp u.val.property T rfl
    have h : (fun n : ℕ ↦ (T ^ n) (u • x)) = e.toLinearMap ∘ (fun n : ℕ ↦ (T ^ n) x) :=
      funext fun n ↦ (hc.pow_left n).apply_apply x
    change span R (Set.range fun n : ℕ ↦ (T ^ n) (u • x)) = ⊤
    rw [h, Set.range_comp, ← map_span, hx, Submodule.map_top, e.range]
  · intro hz
    exact (existsUnique_unit_smul_eq_of_span_pow_eq_top
      (T := T) (x := x) (y := z) hx hz).exists

end Cyclic

/-- A vector independent of its image generates the whole plane by iteration. -/
theorem span_pow_eq_top_of_finrank_eq_two {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {T : End K V} (hV : finrank K V = 2)
    {x : V} (hx : LinearIndependent K ![x, T x]) :
    span K (Set.range fun n : ℕ ↦ (T ^ n) x) = ⊤ := by
  have h := hx.span_eq_top_of_card_eq_finrank (by simp [hV])
  rw [Matrix.range_cons_cons_empty] at h
  rw [eq_top_iff, ← h]
  exact span_mono (Set.insert_subset (show x ∈ _ from ⟨0, by simp⟩)
    (Set.singleton_subset_iff.mpr ⟨1, by simp⟩))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T : End K V}

local notation "Z" => Subalgebra.centralizer K (singleton T)

open scoped Classical in
/-- The centralizer of a plane operator has dimension four in the scalar case
and dimension two otherwise. -/
theorem finrank_centralizer_of_finrank_eq_two (hV : finrank K V = 2) :
    finrank K Z = if ∃ a : K, T = a • 1 then 4 else 2 := by
  split_ifs with hT
  · have := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [hV]; decide)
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

/-- A vector represents an eigenline precisely when it is an eigenvector. -/
@[simp]
theorem mk_mem_eigenlines_iff {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ T.eigenlines ↔ ∃ a : K, T v = a • v := by
  simp only [eigenlines, Set.mem_ofPred_eq, Projectivization.submodule_mk,
    span_singleton_le_iff_mem, mem_eigenspace_iff]

/-- A line is an eigenline if and only if its representative and its image are dependent. -/
theorem notMem_eigenlines_iff (p : ℙ K V) :
    p ∉ T.eigenlines ↔ LinearIndependent K ![p.rep, T p.rep] := by
  simp only [eigenlines, Set.mem_ofPred_eq, p.submodule_eq, span_singleton_le_iff_mem,
    mem_eigenspace_iff, LinearIndependent.pair_iff' p.rep_ne_zero, not_exists, ne_eq, eq_comm]

private theorem eigenspace_eq_of_le (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1)
    {p : ℙ K V} {a : K} (h : p.submodule ≤ T.eigenspace a) :
    T.eigenspace a = p.submodule := by
  have := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [hV]; decide)
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h (Ne.symm hne))
  have htop : T.eigenspace a = ⊤ := by
    by_contra ht
    have := Submodule.finrank_lt ht
    rw [p.finrank_submodule] at hlt
    rw [hV] at this
    omega
  apply hT a
  ext x
  exact mem_eigenspace_iff.mp (show x ∈ T.eigenspace a by rw [htop]; trivial)

/-- For a nonscalar operator on a plane, the number of eigenlines is exactly
the number of distinct eigenvalues in the ground field. -/
theorem encard_eigenlines_eq_encard_spectrum (hV : finrank K V = 2)
    (hT : ∀ a : K, T ≠ a • 1) : T.eigenlines.encard = (spectrum K T).encard := by
  have := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [hV]; decide)
  have he : Projectivization.submodule '' T.eigenlines = T.eigenspace '' spectrum K T := by
    ext W
    constructor
    · rintro ⟨p, ⟨a, ha⟩, rfl⟩
      refine ⟨a, ?_, eigenspace_eq_of_le hV hT ha⟩
      rw [p.submodule_eq, span_singleton_le_iff_mem] at ha
      exact (hasEigenvalue_of_hasEigenvector ⟨ha, p.rep_ne_zero⟩).mem_spectrum
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
      have h : (Projectivization.mk K v hv.2).submodule ≤ T.eigenspace a :=
        (span_singleton_le_iff_mem v _).mpr hv.1
      exact ⟨_, ⟨a, h⟩, (eigenspace_eq_of_le hV hT h).symm⟩
  have hi : Set.InjOn T.eigenspace (spectrum K T) := by
    intro a ha b _ hab
    obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
    have hb : v ∈ T.eigenspace b := hab ▸ hv.1
    exact smul_left_injective K hv.2 (hv.apply_eq_smul.symm.trans (mem_eigenspace_iff.mp hb))
  rw [← Projectivization.submodule_injective.injOn.encard_image, he, hi.encard_image]

/-- A nonscalar operator on a plane has at most two eigenlines over the ground field. -/
theorem encard_eigenlines_le_two (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1) :
    T.eigenlines.encard ≤ 2 := by
  have := Module.finite_of_finrank_pos (show 0 < finrank K V by rw [hV]; decide)
  rw [encard_eigenlines_eq_encard_spectrum hV hT, ← T.finite_spectrum.cast_ncard_eq]
  exact_mod_cast T.ncard_spectrum_le_finrank.trans_eq hV

/-- Every invertible map commuting with a nonscalar operator on a plane fixes
each of its eigenlines. -/
theorem centralizer_smul_eq_of_mem_eigenlines (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1)
    {p : ℙ K V} (hp : p ∈ T.eigenlines) (u : (Z)ˣ) : u • p = p := by
  obtain ⟨a, ha⟩ := hp
  have he := eigenspace_eq_of_le hV hT ha
  rw [p.submodule_eq, span_singleton_le_iff_mem, mem_eigenspace_iff] at ha
  have hc : Commute T u.val.val :=
    (Subalgebra.mem_centralizer_iff K).mp u.val.property T rfl
  have hm : u • p.rep ∈ p.submodule := by
    rw [← he, mem_eigenspace_iff]
    change T (u.val.val p.rep) = a • u.val.val p.rep
    rw [hc.apply_apply, ha, map_smul]
  rw [p.submodule_eq, mem_span_singleton] at hm
  rw [← p.mk_rep, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  exact hm

private theorem ne_smul_one_of_notMem_eigenlines {p : ℙ K V} (hp : p ∉ T.eigenlines) :
    ∀ a : K, T ≠ a • 1 := by
  intro a ha
  refine hp ⟨a, fun x _ ↦ mem_eigenspace_iff.mpr ?_⟩
  rw [ha]
  rfl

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
    refine ⟨u, ?_⟩
    change u • p = q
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
