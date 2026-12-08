/-
Copyright (c) 2026 William Coram. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Coram, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.RingTheory.Artinian.Module

/-!
# A bounded-functional separation criterion

On a finite-dimensional vector space over a normed division ring, if the linear functionals
bounded by a function `N` separate points, then every linear map out of that space into a
seminormed module with bounded scalar multiplication (in particular, every linear functional) is
bounded by `N`. No topology on the domain, commutativity or completeness of the scalar division
ring, or norm axioms on `N` are required. This applies in particular to spectral norms over
incomplete fields, where continuity of all linear maps cannot be assumed.

The scalar-functional case is Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*, §2.3.1,
Proposition 2, and generalizes William Coram's `Module.Dual.exists_bound_of_forall_exists_ne_zero`
in `PhD/TauCeti/Code/RigidAnalyticGeometry/WeaklyStable.lean` at commit
`eefb3d91f34b27d0bc7822140fa85fecae029884` of <https://github.com/WilliamCoram/PhD>.
-/

public section

namespace LinearMap

/-- If the linear functionals bounded by `N` separate points of a finite-dimensional vector space
over a normed division ring, then every linear map out of that space into a seminormed module with
bounded scalar multiplication is bounded by `N`. The function `N` need not itself be a norm. -/
theorem exists_bound_of_forall_exists_ne_zero {K : Type*} [NormedDivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {E : Type*} [SeminormedAddCommGroup E] [Module K E] [IsBoundedSMul K E]
    (f : V →ₗ[K] E) (N : V → ℝ)
    (h : ∀ x : V, x ≠ 0 → ∃ φ : Module.Dual K V,
      (∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C * N y) ∧ φ x ≠ 0) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C * N y := by
  classical
  -- By Artinianity of `V`, finitely many `N`-bounded functionals have trivial common kernel.
  let S : Set (Module.Dual K V) := {φ | ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C * N y}
  obtain ⟨t, htS, htker⟩ : ∃ t : Finset (Module.Dual K V), ↑t ⊆ S ∧ t.inf LinearMap.ker = ⊥ := by
    obtain ⟨U, ⟨t, htS, rfl⟩, hmin⟩ :=
      wellFounded_lt.has_min
        {U : Submodule K V | ∃ t : Finset (Module.Dual K V), ↑t ⊆ S ∧ U = t.inf LinearMap.ker}
        ⟨⊤, ∅, by simp⟩
    refine ⟨t, htS, (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩
    by_contra hx0
    obtain ⟨φ, hφS, hφx⟩ := h x hx0
    refine hmin _ ⟨insert φ t, by simpa [Set.insert_subset_iff] using ⟨hφS, htS⟩, rfl⟩
      (lt_of_le_of_ne (Finset.inf_mono (Finset.subset_insert φ t)) fun heq ↦ ?_)
    have hx' : x ∈ (insert φ t).inf LinearMap.ker := heq ▸ hx
    rw [Finset.inf_insert, Submodule.mem_inf, LinearMap.mem_ker] at hx'
    exact hφx hx'.1
  -- The resulting evaluation map `V →ₗ[K] (t → K)` is injective, hence admits a linear retraction.
  let T : V →ₗ[K] (t → K) := LinearMap.pi fun φ : t ↦ φ.val
  have hkerT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_pi]
    simpa only [Finset.inf_eq_iInf, iInf_subtype] using htker
  obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective hkerT
  choose C hC using fun φ : t ↦ htS φ.property
  refine ⟨∑ φ : t, C φ * ‖f (g (Pi.single φ 1))‖, fun y ↦ ?_⟩
  have hfy : f y = ∑ φ : t, φ.val y • f (g (Pi.single φ 1)) := by
    have hy : g (T y) = y := LinearMap.congr_fun hg y
    conv_lhs => rw [← hy, pi_eq_sum_univ' (T y)]
    simp only [map_sum, map_smul, T, LinearMap.pi_apply]
  rw [hfy]
  calc ‖∑ φ : t, φ.val y • f (g (Pi.single φ 1))‖
      ≤ ∑ φ : t, ‖φ.val y • f (g (Pi.single φ 1))‖ := norm_sum_le _ _
    _ ≤ ∑ φ : t, ‖φ.val y‖ * ‖f (g (Pi.single φ 1))‖ :=
        Finset.sum_le_sum fun φ _ ↦ norm_smul_le _ _
    _ ≤ ∑ φ : t, (C φ * N y) * ‖f (g (Pi.single φ 1))‖ :=
        Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_right (hC φ y) (norm_nonneg _)
    _ = (∑ φ : t, C φ * ‖f (g (Pi.single φ 1))‖) * N y := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ ↦ mul_right_comm _ _ _

end LinearMap
