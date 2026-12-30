/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Sections with prescribed values at finitely many points

Let `V` be a real `C^n` vector bundle, `n ≤ ∞`, over a finite-dimensional Hausdorff `C^n` manifold.
The value of a global `C^n` section can be prescribed at one point
(`FiberBundle.exists_contMDiff_section_eq`). Here it is prescribed at finitely many distinct points
simultaneously (`ContMDiffSection.exists_forall_apply_eq`), by adding sections through the given
vectors whose supports avoid the other points. The manifold need not be `σ`-compact.
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold

namespace ContMDiffSection

/-- **Sections with prescribed values at finitely many points.** In a `C^n` vector bundle, `n ≤ ∞`,
global `C^n` sections take arbitrary values at finitely many distinct points. -/
theorem exists_forall_apply_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}
    [ENat.LEInfty n] [IsManifold I n M] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V I] {ι : Type*} [Finite ι]
    {x : ι → M} (hx : Injective x) (v : Π i, V (x i)) :
    ∃ s : Cₛ^n⟮I; F, V⟯, ∀ i, s (x i) = v i := by
  classical
  have := Fintype.ofFinite ι
  -- A section `s i` through `v i` whose support avoids the other points.
  choose s hs _ hsupp using fun i ↦ exists_apply_eq_isCompact_tsupport_subset (I := I) (F := F)
    (n := n) (x i) (v i) ((toFinite (x '' {i}ᶜ)).isClosed.isOpen_compl.mem_nhds
      fun ⟨_, hj, hji⟩ ↦ hj (hx hji))
  have h0 (i j : ι) (hij : i ≠ j) : s i (x j) = 0 :=
    (s i).eq_zero_of_notMem_tsupport fun h ↦ hsupp i h ⟨j, hij.symm, rfl⟩
  refine ⟨∑ i, s i, fun j ↦ ?_⟩
  rw [coe_sum, Finset.sum_apply, Finset.sum_eq_single j (fun i _ ↦ h0 i j) (by simp), hs]

end ContMDiffSection
