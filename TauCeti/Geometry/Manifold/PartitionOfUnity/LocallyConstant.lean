/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Smooth functions with prescribed constant germs at finitely many points

On a Hausdorff normal σ-compact finite-dimensional manifold, given finitely many points, a vector
for each of them, and a closed set containing none of the points, there is a smooth function equal
to the prescribed vector near each point and to `0` near the closed set
(`TauCeti.exists_contMDiffMap_eventually_eq_of_finite`). It is the sum over the points `q` of
`ρ_q • a q`, where `ρ_q` is a smooth function equal to `1` near `q` and to `0` near the other
points and near the closed set (`exists_contMDiffMap_zero_one_nhds_of_isClosed`).

Such functions perturb a function by a different constant near each of finitely many points, for
instance to separate the values of a function at its critical points, without changing the
function near the closed set.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace TauCeti

/-- On a Hausdorff normal σ-compact finite-dimensional manifold, for a finite set `F`, a closed
set `C` disjoint from `F` and vectors `a q`, there is a smooth function equal to `a q` near each
`q ∈ F` and to `0` near `C`. -/
theorem exists_contMDiffMap_eventually_eq_of_finite {n : ℕ∞} {F C : Set M} (hF : F.Finite)
    (hC : IsClosed C) (hCF : Disjoint C F) (a : M → V) :
    ∃ ψ : C^n⟮I, M; 𝓘(ℝ, V), V⟯, (∀ᶠ x in 𝓝ˢ C, ψ x = 0) ∧ ∀ q ∈ F, ∀ᶠ x in 𝓝 q, ψ x = a q := by
  classical
  have : Fintype F := hF.fintype
  -- For each `q ∈ F`, a smooth function equal to `1` near `q` and to `0` near `C` and near the
  -- other points of `F`.
  have hρ (p : F) : ∃ ρ : C^n⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ᶠ x in 𝓝ˢ (C ∪ (F \ {(p : M)})), ρ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ {(p : M)}, ρ x = 1) ∧ ∀ x, ρ x ∈ Icc 0 1 :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I (hC.union (hF.subset sdiff_subset).isClosed)
      isClosed_singleton (disjoint_singleton_right.2 fun h ↦ h.elim
        (fun hpC ↦ hCF.notMem_of_mem_left hpC p.property) fun hp ↦ hp.2 rfl)
  choose ρ hρ0 hρ1 _ using hρ
  refine ⟨⟨fun x ↦ ∑ p : F, ρ p x • a p,
    ContMDiff.sum fun p _ ↦ (ρ p).contMDiff.smul contMDiff_const⟩, ?_, fun q hq ↦ ?_⟩
  · filter_upwards [eventually_all.2 fun p ↦ (hρ0 p).filter_mono (nhdsSet_mono subset_union_left)]
      with x hx
    simp [hx]
  · have hρq (p : F) : ∀ᶠ x in 𝓝 q, ρ p x = if p = ⟨q, hq⟩ then 1 else 0 := by
      by_cases hpq : p = ⟨q, hq⟩
      · subst hpq
        simpa [nhdsSet_singleton] using hρ1 ⟨q, hq⟩
      · have hq' : q ∈ C ∪ (F \ {(p : M)}) :=
          Or.inr ⟨hq, fun h ↦ hpq (Subtype.ext h.symm)⟩
        filter_upwards [(hρ0 p).filter_mono (nhds_le_nhdsSet hq')] with x hx
        simp [hx, hpq]
    filter_upwards [eventually_all.2 hρq] with x hx
    simp [hx]

end TauCeti
