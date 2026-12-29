/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel.Separated
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Basic.Rel.Cover
import TauCeti.Basic.Rel.Separated

/-!
# Dynamically separated sets

Let `T` be a self-map of a uniform space, `F` a compact set with `T F ⊆ F` and `U` an entourage. A
subset of `F` whose distinct points `x`, `y` satisfy `(T^[k] x, T^[k] y) ∉ U` for some `k < n` is
finite (`Dynamics.finite_of_isSeparated_dynEntourage`). On a metric space, with
`U = {p | dist p.1 p.2 ≤ δ}`, these are the `(n, δ)`-separated subsets of `F` in the sense of Bowen.
The map `T` need not be continuous. A maximal one exists and spans `F`
(`Dynamics.exists_isSeparated_isDynCoverOf`), and likewise inside any subset of `F`
(`Dynamics.exists_isSeparated_isDynCoverOf_subset`).

Being separated for the dynamical entourage is weaker than being a dynamical net
(`Dynamics.IsDynNetIn`), whose points have pairwise disjoint Bowen balls
(`Dynamics.IsDynNetIn.isSeparated`). Conversely, points separated for `U ○ U` form a net for `U`
(`Dynamics.isDynNetIn_of_isSeparated`).
-/

public section

namespace Dynamics

open Set Uniformity
open scoped SetRel

/-- **Dynamically separated sets are finite.** Let `F` be a compact set with `T F ⊆ F` and `U` an
entourage. A subset of `F` no two points of which stay `U`-close at the times `0, …, n - 1` under
`T` is finite. No continuity of `T` is needed. -/
theorem finite_of_isSeparated_dynEntourage {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    {U : SetRel X X} {n : ℕ} {s : Set X} (hF : IsCompact F) (hT : MapsTo T F F) (hU : U ∈ 𝓤 X)
    (hsF : s ⊆ F) (hs : SetRel.IsSeparated (dynEntourage T U n) s) : s.Finite := by
  obtain ⟨V, hV, _, hVU⟩ := comp_symm_mem_uniformity_sets hU
  obtain ⟨t, ht⟩ := exists_isDynCoverOf_of_isCompact_invariant hF hT hV n
  -- Two points of `s` in the same `V`-dynamical ball are `U`-close, so they are equal.
  refine (t.finite_toSet.biUnion (t := fun c ↦ {x ∈ s | (x, c) ∈ dynEntourage T V n}) fun c _ ↦
    Set.Subsingleton.finite fun x hx y hy ↦ ?_).subset fun x hx ↦ ?_
  · by_contra hne
    exact hs hx.1 hy.1 hne <| dynEntourage_monotone T n hVU <| dynEntourage_comp_subset T V V n <|
      SetRel.prodMk_mem_comp hx.2 (SetRel.symm _ hy.2)
  · obtain ⟨c, hc, hxc⟩ := ht (hsF hx)
    exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

/-- The points of a dynamical net are separated for the dynamical entourage. -/
theorem IsDynNetIn.isSeparated {X : Type*} {T : X → X} {F : Set X} {U : SetRel X X} [U.IsRefl]
    {n : ℕ} {s : Set X} (h : IsDynNetIn T F U n s) :
    SetRel.IsSeparated (dynEntourage T U n) s := fun _ hx _ hy hne hxy ↦
  Set.disjoint_left.1 (h.2 hx hy hne) (SetRel.mem_ball.2 (SetRel.mem_inv.2 hxy))
    (SetRel.mem_ball.2 (SetRel.mem_inv.2 (SetRel.rfl _)))

/-- Points separated for the dynamical entourage of `U ○ U` have disjoint Bowen balls for `U`. -/
theorem isDynNetIn_of_isSeparated {X : Type*} {T : X → X} {F : Set X} {U : SetRel X X} [U.IsSymm]
    {n : ℕ} {s : Set X} (hsF : s ⊆ F) (h : SetRel.IsSeparated (dynEntourage T (U ○ U) n) s) :
    IsDynNetIn T F U n s :=
  ⟨hsF, fun x hx y hy hne ↦ by
    by_contra hnd
    exact h hx hy hne
      (mem_ball_dynEntourage_comp T n x y (Set.not_disjoint_iff_nonempty_inter.1 hnd))⟩

/-- **Maximal separated subsets of a subset of a compact invariant set.** Let `F` be a compact set
with `T F ⊆ F`, `A ⊆ F`, and `U` a symmetric entourage. Some finite subset of `A` is separated for
the dynamical entourage of `U` at time `n` and is also a dynamical cover of `A`. -/
theorem exists_isSeparated_isDynCoverOf_subset {X : Type*} [UniformSpace X] {T : X → X}
    {F A : Set X} {U : SetRel X X} [U.IsSymm] (hF : IsCompact F) (hT : MapsTo T F F)
    (hAF : A ⊆ F) (hU : U ∈ 𝓤 X) (n : ℕ) :
    ∃ s : Finset X, (s : Set X) ⊆ A ∧ SetRel.IsSeparated (dynEntourage T U n) s ∧
      IsDynCoverOf T A U n s := by
  have : U.IsRefl := ⟨fun _ ↦ refl_mem_uniformity hU⟩
  obtain ⟨s, -, hs⟩ :=
    (SetRel.IsSeparated.empty (R := dynEntourage T U n)).exists_le_maximal (empty_subset A)
  have hfin := finite_of_isSeparated_dynEntourage hF hT hU (hs.prop.1.trans hAF) hs.prop.2
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  exact ⟨hs.prop.1, hs.prop.2, SetRel.IsCover.of_maximal_isSeparated hs⟩

/-- **Maximal separated sets exist, are finite, and span.** Let `F` be a compact set with `T F ⊆ F`
and `U` a symmetric entourage. Some finite subset of `F` is separated for the dynamical entourage of
`U` at time `n` and is also a dynamical cover of `F`. -/
theorem exists_isSeparated_isDynCoverOf {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    {U : SetRel X X} [U.IsSymm] (hF : IsCompact F) (hT : MapsTo T F F) (hU : U ∈ 𝓤 X) (n : ℕ) :
    ∃ s : Finset X, (s : Set X) ⊆ F ∧ SetRel.IsSeparated (dynEntourage T U n) s ∧
      IsDynCoverOf T F U n s :=
  exists_isSeparated_isDynCoverOf_subset hF hT subset_rfl hU n

end Dynamics
