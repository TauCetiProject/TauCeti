/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Normed.Module.Predual.Basic
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.UrysohnsLemma

/-!
# Spaces of continuous functions with a predual

Let `K` be a compact Hausdorff space and `𝕜` be `ℝ` or `ℂ`. If `C(K, 𝕜)` is isometrically
isomorphic to the dual of a Banach space, then `K` is extremally disconnected: the closure of every
open set is open (`Submodule.IsPredual.extremallyDisconnected`). In particular `C([0, 1], 𝕜)` has
no predual (`TauCeti.not_exists_isPredual_continuousMap_unitInterval`).

With a predual, closed balls are weak-* compact. For `U` open let `V` be the complement of the
closure of `U`. The functions with real part at least `f` for every `f : K → [0, 1]` supported in
`U`, and at most `1 - h` for every `h : K → [0, 1]` supported in `V`, contain an intersection of
closed balls of radius `1` with the finite intersection property. A common point has real part at
least `1` on `U` and at most `0` on `V`, so it separates the closure of `U` from `V`.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971.
-/

public section

noncomputable section

open Metric Set

variable {K : Type*} [TopologicalSpace K] {𝕜 : Type*} [RCLike 𝕜]

/-- The continuous functions `K → [0, 1]` that vanish outside `U`. -/
private def bumps (U : Set K) : Set C(K, ℝ) := {f | (∀ x, f x ∈ Icc 0 1) ∧ ∀ x ∉ U, f x = 0}

private theorem exists_mem_bumps_eq_one [CompactSpace K] [T2Space K] {U : Set K} (hU : IsOpen U)
    {x : K} (hx : x ∈ U) : ∃ f : bumps U, f.val x = 1 := by
  obtain ⟨f, h₀, h₁, hf⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_singleton_right.2 fun h ↦ h hx)
  exact ⟨⟨f, hf, fun y hy ↦ h₀ hy⟩, h₁ rfl⟩

/-- Finitely many functions supported in `U` lie below another one. -/
private theorem exists_forall_mem_le {U : Set K} (s : Finset (bumps U)) :
    ∃ g : bumps U, ∀ f ∈ s, f.val ≤ g.val := by
  have : Nonempty (bumps U) := ⟨⟨0, fun _ ↦ by simp, fun _ _ ↦ rfl⟩⟩
  refine Directed.finset_le (r := (· ≤ ·)) (f := Subtype.val) (fun f g ↦ ?_) s
  refine ⟨⟨f.val ⊔ g.val, fun x ↦ ?_, fun x hx ↦ ?_⟩, le_sup_left, le_sup_right⟩
  · exact ⟨le_sup_of_le_left (f.property.1 x).1, sup_le (f.property.1 x).2 (g.property.1 x).2⟩
  · simp [f.property.2 x hx, g.property.2 x hx]

variable (𝕜) in
/-- A real function as a function with values in `𝕜`. -/
private def toField (f : C(K, ℝ)) : C(K, 𝕜) := ⟨fun x ↦ (f x : 𝕜), by fun_prop⟩

private theorem toField_apply (f : C(K, ℝ)) (x : K) : toField 𝕜 f x = (f x : 𝕜) := rfl

variable (𝕜) in
/-- The centres of the balls: `f + 1` for `f` supported in `U`, and `-h` for `h` supported in
`V`. -/
private def centre (U V : Set K) : bumps U ⊕ bumps V → C(K, 𝕜) :=
  Sum.elim (fun f ↦ toField 𝕜 (f.val + 1)) fun h ↦ toField 𝕜 (-h.val)

private theorem toField_mem_closedBall [CompactSpace K] {f g : C(K, ℝ)} :
    toField 𝕜 f ∈ closedBall (toField 𝕜 g) 1 ↔ ∀ x, |f x - g x| ≤ 1 := by
  rw [mem_closedBall, ContinuousMap.dist_le zero_le_one]
  refine forall_congr' fun x ↦ ?_
  rw [dist_eq_norm, toField_apply, toField_apply, ← RCLike.ofReal_sub,
    RCLike.norm_ofReal]

private theorem abs_re_sub_le [CompactSpace K] {f : C(K, 𝕜)} {g : C(K, ℝ)}
    (h : f ∈ closedBall (toField 𝕜 g) 1) (x : K) : |RCLike.re (f x) - g x| ≤ 1 := by
  have h₁ := (ContinuousMap.dist_le zero_le_one).1 (mem_closedBall.1 h) x
  rw [dist_eq_norm] at h₁
  simpa [toField_apply] using (RCLike.abs_re_le_norm _).trans h₁

/-- Finitely many of the balls have a common point: a function supported in `U` that lies above the
finitely many given ones. -/
private theorem nonempty_iInter_closedBall_centre [CompactSpace K] {U V : Set K}
    (hUV : Disjoint U V) (s : Finset (bumps U ⊕ bumps V)) :
    (⋂ i ∈ s, closedBall (centre 𝕜 U V i) 1).Nonempty := by
  obtain ⟨g, hg⟩ := exists_forall_mem_le s.toLeft
  refine ⟨toField 𝕜 g.val, mem_iInter₂.2 ?_⟩
  rintro (f | h) hi
  · refine toField_mem_closedBall.2 fun x ↦ ?_
    have h₁ : f.val x ≤ g.val x := hg f (Finset.mem_toLeft.2 hi) x
    have h₂ := (g.property.1 x).2
    have h₃ := (f.property.1 x).1
    rw [add_apply, one_apply, abs_le]
    constructor <;> linarith
  · refine toField_mem_closedBall.2 fun x ↦ ?_
    have h₁ := g.property.1 x
    have h₂ := h.property.1 x
    rw [neg_apply, abs_le]
    by_cases hx : x ∈ U
    · rw [h.property.2 x (disjoint_left.1 hUV hx)]
      constructor <;> linarith [h₁.1, h₁.2]
    · rw [g.property.2 x hx]
      constructor <;> linarith [h₂.1, h₂.2]

variable [CompactSpace K] [T2Space K]

/-- **If `C(K, 𝕜)` has a predual, then the compact Hausdorff space `K` is extremally
disconnected.** -/
theorem Submodule.IsPredual.extremallyDisconnected {P : Submodule 𝕜 (StrongDual 𝕜 C(K, 𝕜))}
    (hP : P.IsPredual) : ExtremallyDisconnected K where
  open_closure U hU := by
    have hV : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨f, hf⟩ := hP.nonempty_iInter_closedBall (centre 𝕜 U (closure U)ᶜ) (fun _ ↦ 1)
      (nonempty_iInter_closedBall_centre (disjoint_compl_right.mono_left subset_closure))
    have hre : Continuous fun x ↦ RCLike.re (f x) := by fun_prop
    have h₁ : ∀ x ∈ closure U, 1 ≤ RCLike.re (f x) := by
      refine fun x hx ↦ closure_minimal (fun y hy ↦ ?_) (isClosed_le continuous_const hre) hx
      obtain ⟨g, hg⟩ := exists_mem_bumps_eq_one hU hy
      have h := abs_le.1 (abs_re_sub_le (mem_iInter.1 hf (.inl g)) y)
      rw [add_apply, one_apply, hg] at h
      exact (by linarith [h.1] : 1 ≤ RCLike.re (f y))
    have h₀ : ∀ x ∉ closure U, RCLike.re (f x) ≤ 0 := by
      intro x hx
      obtain ⟨g, hg⟩ := exists_mem_bumps_eq_one hV hx
      have h := abs_le.1 (abs_re_sub_le (mem_iInter.1 hf (.inr g)) x)
      rw [neg_apply, hg] at h
      linarith [h.2]
    have : closure U = {x | 0 < RCLike.re (f x)} := Set.ext fun x ↦
      ⟨fun hx ↦ zero_lt_one.trans_le (h₁ x hx), fun hx ↦ by_contra fun h ↦ (h₀ x h).not_gt hx⟩
    exact this ▸ isOpen_lt continuous_const hre

namespace TauCeti

/-- If `K` is a connected compact Hausdorff space with more than one point, then `C(K, 𝕜)` has no
predual. -/
theorem not_exists_isPredual_continuousMap [PreconnectedSpace K] [Nontrivial K] :
    ¬ ∃ P : Submodule 𝕜 (StrongDual 𝕜 C(K, 𝕜)), P.IsPredual := by
  rintro ⟨P, hP⟩
  have := hP.extremallyDisconnected
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  exact hxy (isPreconnected_univ.subsingleton (mem_univ x) (mem_univ y))

/-- **The space of continuous functions on `[0, 1]` has no predual.** -/
theorem not_exists_isPredual_continuousMap_unitInterval :
    ¬ ∃ P : Submodule 𝕜 (StrongDual 𝕜 C(unitInterval, 𝕜)), P.IsPredual :=
  not_exists_isPredual_continuousMap

end TauCeti
