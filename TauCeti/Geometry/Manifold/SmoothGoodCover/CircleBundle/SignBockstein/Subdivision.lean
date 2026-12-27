/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Nerve.Class
public import TauCeti.Topology.Homotopy.Path

/-!
# Actual finite path subdivisions subordinate to an open cover

The native path-subdivision theorem is applied to the given covering family. It supplies
actual consecutive subpaths, with their original endpoint parameters and cover membership.
-/

public noncomputable section

open CategoryTheory TopologicalSpace

namespace TauCeti.TopCat

variable {M : Type} [TopologicalSpace M] {ι : Type}
  (U : ι → Opens (_root_.TopCat.of M)) (hX : ⋃ i, (U i : Set M) = Set.univ)

include hX in
/-- Every actual path has a nonempty finite subdivision into the given open cover,
with chosen members containing the whole consecutive subpaths. -/
theorem exists_openCover_pathSubdivision {x y : M} (γ : Path x y) :
    ∃ (n : ℕ) (t : Fin (n + 1) → unitInterval) (a : Fin n → ι),
      0 < n ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧ Monotone t ∧
        ∀ i, Set.range (γ.subpath (t i.castSucc) (t i.succ)) ⊆ U (a i) := by
  have hc : ∀ s : unitInterval, ∃ i, γ ⁻¹' (U i : Set M) ∈ nhds s := by
    intro s
    have hs : γ s ∈ ⋃ i, (U i : Set M) := by rw [hX]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    exact ⟨i, ((U i).isOpen.preimage γ.continuous).mem_nhds hi⟩
  obtain ⟨n, t, ht₀, htₙ, hmono, hcover⟩ := γ.exists_monotone_range_subpath_subset hc
  have hn : 0 < n := by
    by_contra h
    have hzero : n = 0 := by omega
    subst n
    have heq : (0 : unitInterval) = 1 := ht₀.symm.trans htₙ
    have hreal := congrArg Subtype.val heq
    norm_num at hreal
  choose a ha using hcover
  exact ⟨n, t, a, hn, ht₀, htₙ, hmono, ha⟩

/-- An actual finite loop subdivision, including the cyclic cover indices and membership
of every original endpoint. The range of each consecutive subpath lies in its cover member. -/
structure OpenCoverLoopSubdivision {x : M} (γ : Path x x) where
  /-- The positive number of consecutive subpaths of the original loop. -/
  n : ℕ
  positive : 0 < n
  /-- The monotone subdivision points, including both endpoints. -/
  t : Fin (n + 1) → unitInterval
  initial : t 0 = 0
  final : t (Fin.last n) = 1
  monotone : Monotone t
  /-- The chosen cover members, with the final index equal to the initial one. -/
  index : Fin (n + 1) → ι
  closed : index (Fin.last n) = index 0
  subordinate : ∀ i : Fin n, Set.range (γ.subpath (t i.castSucc) (t i.succ)) ⊆ U (index i.castSucc)
  vertex : ∀ i, γ (t i) ∈ U (index i)

include hX in
/-- Every actual loop has a finite subdivision in the original open cover, closed in
the first cover member and retaining all of its actual endpoint data. -/
theorem nonempty_openCoverLoopSubdivision {x : M} (γ : Path x x) :
    Nonempty (OpenCoverLoopSubdivision U γ) := by
  obtain ⟨n, t, a, hn, ht₀, htₙ, hmono, ha⟩ := exists_openCover_pathSubdivision U hX γ
  let i₀ : Fin n := ⟨0, hn⟩
  let a' : Fin (n + 1) → ι := Fin.snoc a (a i₀)
  have h₀ : a' 0 = a i₀ := by
    change a' i₀.castSucc = a i₀
    simp only [a', Fin.snoc_castSucc]
  have hₙ : a' (Fin.last n) = a i₀ := by simp only [a', Fin.snoc_last]
  have hfirst : γ (t 0) ∈ U (a i₀) :=
    ha i₀ (Set.mem_range.mpr ⟨0, (γ.subpath (t i₀.castSucc) (t i₀.succ)).source⟩)
  refine ⟨⟨n, hn, t, ht₀, htₙ, hmono, a', hₙ.trans h₀.symm, ?_, ?_⟩⟩
  · intro i
    simpa only [a', Fin.snoc_castSucc] using ha i
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hₙ]
      have hpoint : γ (t (Fin.last n)) = γ (t 0) := by
        rw [htₙ, ht₀, γ.target, γ.source]
      rw [hpoint]
      exact hfirst
    · simp only [a', Fin.snoc_castSucc]
      exact ha j (Set.mem_range.mpr ⟨0, (γ.subpath (t j.castSucc) (t j.succ)).source⟩)

end TauCeti.TopCat
