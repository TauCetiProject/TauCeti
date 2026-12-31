/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Exposed
public import TauCeti.Analysis.Convex.Sweep.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exposed faces of transverse sweeps

For a sweep extending in the direction `-n`, every maximizer of a functional positive on
`n` lies on the base. If the functional vanishes on `n`, its maximizers form the sweep of
its base maximizers. A transverse sweep admits a height constant on the base, so any
exposed base subset occurs in both ways.

The exposed facets of a nonempty transverse sweep are the base itself and the sweeps of the
exposed facets of the base. The equivalence `Set.sweepFacetsEquiv` indexes each facet exactly
once, as needed when summing boundary contributions. The base can be unbounded and can have
lineality.

## Attribution

Adapted from `Mei/Geometry/Convex/Sweep/Face.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Module

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] (l : StrongDual 𝕜 V) (P : Set V) {n : V}

/-- If the functional is positive on the sweeping vector, its sweep maximizers
are exactly its base maximizers. -/
theorem toExposed_sweep_of_pos (hn : 0 < l n) :
    l.toExposed (Set.sweep 𝕜 P n) = l.toExposed P := by
  ext y
  constructor
  · rintro ⟨hy, hmax⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := Set.mem_sweep_iff_exists.mp hy
    have hle := hmax x (Set.subset_sweep P n hx)
    rw [map_sub, map_smul, smul_eq_mul, le_sub_self_iff] at hle
    have : t = 0 := (nonpos_of_mul_nonpos_left hle hn).antisymm ht
    subst t
    simp only [zero_smul, sub_zero] at hmax ⊢
    exact ⟨hx, fun z hz => hmax z (Set.subset_sweep P n hz)⟩
  · rintro ⟨hy, hmax⟩
    refine ⟨Set.subset_sweep P n hy, ?_⟩
    intro z hz
    obtain ⟨x, hx, t, ht, rfl⟩ := Set.mem_sweep_iff_exists.mp hz
    rw [map_sub, map_smul, smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg ht hn.le)).trans (hmax x hx)

omit [IsStrictOrderedRing 𝕜] in
/-- A functional vanishing on the sweeping vector has the swept base maximizers
as its sweep maximizers. -/
theorem toExposed_sweep_of_eq_zero (hn : l n = 0) :
    l.toExposed (Set.sweep 𝕜 P n) = Set.sweep 𝕜 (l.toExposed P) n := by
  have hval (x : V) (t : 𝕜) : l (x - t • n) = l x := by simp [hn]
  ext y
  constructor
  · rintro ⟨hy, hmax⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := Set.mem_sweep_iff_exists.mp hy
    refine Set.mem_sweep_iff_exists.mpr ⟨x, ⟨hx, fun z hz => ?_⟩, t, ht, rfl⟩
    simpa only [hval] using hmax z (Set.subset_sweep P n hz)
  · intro hy
    obtain ⟨x, ⟨hx, hmax⟩, t, ht, rfl⟩ := Set.mem_sweep_iff_exists.mp hy
    refine ⟨Set.mem_sweep_iff_exists.mpr ⟨x, hx, t, ht, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨w, hw, s, _, rfl⟩ := Set.mem_sweep_iff_exists.mp hz
    simpa only [hval] using hmax w hw

/-- A functional negative on the sweeping vector has no maximizers on the sweep. -/
theorem toExposed_sweep_of_neg (hn : l n < 0) :
    l.toExposed (Set.sweep 𝕜 P n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hy, hmax⟩
  have hle := hmax (y - (1 : 𝕜) • n) (Set.sub_smul_mem_sweep hy zero_le_one)
  exact (not_le_of_gt (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hn)))
    (by simpa only [one_smul, map_sub] using hle)

end ContinuousLinearMap

namespace IsExposed

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {P G : Set V} {n : V}

/-- Every nonempty exposed face of a sweep is an exposed face of the base or the sweep of one. -/
theorem exists_eq_base_or_sweep (hG : IsExposed 𝕜 (Set.sweep 𝕜 P n) G) (hne : G.Nonempty) :
    ∃ F, F.Nonempty ∧ IsExposed 𝕜 P F ∧ (G = F ∨ G = Set.sweep 𝕜 F n) := by
  have hmax : ∃ l : StrongDual 𝕜 V, G = l.toExposed (Set.sweep 𝕜 P n) := hG hne
  obtain ⟨l, rfl⟩ := hmax
  rcases lt_trichotomy (l n) 0 with hn | hn | hn
  · simp [l.toExposed_sweep_of_neg P hn] at hne
  · have he := l.toExposed_sweep_of_eq_zero P hn
    obtain ⟨y, hy⟩ := he ▸ hne
    obtain ⟨x, hx, _, _, _⟩ := Set.mem_sweep_iff_exists.mp hy
    exact ⟨_, ⟨x, hx⟩, ContinuousLinearMap.toExposed.isExposed, Or.inr he⟩
  · have he := l.toExposed_sweep_of_pos P hn
    exact ⟨_, he ▸ hne, ContinuousLinearMap.toExposed.isExposed, Or.inl he⟩

end IsExposed

namespace IsExposed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P F : Set V} {n : V}

/-- Prescribe the value of an exposing functional on a transverse direction while
preserving its maximizers on the base. -/
theorem exists_eq_toExposed_of_transverse (hF : IsExposed ℝ P F) (hne : F.Nonempty)
    (hn : n ∉ vectorSpan ℝ P) (a : ℝ) :
    ∃ g : StrongDual ℝ V, g n = a ∧ F = g.toExposed P := by
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨f, c, hfn, hf⟩ := Set.exists_sweep_height hn
  let height : StrongDual ℝ V := LinearMap.toContinuousLinearMap f
  refine ⟨l - (l n - a) • height, ?_, ?_⟩
  · simp [height, hfn]
  · exact (l.toExposed_sub_smul_of_eq height P (l n - a) hf).symm

/-- An exposed face of a transverse base is exposed as a subset of the entire sweep. -/
theorem in_sweep_of_transverse (hF : IsExposed ℝ P F) (hn : n ∉ vectorSpan ℝ P) :
    IsExposed ℝ (Set.sweep ℝ P n) F := by
  intro hne
  obtain ⟨g, hgn, rfl⟩ := hF.exists_eq_toExposed_of_transverse hne hn 1
  exact ⟨g, (g.toExposed_sweep_of_pos P (by simp [hgn])).symm⟩

/-- Sweeping an exposed face in a direction transverse to its base preserves exposure. -/
theorem sweep_of_transverse (hF : IsExposed ℝ P F) (hn : n ∉ vectorSpan ℝ P) :
    IsExposed ℝ (Set.sweep ℝ P n) (Set.sweep ℝ F n) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, _, _, _⟩ := Set.mem_sweep_iff_exists.mp hy
  obtain ⟨g, hgn, rfl⟩ := hF.exists_eq_toExposed_of_transverse ⟨x, hx⟩ hn 0
  exact ⟨g, (g.toExposed_sweep_of_eq_zero P hgn).symm⟩

end IsExposed

namespace Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P G : Set V} {n : V}

/-- The nonempty exposed faces of a transverse sweep are precisely the exposed base
faces and their sweeps. -/
theorem isExposed_sweep_iff (hn : n ∉ vectorSpan ℝ P) (hG : G.Nonempty) :
    IsExposed ℝ (sweep ℝ P n) G ↔
      ∃ F, F.Nonempty ∧ IsExposed ℝ P F ∧ (G = F ∨ G = sweep ℝ F n) := by
  refine ⟨fun h => h.exists_eq_base_or_sweep hG, ?_⟩
  rintro ⟨F, _, hF, rfl | rfl⟩
  · exact hF.in_sweep_of_transverse hn
  · exact hF.sweep_of_transverse hn

/-- The exposed facets of a transverse sweep are the base and the sweeps of its exposed facets.
Codimension is relative to each ambient set's affine span. For an empty base there are no nonempty
facets on either side. -/
theorem isExposed_sweep_codimension_one_iff (hn : n ∉ vectorSpan ℝ P) (hG : G.Nonempty) :
    (IsExposed ℝ (sweep ℝ P n) G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ (sweep ℝ P n))) ↔
    G = P ∨ ∃ F, F.Nonempty ∧ IsExposed ℝ P F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P) ∧ G = sweep ℝ F n := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · refine iff_of_false (fun h => ?_) ?_
    · simpa using hG.mono h.1.subset
    · rintro (rfl | ⟨F, hFne, hF, -⟩)
      · exact not_nonempty_empty hG
      · exact not_nonempty_empty (hFne.mono hF.subset)
  have hdimP := finrank_vectorSpan_sweep hP hn
  have hdimF {F : Set V} (hne : F.Nonempty) (hF : IsExposed ℝ P F) :=
    finrank_vectorSpan_sweep hne (fun hm => hn (vectorSpan_mono ℝ hF.subset hm))
  constructor
  · rintro ⟨hex, hdim⟩
    obtain ⟨F, hFne, hF, rfl | rfl⟩ := hex.exists_eq_base_or_sweep hG
    · exact Or.inl (hF.eq_of_finrank_vectorSpan_eq hFne (Nat.add_right_cancel (hdim.trans hdimP)))
    · rw [hdimF hFne hF, hdimP] at hdim
      exact Or.inr ⟨F, hFne, hF, Nat.add_right_cancel hdim, rfl⟩
  · rintro (rfl | ⟨F, hFne, hF, hdim, rfl⟩)
    · exact ⟨(IsExposed.refl _).in_sweep_of_transverse hn, hdimP.symm⟩
    · exact ⟨hF.sweep_of_transverse hn, by rw [hdimF hFne hF, hdimP, hdim]⟩

/-- Index the sweep facets by the base itself (the left summand) and one side facet
for each exposed facet of the base (the right summand). -/
noncomputable def sweepFacetsEquiv (P : Set V) (n : V) (hP : P.Nonempty)
    (hn : n ∉ vectorSpan ℝ P) :
    Unit ⊕ {F : Set V // F.Nonempty ∧ IsExposed ℝ P F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P)} ≃
    {G : Set V // G.Nonempty ∧ IsExposed ℝ (sweep ℝ P n) G ∧
      finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ (sweep ℝ P n))} := by
  refine Equiv.ofBijective (Sum.elim
    (fun _ => ⟨P, hP, (isExposed_sweep_codimension_one_iff hn hP).2 (Or.inl rfl)⟩)
    (fun F => ⟨sweep ℝ (F : Set V) n, F.property.1.sweep n,
      (isExposed_sweep_codimension_one_iff hn (F.property.1.sweep n)).2
        (Or.inr ⟨F, F.property.1, F.property.2.1, F.property.2.2, rfl⟩)⟩)) ⟨?_, ?_⟩
  · apply Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim _ _)
    · intro F G he
      apply Subtype.ext
      exact (sweep_eq_sweep_iff_of_subset hn F.property.2.1.subset G.property.2.1.subset).mp
        (congrArg Subtype.val he)
    · intro _ F he
      have he' : P = sweep ℝ (F : Set V) n := congrArg Subtype.val he
      apply hn
      rw [he', vectorSpan_sweep F.property.1]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self n)
  · intro G
    rcases (isExposed_sweep_codimension_one_iff hn G.property.1).mp G.property.2 with
      he | ⟨F, hFne, hF, hdim, he⟩
    · exact ⟨Sum.inl (), Subtype.ext he.symm⟩
    · exact ⟨Sum.inr ⟨F, hFne, hF, hdim⟩, Subtype.ext he.symm⟩

/-- The left index of the facet equivalence gives the base of the sweep. -/
@[simp]
theorem coe_sweepFacetsEquiv_inl (hP : P.Nonempty) (hn : n ∉ vectorSpan ℝ P) :
    (sweepFacetsEquiv P n hP hn (Sum.inl ()) : Set V) = P := (rfl)

/-- The right indices of the facet equivalence give the swept side facets. -/
@[simp]
theorem coe_sweepFacetsEquiv_inr (hP : P.Nonempty) (hn : n ∉ vectorSpan ℝ P)
    (F : {F : Set V // F.Nonempty ∧ IsExposed ℝ P F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ P)}) :
    (sweepFacetsEquiv P n hP hn (Sum.inr F) : Set V) = sweep ℝ (F : Set V) n := (rfl)

end Set
