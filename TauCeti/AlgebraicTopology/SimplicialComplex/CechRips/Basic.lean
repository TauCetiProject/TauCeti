/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Čech and Vietoris–Rips complexes

For a family of points `x : ι → E` in a pseudometric space and a scale `r : ℝ`, the
Vietoris–Rips complex `ripsComplex x r` has as faces the nonempty finite sets of indices whose
points have pairwise distances at most `2 r`, and the (ambient) Čech complex `cechComplex x r`
those whose points lie in a common closed ball of radius `r`, with centre anywhere in `E`
(Dey–Wang, *Computational Topology for Data Analysis*, Defs 2.9 and 2.10; Edelsbrunner–Harer,
*Computational Topology*, §III.2). Both grow with `r`, and both are empty for `r < 0`.

## Main results

* `TauCeti.ripsComplex_le_ripsComplex_add`, `TauCeti.cechComplex_le_cechComplex_add`: moving every
  point by at most `δ` keeps the faces, at a scale larger by `δ`.
* `TauCeti.cechComplex_le_ripsComplex_le`: `Čech(r) ⊆ Rips(r) ⊆ Čech(2 r)` in every
  pseudometric space.
* `TauCeti.pair_mem_cechComplex_iff_of_dist_le`: given a midpoint of the two endpoints, the edge
  `{a, b}` is a Čech face at scale `r` iff `d(x a, x b) ≤ 2 r`, as it is a Rips face.
* `TauCeti.pair_mem_cechComplex_iff`: in a geodesic space, where the midpoint exists, the two
  complexes have the same edges.

The Vietoris–Rips lemma `Rips(r) ⊆ Čech(√2 r)` in a real inner product space,
`TauCeti.ripsComplex_le_cechComplex_sqrt_two`, is in the module
`TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Jung`.
-/

public section

namespace TauCeti

variable {ι E : Type*}

section PseudoMetric

variable [PseudoMetricSpace E]

/-- The Vietoris–Rips complex of a family of points: faces of diameter at most `2 r`. -/
def ripsComplex (x : ι → E) (r : ℝ) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, dist (x a) (x b) ≤ 2 * r}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, fun a ha b hb => hσ.2 a (hτσ ha) b (hτσ hb)⟩⟩

/-- The (ambient) Čech complex: faces whose closed balls of radius `r` meet. -/
def cechComplex (x : ι → E) (r : ℝ) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ z, ∀ a ∈ σ, dist (x a) z ≤ r}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.imp fun _ hz a ha => hz a (hτσ ha)⟩⟩

variable {x : ι → E} {r : ℝ} {σ : Finset ι}

/-- The faces of the Vietoris–Rips complex: the nonempty finite sets of indices whose points have
pairwise distances at most `2 r`. -/
theorem ripsComplex_faces (x : ι → E) (r : ℝ) :
    (ripsComplex x r).faces = {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, dist (x a) (x b) ≤ 2 * r} :=
  Set.ext fun _ => Iff.rfl

/-- The faces of the Čech complex: the nonempty finite sets of indices whose points lie in a
common closed ball of radius `r`. -/
theorem cechComplex_faces (x : ι → E) (r : ℝ) :
    (cechComplex x r).faces = {σ | σ.Nonempty ∧ ∃ z, ∀ a ∈ σ, dist (x a) z ≤ r} :=
  Set.ext fun _ => Iff.rfl

/-- A face of the Vietoris–Rips complex is a nonempty finite set of indices whose points have
pairwise distances at most `2 r`. -/
@[simp]
theorem mem_ripsComplex :
    σ ∈ ripsComplex x r ↔ σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, dist (x a) (x b) ≤ 2 * r :=
  Iff.rfl

/-- A face of the Čech complex is a nonempty finite set of indices whose points lie in a common
closed ball of radius `r`. -/
@[simp]
theorem mem_cechComplex : σ ∈ cechComplex x r ↔ σ.Nonempty ∧ ∃ z, ∀ a ∈ σ, dist (x a) z ≤ r :=
  Iff.rfl

/-- The Vietoris–Rips complexes grow with the scale. -/
theorem ripsComplex_mono (x : ι → E) : Monotone (ripsComplex x) := fun _ _ h _ hσ =>
  ⟨hσ.1, fun a ha b hb => (hσ.2 a ha b hb).trans (by linarith)⟩

/-- The Čech complexes grow with the scale. -/
theorem cechComplex_mono (x : ι → E) : Monotone (cechComplex x) := fun _ _ h _ hσ =>
  ⟨hσ.1, hσ.2.imp fun _ hz a ha => (hz a ha).trans h⟩

/-- If pairwise distances increase by at most `2 * δ`, every Rips face at scale `r`
remains a face at scale `r + δ`, even for families in different spaces. -/
theorem ripsComplex_le_ripsComplex_add_of_dist_le {F : Type*} [PseudoMetricSpace F]
    {y : ι → F} {δ : ℝ} (h : ∀ i j, dist (y i) (y j) ≤ dist (x i) (x j) + 2 * δ)
    (r : ℝ) : ripsComplex x r ≤ ripsComplex y (r + δ) := fun _ ⟨hσ, hr⟩ =>
  ⟨hσ, fun a ha b hb => (h a b).trans (by rw [mul_add]; exact add_le_add_left (hr a ha b hb) _)⟩

/-- Moving every point by at most `δ` keeps the faces of the Vietoris–Rips complex, at a scale
larger by `δ`. -/
theorem ripsComplex_le_ripsComplex_add {y : ι → E} {δ : ℝ} (h : ∀ i, dist (x i) (y i) ≤ δ)
    (r : ℝ) : ripsComplex x r ≤ ripsComplex y (r + δ) :=
  ripsComplex_le_ripsComplex_add_of_dist_le (fun a b => by
    linarith [dist_triangle4 (y a) (x a) (x b) (y b), h a, h b, dist_comm (x a) (y a)]) r

/-- Moving every point by at most `δ` keeps the faces of the Čech complex, at a scale larger by
`δ`. -/
theorem cechComplex_le_cechComplex_add {y : ι → E} {δ : ℝ} (h : ∀ i, dist (x i) (y i) ≤ δ)
    (r : ℝ) : cechComplex x r ≤ cechComplex y (r + δ) := fun _ ⟨hσ, z, hz⟩ =>
  ⟨hσ, z, fun a ha => by linarith [dist_triangle_left (y a) z (x a), hz a ha, h a]⟩

/-- A vertex is a face of the Vietoris–Rips complex exactly at nonnegative scales. -/
@[simp high]
theorem singleton_mem_ripsComplex {a : ι} : {a} ∈ ripsComplex x r ↔ 0 ≤ r := by
  simp

/-- A vertex is a face of the Čech complex exactly at nonnegative scales. -/
@[simp high]
theorem singleton_mem_cechComplex {a : ι} : {a} ∈ cechComplex x r ↔ 0 ≤ r :=
  ⟨fun ⟨_, z, hz⟩ => dist_nonneg.trans (hz a (Finset.mem_singleton_self a)),
    fun hr => ⟨Finset.singleton_nonempty a, x a, by simpa using hr⟩⟩

/-- At a negative scale the Vietoris–Rips complex has no faces. -/
@[simp]
theorem ripsComplex_eq_bot (hr : r < 0) : ripsComplex x r = ⊥ :=
  eq_bot_iff.2 fun _ ⟨⟨a, ha⟩, h⟩ => by linarith [h a ha a ha, dist_self (x a)]

/-- At a negative scale the Čech complex has no faces. -/
@[simp]
theorem cechComplex_eq_bot (hr : r < 0) : cechComplex x r = ⊥ :=
  eq_bot_iff.2 fun _ ⟨⟨a, ha⟩, z, hz⟩ => by linarith [hz a ha, dist_nonneg (x := x a) (y := z)]

/-- **Čech and Rips complexes interleave** in every metric space:
`Čech(r) ⊆ Rips(r) ⊆ Čech(2 r)`. -/
theorem cechComplex_le_ripsComplex_le (x : ι → E) (r : ℝ) :
    cechComplex x r ≤ ripsComplex x r ∧ ripsComplex x r ≤ cechComplex x (2 * r) := by
  refine ⟨fun σ ⟨hσ, z, hz⟩ => ⟨hσ, fun a ha b hb => ?_⟩, fun σ ⟨⟨b, hb⟩, h⟩ =>
    ⟨⟨b, hb⟩, x b, fun a ha => h a ha b hb⟩⟩
  linarith [dist_triangle_right (x a) (x b) z, hz a ha, hz b hb]

/-- An edge is a face of the Vietoris–Rips complex at scale `r` iff its length is at most
`2 r`. -/
@[simp high]
theorem pair_mem_ripsComplex_iff [DecidableEq ι] {a b : ι} :
    {a, b} ∈ ripsComplex x r ↔ dist (x a) (x b) ≤ 2 * r := by
  refine ⟨fun h => h.2 a (by simp) b (by simp), fun h => ⟨Finset.insert_nonempty _ _, ?_⟩⟩
  have hr : 0 ≤ 2 * r := dist_nonneg.trans h
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, dist_self,
    dist_comm (x b) (x a)]
  exact ⟨⟨hr, h⟩, h, hr⟩

/-- If some point `z` lies within half the length of the edge from both of its endpoints (a
midpoint, as in a geodesic space), the edge is a face of the Čech complex at scale `r` iff its
length is at most `2 r`, as for the Vietoris–Rips complex. -/
theorem pair_mem_cechComplex_iff_of_dist_le [DecidableEq ι] {a b : ι} {z : E}
    (hza : dist (x a) z ≤ dist (x a) (x b) / 2) (hzb : dist (x b) z ≤ dist (x a) (x b) / 2) :
    {a, b} ∈ cechComplex x r ↔ dist (x a) (x b) ≤ 2 * r := by
  refine ⟨fun h => pair_mem_ripsComplex_iff.1 ((cechComplex_le_ripsComplex_le x r).1 h),
    fun h => ⟨Finset.insert_nonempty _ _, z, ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor <;> linarith

/-- In a geodesic space, an edge is a face of the Čech complex at scale `r` iff its length is at
most `2 r`, as for the Vietoris–Rips complex: the midpoint of a geodesic segment joining the two
endpoints is a common centre. -/
@[simp high]
theorem pair_mem_cechComplex_iff [IsGeodesicSpace E] [DecidableEq ι] {a b : ι} :
    {a, b} ∈ cechComplex x r ↔ dist (x a) (x b) ≤ 2 * r := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (x a) (x b)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have ha := hγ.dist_apply_apply_midpoint h0 h1
  have hb := hγ.dist_apply_midpoint_apply h0 h1
  rw [hγ.source, hγ.target] at ha hb
  exact pair_mem_cechComplex_iff_of_dist_le (z := γ (midpoint ℝ 0 1)) ha.le
    (by rw [dist_comm]; exact hb.le)

end PseudoMetric

end TauCeti
