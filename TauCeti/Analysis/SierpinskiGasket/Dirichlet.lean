/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.OscillationDecay
public import TauCeti.Analysis.SierpinskiGasket.Renormalisation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.UnionLift
import TauCeti.Analysis.SierpinskiGasket.Holder
import TauCeti.Analysis.SierpinskiGasket.LevelForm
import TauCeti.Topology.UniformSpace.Extension

/-!
# The harmonic Dirichlet problem on the Sierpiński gasket

Harmonicity off the corners at a single level is equivalent to equality of that
level's energy with the boundary energy. Thus finite Dirichlet solutions restrict to
one another. Gluing them and extending by continuity gives the harmonic function
with prescribed boundary values, unique on the gasket.

* `isHarmonic_iff` and `isHarmonic_iff_followsRule` characterize harmonicity by
  constant energy and by the midpoint rule.
* `exists_isHarmonic` supplies the existence counterpart of `IsHarmonic.eqOn_of_isAttractor`.
* `abs_sub_le_of_isHarmonic` and `exists_abs_sub_le_of_isHarmonic` give cell oscillation
  decay and the Euclidean Hölder estimate with exponent `log (5/3) / log 2`.
* `IsHarmonic.le_log_div_log_of_single` shows that no larger exponent works for unit data.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets* (1993),
  Lemma 4.5, Theorem 4.7 and Corollary 6.14.
* R. S. Strichartz, *Analysis on fractals* (1999), pp. 1200–1201.
-/

public section

open Set Finset

namespace TauCeti.SierpinskiGasket

variable {f : Plane → ℝ} {K : Set Plane}

/-- The energy stays unchanged in a refinement exactly when the function is harmonic
at every new vertex. -/
theorem energy_succ_eq_iff_harmonicAt {m : ℕ} :
    energy (m + 1) f = energy m f ↔
      ∀ x : ↥(vertices (m + 1)), x.val ∉ vertices m →
        (levelNetwork (m + 1)).HarmonicAt (fun y ↦ f y) x := by
  constructor
  · rintro he ⟨x, hx⟩ h
    exact harmonicAt_levelNetwork_succ_of_rule_of_notMem ((energy_succ_eq_iff m f).mp he) hx h
  intro h
  refine le_antisymm ?_ (energy_le_energy_succ m f)
  calc
    energy (m + 1) f ≤ energy (m + 1) (ruleExtension m f) := by
      rw [energy_def, energy_def]
      exact (levelNetwork (m + 1)).dirichletEnergy_le_of_harmonicAt
        (B := {x | x.val ∈ vertices m}) h fun _ hx ↦ eqOn_ruleExtension m f hx
    _ = energy m f := energy_succ_ruleExtension m f

/-- On a single level, the solutions of the harmonic Dirichlet problem with boundary
the three corners are exactly the functions attaining the boundary energy. -/
theorem harmonicAt_levelNetwork_iff_energy_eq (m : ℕ) (f : Plane → ℝ) :
    (∀ x : ↥(vertices m), x.val ∉ vertices 0 →
      (levelNetwork m).HarmonicAt (fun y ↦ f y) x) ↔ energy m f = energy 0 f := by
  classical
  induction m with
  | zero => exact iff_of_true (fun x hx ↦ (hx x.property).elim) rfl
  | succ m ih =>
    constructor
    · intro h
      have he : energy (m + 1) f = energy m f :=
        energy_succ_eq_iff_harmonicAt.mpr fun x hx ↦
          h x (fun h₀ ↦ hx (monotone_vertices (Nat.zero_le m) h₀))
      refine he.trans (ih.mp ?_)
      rintro ⟨x, hx⟩ h₀
      rw [ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero,
        ← levelNetwork_laplacian_mulVec_succ_of_rule_of_mem ((energy_succ_eq_iff m f).mp he) hx]
      exact ((levelNetwork _).harmonicAt_iff_laplacian_mulVec_apply_eq_zero).mp (h _ h₀)
    · rintro he ⟨x, hx⟩ h₀
      have hm := (monotone_energy f).eq_of_ge_of_le he.symm (Nat.zero_le m) (Nat.le_succ m)
      have hs := he.trans hm.symm
      by_cases h : x ∈ vertices m
      · exact harmonicAt_levelNetwork_succ_of_rule ((energy_succ_eq_iff m f).mp hs) h
          (ih.mpr hm ⟨x, h⟩ h₀)
      · exact energy_succ_eq_iff_harmonicAt.mp hs ⟨x, hx⟩ h

/-- A function is harmonic precisely when its renormalised energy stays constant. -/
theorem isHarmonic_iff (f : Plane → ℝ) : IsHarmonic f ↔ ∀ m, energy m f = energy 0 f := by
  rw [isHarmonic_def]
  exact forall_congr' fun m ↦ harmonicAt_levelNetwork_iff_energy_eq m f

/-- Harmonicity on all level graphs is equivalent to the midpoint rule on all cells. -/
theorem isHarmonic_iff_followsRule : IsHarmonic f ↔ FollowsRule f := by
  rw [isHarmonic_iff, followsRule_iff]
  constructor
  · intro h w i
    have hr := (energy_succ_eq_iff w.length f).mp
      ((h _).trans (h _).symm) w.get i
    simpa only [List.ofFn_get] using hr
  · intro h m
    induction m with
    | zero => rfl
    | succ m ih => exact ((energy_succ_eq_iff m f).mpr fun w ↦ h (List.ofFn w)).trans ih

/-- Pulling a harmonic function back from any cell gives a harmonic function. -/
theorem IsHarmonic.comp_wordMap (hf : IsHarmonic f) (w : List (Fin 3)) :
    IsHarmonic (f ∘ sierpinskiIFS.wordMap w) :=
  isHarmonic_iff_followsRule.mpr ((isHarmonic_iff_followsRule.mp hf).comp_wordMap w)

/-- Prescribed boundary data have a harmonic extension to the vertices. -/
theorem exists_isHarmonic_eqOn (b : Plane → ℝ) :
    ∃ f : Plane → ℝ, IsHarmonic f ∧ EqOn f b (vertices 0) := by
  classical
  have hsol (m : ℕ) : ∃! u : ↥(vertices m) → ℝ,
      (∀ x, x.val ∈ vertices 0 → u x = b x) ∧
      ∀ x, x.val ∉ vertices 0 → (levelNetwork m).HarmonicAt u x := by
    simp only [ElectricalNetwork.harmonicAt_iff_laplacian_mulVec_apply_eq_zero]
    exact existsUnique_levelNetwork_laplacian_mulVec_eq m (fun x ↦ b x) 0
  choose u hu using fun m ↦ (hsol m).exists
  -- The finer solution has boundary energy at every coarser level.
  have restrict (m n : ℕ) (hmn : m ≤ n) :
      u m = fun x ↦ u n ⟨x.val, monotone_vertices hmn x.property⟩ := by
    obtain ⟨g, hg⟩ := Subtype.val_injective.surjective_comp_right (u n)
    have hn := (hu n).2
    rw [← hg] at hn
    have he := (harmonicAt_levelNetwork_iff_energy_eq n g).mp hn
    refine (hsol m).unique (hu m) ⟨fun x hx ↦ (hu n).1 _ hx, ?_⟩
    rw [← hg]
    exact (harmonicAt_levelNetwork_iff_energy_eq m g).mpr
      ((monotone_energy g).eq_of_ge_of_le he.symm (Nat.zero_le m) hmn)
  have agree (m n : ℕ) (x : Plane) (hm : x ∈ vertices m) (hn : x ∈ vertices n) :
      u m ⟨x, hm⟩ = u n ⟨x, hn⟩ := by
    rcases le_total m n with h | h
    · exact congrFun (restrict m n h) ⟨x, hm⟩
    · exact (congrFun (restrict n m h) ⟨x, hn⟩).symm
  let S : ℕ → Set Plane := fun m ↦ vertices m
  have cover : vertexSet ⊆ ⋃ m, S m := fun _ hx ↦ mem_iUnion.mpr (mem_vertexSet.mp hx)
  obtain ⟨g, hg⟩ := Subtype.val_injective.surjective_comp_right
    (iUnionLift S u agree vertexSet cover)
  have level (m : ℕ) : (fun x : ↥(vertices m) ↦ g x) = u m := by
    funext x
    exact (congrFun hg ⟨x, vertices_subset_vertexSet m x.property⟩).trans
      (iUnionLift_mk (S := S) x _)
  refine ⟨g, isHarmonic_def.mpr fun m ↦ ?_, fun x hx ↦ ?_⟩
  · rw [level]
    exact (hu m).2
  · exact (congrFun (level 0) ⟨x, hx⟩).trans ((hu 0).1 _ hx)

/-- Every triple of corner values admits a harmonic extension continuous on the gasket.
It is unique there by `IsHarmonic.eqOn_of_isAttractor`. -/
theorem exists_isHarmonic (hK : sierpinskiIFS.IsAttractor K) (b : Fin 3 → ℝ) :
    ∃ f : Plane → ℝ, IsHarmonic f ∧ ContinuousOn f K ∧ ∀ i, f (corner i) = b i := by
  obtain ⟨u, hu⟩ := corner_injective.surjective_comp_right b
  obtain ⟨f, hf, hb⟩ := exists_isHarmonic_eqOn u
  obtain ⟨g, hc, hg⟩ := (isHarmonic_iff_followsRule.mp hf).uniformContinuousOn_vertexSet
    |>.exists_continuousOn_closure_eqOn
  rw [closure_vertexSet hK] at hc
  refine ⟨g, hf.congr hg.symm, hc, fun i ↦ ?_⟩
  have hi := corner_mem_vertices 0 i
  exact (hg (vertices_subset_vertexSet 0 hi)).trans ((hb hi).trans (congrFun hu i))

/-- The oscillation of a continuous harmonic function on a cell of level `m` is bounded
by `(3/5)^m` times the oscillation of its corner data. -/
theorem abs_sub_le_of_isHarmonic (hK : sierpinskiIFS.IsAttractor K)
    (hf : IsHarmonic f) (hc : ContinuousOn f K) (w : List (Fin 3)) {x y : Plane}
    (hx : x ∈ sierpinskiIFS.wordMap w '' K) (hy : y ∈ sierpinskiIFS.wordMap w '' K) :
    |f x - f y| ≤ (3 / 5) ^ w.length *
      (univ.sup' univ_nonempty (f ∘ corner) - univ.inf' univ_nonempty (f ∘ corner)) := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have hc' := hc.comp (sierpinskiIFS.lipschitzWith_wordMap w).continuous.continuousOn
    (mapsTo_iff_image_subset.mpr (hK.wordMap_image_subset w))
  have bound {z : Plane} (hz : z ∈ K) :=
    inf'_le_and_le_sup'_of_isHarmonic hK (hf.comp_wordMap w) hc' hz
  rw [← Real.dist_eq]
  exact (Real.dist_le_of_mem_Icc (bound hx) (bound hy)).trans
    ((isHarmonic_iff_followsRule.mp hf).sup'_sub_inf'_comp_wordMap_comp_corner_le w)

/-- The Euclidean Hölder estimate for continuous harmonic functions, with a single
positive constant for all boundary data. -/
theorem exists_abs_sub_le_of_isHarmonic (hK : sierpinskiIFS.IsAttractor K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Plane → ℝ, IsHarmonic f → ContinuousOn f K → ∀ x ∈ K,
      ∀ y ∈ K,
        |f x - f y| ≤ C * (univ.sup' univ_nonempty (f ∘ corner) -
          univ.inf' univ_nonempty (f ∘ corner)) * dist x y ^ (Real.log (5 / 3) / Real.log 2) := by
  refine ⟨2 * (4 / Real.sqrt 3) ^ (Real.log (5 / 3) / Real.log 2), by positivity, ?_⟩
  intro f hf hc x hx y hy
  rw [mul_right_comm 2]
  refine le_mul_dist_rpow_log_div_log_of_cell_bound (d := fun a b ↦ |f a - f b|)
    (subset_convexHull_of_isAttractor hK) (vertexSet_subset_of_isAttractor hK)
    (fun _ hz ↦ hK.exists_mem_wordMap_image hz)
    (fun a _ b _ z _ ↦ abs_sub_le (f a) (f z) (f b)) ?_ hx hy
  intro w a _ ha b _ hb
  rw [mul_comm]
  exact abs_sub_le_of_isHarmonic hK hf hc w ha hb

/-- With unit boundary data at `i`, the oscillation bound is attained between
`pᵢ` and each other corner of the cell obtained by repeating `i`. -/
theorem IsHarmonic.apply_wordMap_replicate_of_single (hf : IsHarmonic f) {i j : Fin 3}
    (hb : f ∘ corner = Pi.single i 1) (hj : j ≠ i) (m : ℕ) :
    f (sierpinskiIFS.wordMap (List.replicate m i) (corner j)) = 1 - (3 / 5) ^ m := by
  induction m generalizing j with
  | zero => simpa [Pi.single_apply, hj] using congrFun hb j
  | succ m ih =>
    let w := List.replicate m i
    let a := (f ∘ sierpinskiIFS.wordMap w) ∘ corner
    have hi : a i = 1 := by
      simp only [a, w, Function.comp_apply, wordMap_replicate_corner]
      simpa using congrFun hb i
    have ha (k : Fin 3) : a k = if k = i then 1 else 1 - (3 / 5) ^ m := by
      split
      · subst k; exact hi
      · exact ih ‹k ≠ i›
    have hsum : ∑ k, a k = 1 + 2 * (1 - (3 / 5) ^ m) := by
      simp only [ha, Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    have hr := (isHarmonic_iff_followsRule.mp hf).comp_wordMap w
    have h := (congrFun (hr.comp_cellMap_comp_corner i) j).trans (ruleMatrix_mulVec_apply i a j)
    simp only [ite_eq_right hj, hsum, hi, ha j] at h
    simp only [List.replicate_succ', IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil,
      Function.comp_apply, sierpinskiIFS_apply, id_eq]
    exact h.trans (by rw [pow_succ]; ring)

/-- **Sharpness of the Hölder exponent.** For unit boundary data at any corner,
even a Hölder estimate from that corner to the vertices forces the exponent to be at most
`log (5/3) / log 2`. -/
theorem IsHarmonic.le_log_div_log_of_single (hf : IsHarmonic f) {i : Fin 3}
    (hb : f ∘ corner = Pi.single i 1) {C α : ℝ}
    (h : ∀ y ∈ vertexSet, |f (corner i) - f y| ≤ C * dist (corner i) y ^ α) :
    α ≤ Real.log (5 / 3) / Real.log 2 := by
  by_contra! hα
  rw [Real.log_div_log, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)] at hα
  have hr : 1 < (3 / 5 : ℝ) * 2 ^ α := by linarith
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * dist (corner i) (corner j) ^ α) hr
  have hd (n : ℕ) : dist (corner i) (sierpinskiIFS.wordMap (List.replicate n i) (corner j)) =
      dist (corner i) (corner j) / 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply]
      have step := dist_cellMap i (corner i)
        (sierpinskiIFS.wordMap (List.replicate n i) (corner j))
      rw [(isFixedPt_cellMap i).eq, ih] at step
      simpa only [pow_succ, div_div] using step
  have hi : f (corner i) = 1 := by simpa using congrFun hb i
  have bound := h _
    (wordMap_corner_mem_vertexSet (List.replicate m i) j)
  rw [hi, hf.apply_wordMap_replicate_of_single hb hj, sub_sub_cancel,
    abs_of_pos (by positivity), hd] at bound
  rw [Real.div_rpow dist_nonneg (by positivity), ← Real.rpow_pow_comm (by norm_num),
    ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_pow] at bound
  exact hm.not_ge bound

end TauCeti.SierpinskiGasket
