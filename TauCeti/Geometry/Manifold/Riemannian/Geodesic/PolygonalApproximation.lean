/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Topology.PathSpace.BrokenPath
import TauCeti.Topology.VectorBundle.Smul

/-!
# Quantitative geodesic replacement of a path

An arclength path can be replaced by a polygon of minimizing geodesic segments without
increasing length. A uniform normal radius along the path bounds the number of segments
and confines the homotopy to that radius about the path.
-/

public section
noncomputable section

open Bundle Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal
open unitInterval (arcPoint coe_arcPoint)

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
private def normalPairs (r : ℝ) : Set (M × M) :=
  {p | IsNormalDomain I M p.1 (ball 0 r) ∧ p.2 ∈ riemannianExp I M p.1 '' ball 0 r}

private def normalPairPath {r : ℝ} (p : normalPairs I (M := M) r) : C(unitInterval, M) :=
  let v := riemannianLog I M p.val.1 (ball 0 r) p.val.2
  ⟨fun s ↦ riemannianExp I M p.val.1 ((s : ℝ) • v),
    (continuousOn_riemannianExp p.val.1).comp_continuous
      (continuous_subtypeVal.smul continuous_const) fun s ↦
        p.property.1.subset_expDomain (p.property.1.smul_mem (riemannianLog_mem p.property.2)
          s.property.1 s.property.2)⟩

private theorem continuous_normalPairPath {r : ℝ} :
    Continuous (normalPairPath (I := I) (M := M) (r := r)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let P := normalPairs I (M := M) r
  let w (z : P × unitInterval) : TangentBundle I M :=
    TotalSpace.mk' E z.1.val.1 (riemannianLog I M z.1.val.1 (ball 0 r) z.1.val.2)
  have hw : Continuous w := continuousOn_totalSpaceMk_riemannianLog.comp_continuous
    (continuous_subtypeVal.comp continuous_fst) fun z ↦ z.1.property
  let G (z : P × unitInterval) : TangentBundle I M :=
    TotalSpace.mk' E z.1.val.1 ((z.2 : ℝ) • (w z).snd)
  have hG : Continuous G := (continuous_subtypeVal.comp continuous_snd).smul_totalSpace hw
  exact continuousOn_riemannianExp_tangentBundle.comp_continuous hG fun z ↦
    z.1.property.1.subset_expDomain (z.1.property.1.smul_mem (riemannianLog_mem z.1.property.2)
      z.2.property.1 z.2.property.2)

variable (I) in
open scoped Classical in
private def normalInterpolation (r : ℝ) (p : M × M) : C(unitInterval, M) :=
  if h : p ∈ normalPairs I (M := M) r then normalPairPath ⟨p, h⟩
  else ContinuousMap.const _ p.1

private theorem normalInterpolation_apply {r : ℝ} {p : M × M}
    (hp : p ∈ normalPairs I (M := M) r) (s : unitInterval) :
    normalInterpolation I r p s =
      riemannianExp I M p.1 ((s : ℝ) • riemannianLog I M p.1 (ball 0 r) p.2) := by
  rw [normalInterpolation, dite_eq_left hp]
  rfl

private theorem isPathInterpolation_normalInterpolation (r : ℝ) :
    IsPathInterpolation (normalInterpolation I (M := M) r) (normalPairs I (M := M) r) where
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_normalPairPath.congr ?_
    intro p
    simp only [Set.domRestrict_apply, normalInterpolation, dite_eq_left p.property]
  apply_zero p hp := by
    rw [normalInterpolation_apply hp]
    simp
  apply_one p hp := by
    rw [normalInterpolation_apply hp, Icc.coe_one, one_smul]
    exact riemannianExp_riemannianLog hp.2
  apply_diag x hx := by
    ext s
    rw [normalInterpolation_apply hx, hx.1.riemannianLog_self, smul_zero, riemannianExp_zero]
    rfl

open scoped Classical in
private theorem straightenArcs_mem {X : Type*} [TopologicalSpace X]
    {ρ : X × X → C(unitInterval, X)} {n : ℕ} (hn : 0 < n)
    {f : C(unitInterval, X)} {S : Set X} (hf : ∀ s, f s ∈ S)
    (hρ : ∀ j < n, ∀ a b, ρ (f (arcPoint n j 0), f (arcPoint n j a)) b ∈ S)
    (t s : unitInterval) : straightenArcs ρ n f t s ∈ S := by
  let e : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let g : C(unitInterval, S) := ⟨fun s ↦ ⟨f s, hf s⟩, f.continuous.subtype_mk _⟩
  let ψ (p : S × S) : C(unitInterval, S) :=
    if h : ∀ a, ρ (p.1.val, p.2.val) a ∈ S
    then ⟨fun a ↦ ⟨_, h a⟩, (ρ (p.1.val, p.2.val)).continuous.subtype_mk _⟩
    else ContinuousMap.const _ p.1
  have he (j : ℕ) (hj : j < n) (a : unitInterval) :
      ρ (e (g (arcPoint n j 0)), e (g (arcPoint n j a))) =
        e.comp (ψ (g (arcPoint n j 0), g (arcPoint n j a))) := by
    ext b
    have hs : ∀ u, ρ (f (arcPoint n j 0), f (arcPoint n j a)) u ∈ S := hρ j hj a
    change ρ (f (arcPoint n j 0), f (arcPoint n j a)) b =
      (ψ (g (arcPoint n j 0), g (arcPoint n j a)) b).val
    simp [ψ, g, hs]
  have heq := straightenArcs_comp (ρ := ψ) (ρ' := ρ) (r := n) (f := g) e hn he t s
  change straightenArcs ρ n f t s = (straightenArcs ψ n g t s).val at heq
  rw [heq]
  exact (straightenArcs ψ n g t s).property

variable [IsRiemannianManifold I M]

/-- Replace a path parametrized on the unit interval with Lipschitz bound `L` by a polygon
of minimizing geodesics. If a normal radius `r` is available at every point of the path,
there are at most `⌈L / r⌉ + 1` edges and their total length is at most `L`. The homotopy
fixes the sampled vertices and stays within distance `r` of the path. -/
theorem exists_geodesic_polygonal_approximation {x y : M} (α : Path x y) {L : ℝ≥0}
    (hα : LipschitzWith L α) {r : ℝ} (hr : 0 < r)
    (hnormal : ∀ s : unitInterval, IsNormalDomain I M (α s) (ball 0 r)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ ⌈(L : ℝ) / r⌉₊ + 1 ∧
      ∃ (β : Path x y) (F : α.Homotopy β) (g : Fin n → ℝ → M),
        (∀ t : unitInterval, ∀ j ≤ n, F (t, arcPoint n j 0) = α (arcPoint n j 0)) ∧
        (∀ t s : unitInterval, ∃ u : unitInterval, dist (F (t, s)) (α u) < r) ∧
        (∀ j : Fin n, IsGeodesicCurveOn I (g j) (Icc 0 1) ∧
          (∀ a : unitInterval, β (arcPoint n j a) = g j a) ∧
          pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))) ∧
        (∑ j, pathELength I (g j) 0 1) ≤ (L : ℝ≥0∞) := by
  let n := ⌊(L : ℝ) / r⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcount : n ≤ ⌈(L : ℝ) / r⌉₊ + 1 :=
    Nat.add_le_add_right (Nat.floor_le_ceil _) 1
  have hmesh : (L : ℝ) / n < r := by
    have h := Nat.lt_floor_add_one ((L : ℝ) / r)
    have hn' : (L : ℝ) / r < n := by simpa [n] using h
    exact (div_lt_iff₀ hnr).2 (by simpa only [mul_comm] using (div_lt_iff₀ hr).1 hn')
  have hdist {j : ℕ} (hj : j < n) (a : unitInterval) :
      dist (α (arcPoint n j 0)) (α (arcPoint n j a)) ≤ (L : ℝ) / n := by
    have harg : dist (arcPoint n j 0) (arcPoint n j a) ≤ 1 / (n : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_arcPoint hj, coe_arcPoint hj, Icc.coe_zero, ← sub_div,
        abs_div, abs_of_nonneg hnr.le]
      apply (div_le_div_iff_of_pos_right hnr).2
      rw [show (j : ℝ) + 0 - (j + (a : ℝ)) = - (a : ℝ) by ring, abs_neg,
        abs_of_nonneg a.property.1]
      exact a.property.2
    calc
      _ ≤ (L : ℝ) * dist (arcPoint n j 0) (arcPoint n j a) := hα.dist_le_mul _ _
      _ ≤ (L : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left harg L.property
      _ = (L : ℝ) / n := by ring
  let ρ := normalInterpolation I (M := M) r
  let U := normalPairs I (M := M) r
  have hρ : IsPathInterpolation ρ U := isPathInterpolation_normalInterpolation r
  have hU : ArcsWithin U n α.toContinuousMap := by
    intro j hj a
    exact ⟨hnormal _, (hnormal _).mem_image_riemannianExp_ball subset_rfl
      ((hdist hj a).trans_lt hmesh)⟩
  let β : Path x y := {
    toFun := brokenPath ρ n α.toContinuousMap
    continuous_toFun := continuous_brokenPath hρ hn hU
    source' := (straightenArcs_one ρ n α.toContinuousMap 0).symm.trans
      ((straightenArcs_source hρ hn hU 1).trans α.source)
    target' := (straightenArcs_one ρ n α.toContinuousMap 1).symm.trans
      ((straightenArcs_target hρ hn hU 1).trans α.target) }
  let F : α.Homotopy β := {
    toFun := fun p ↦ straightenArcs ρ n α.toContinuousMap p.1 p.2
    continuous_toFun := (continuous_straightenArcs (Y := Unit) hρ hn
      (F := fun _ ↦ α.toContinuousMap) continuous_const (fun _ ↦ hU)).comp
        (by fun_prop : Continuous fun p : unitInterval × unitInterval ↦ ((), p))
    map_zero_left := straightenArcs_zero hρ hn hU
    map_one_left := straightenArcs_one ρ n α.toContinuousMap
    prop' := fun t s hs ↦ by
      rcases hs with rfl | rfl
      · exact straightenArcs_source hρ hn hU t
      · exact straightenArcs_target hρ hn hU t }
  let g (j : Fin n) (a : ℝ) : M :=
    let p := α (arcPoint n j 0)
    let q := α (arcPoint n j 1)
    riemannianExp I M p (a • riemannianLog I M p (ball 0 r) q)
  refine ⟨n, hn, hcount, β, F, g, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    change straightenArcs ρ n α.toContinuousMap t (arcPoint n j 0) = α (arcPoint n j 0)
    rcases hj.eq_or_lt with rfl | hj'
    · rw [unitInterval.arcPoint_self_zero hn]
      exact straightenArcs_target hρ hn hU t
    · exact straightenArcs_arcPoint_zero hρ hU hj' t
  · intro t s
    have hnear {j : ℕ} (hj : j < n) (a b : unitInterval) :
        dist (ρ (α (arcPoint n j 0), α (arcPoint n j a)) b) (α (arcPoint n j 0)) < r := by
      have hp : (α (arcPoint n j 0), α (arcPoint n j a)) ∈ normalPairs I (M := M) r := hU j hj a
      change dist (normalInterpolation I r (α (arcPoint n j 0), α (arcPoint n j a)) b)
        (α (arcPoint n j 0)) < r
      rw [normalInterpolation_apply hp]
      have hv := hp.1.smul_mem (riemannianLog_mem hp.2) b.property.1 b.property.2
      have hx := mem_image_of_mem (riemannianExp I M (α (arcPoint n j 0))) hv
      rw [hp.1.image_riemannianExp_ball_eq_ball subset_rfl] at hx
      exact hx
    have hmem : F (t, s) ∈ ⋃ u : unitInterval, ball (α u) r :=
      straightenArcs_mem hn (f := α.toContinuousMap)
        (fun u ↦ mem_iUnion.mpr ⟨u, mem_ball_self hr⟩)
        (fun j hj a b ↦ mem_iUnion.mpr ⟨arcPoint n j 0, hnear hj a b⟩) t s
    exact mem_iUnion.mp hmem
  · intro j
    have hp := hU j j.isLt (1 : unitInterval)
    refine ⟨hp.1.isGeodesicCurveOn_riemannianExp_smul_Icc (riemannianLog_mem hp.2),
      fun a ↦ ?_, hp.1.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hp.2⟩
    change brokenPath ρ n α.toContinuousMap (arcPoint n j a) = g j a
    rw [brokenPath_arcPoint_of_arcsWithin hρ hU j.isLt a, ← unitInterval.arcPoint_one]
    exact normalInterpolation_apply hp a
  · calc
      (∑ j, pathELength I (g j) 0 1) ≤ ∑ _j : Fin n, ENNReal.ofReal ((L : ℝ) / n) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hp := hU j j.isLt (1 : unitInterval)
        change pathELength I (g j) 0 1 ≤ _
        rw [show pathELength I (g j) 0 1 = edist (α (arcPoint n j 0)) (α (arcPoint n j 1))
          from hp.1.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hp.2,
          edist_dist]
        exact ENNReal.ofReal_le_ofReal (hdist j.isLt 1)
      _ = (L : ℝ≥0∞) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          mul_div_cancel₀ _ hnr.ne', ENNReal.ofReal_coe_nnreal]

end TauCeti.Manifold
