/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.SmoothPolygon
public import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Circle.Metric

/-!
# Smooth approximation of compact families by sampled geodesic polygons

On a compact Riemannian manifold, sample every loop of a compact family on the
same mesh and interpolate with collared short geodesics. The smooth loops vary
continuously in the compact-open topology. The approximation agrees with the
input at the mesh points and the family homotopy fixes those points.
For an input loop that is `C¹` after composition with `Circle.exp`,
`exists_smoothLoopFamily_dist_lt_homotopicRel` bounds the length of its smooth approximation
over one period by the length of the input over that period.
The theorem `exists_finite_smoothLoop_net` gives a finite net of smooth loops for every
compact family and every positive tolerance in the sup distance.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions)
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
-/

noncomputable section

open Bundle Function Manifold Metric Real Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {X : Type*} [TopologicalSpace X] (f : C(X, C(Circle, M)))
  {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-- The angular coordinate of a real mesh index for a subdivision into `n` arcs. -/
private def meshAngle (n : ℕ) (t : ℝ) : ℝ :=
  t * (2 * π / n)

private theorem meshAngle_period {n : ℕ} (hn : 0 < n) (t : ℝ) :
    meshAngle n (t + n) = meshAngle n t + 2 * π := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meshAngle
  field_simp

private theorem meshAngle_inv {n : ℕ} (hn : 0 < n) (t : ℝ) :
    meshAngle n (t / (2 * π / n)) = t := by
  rw [meshAngle, div_mul_cancel₀ _ (by positivity)]

/-- Sample a circle map at the vertices of the uniform mesh. -/
private def meshVertex (n : ℕ) (x : X) (k : ℤ) : M :=
  f x (Circle.exp (meshAngle n k))

private theorem meshVertex_def (n : ℕ) (x : X) (k : ℤ) :
    meshVertex f n x k = f x (Circle.exp (k * (2 * π / n))) :=
  rfl

private theorem meshAngle_natCast_succ (n k : ℕ) :
    meshAngle n (↑((k : ℤ) + 1) : ℝ) = meshAngle n (↑(k + 1) : ℝ) := by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]

private theorem meshVertex_periodic {n : ℕ} (hn : 0 < n) (x : X) :
    Periodic (meshVertex f n x) (n : ℤ) := by
  intro k
  simp only [meshVertex, Int.cast_add, Int.cast_natCast, meshAngle_period hn,
    Circle.periodic_exp (meshAngle n k)]

variable {n : ℕ}
  (hq : ∀ x k, dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < r)

/-- A family of smooth polygons, expressed in the real angular coordinate of the circle. -/
private def sampledSmoothAngle : C(X × ℝ, M) where
  toFun p := smoothGeodesicPolygon hr (hq p.1) (p.2 / (2 * π / n))
  continuous_toFun := by
    have hc (k : ℤ) : Continuous (fun x ↦ meshVertex f n x k) :=
      (continuous_eval_const (Circle.exp (meshAngle n k))).comp f.continuous
    have htime : Continuous (fun p : X × ℝ ↦ (p.1, p.2 / (2 * π / n))) :=
      continuous_fst.prodMk (continuous_snd.div_const _)
    exact (continuous_smoothGeodesicPolygon (q := meshVertex f n) hr hq hc).comp htime

private theorem sampledSmoothAngle_apply (x : X) (t : ℝ) :
    sampledSmoothAngle f hr hq (x, t) =
      smoothGeodesicPolygon hr (hq x) (t / (2 * π / n)) :=
  rfl

private theorem sampledSmoothAngle_periodic (hn : 0 < n) (x : X) :
    Periodic (fun t ↦ sampledSmoothAngle f hr hq (x, t)) (2 * π) := by
  intro t
  have ht : (t + 2 * π) / (2 * π / (n : ℝ)) = t / (2 * π / (n : ℝ)) + n := by
    rw [add_div, add_right_inj]
    field_simp
  exact (congrArg (smoothGeodesicPolygon hr (hq x)) ht).trans
    (smoothGeodesicPolygon_periodic hr (hq x) (meshVertex_periodic f hn x) _)

private theorem sampledSmoothAngle_factorsThrough (hn : 0 < n) :
    FactorsThrough (sampledSmoothAngle f hr hq) (Prod.map (id : X → X) Circle.exp) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq, Circle.exp_eq_exp] at h
  obtain ⟨rfl, k, rfl⟩ := h
  simpa only [zsmul_eq_mul] using ((sampledSmoothAngle_periodic f hr hq hn x).zsmul k) t

/-- Descend the periodic smooth polygons to a family of circle maps. -/
private def sampledSmoothFamily (hn : 0 < n) : C(X, C(Circle, M)) :=
  ContinuousMap.curry (Topology.IsQuotientMap.lift
    (f := (ContinuousMap.id X).prodMap ⟨Circle.exp, Circle.exp.continuous⟩)
    TauCeti.isQuotientMap_prodMap_id_circleExp (sampledSmoothAngle f hr hq)
    (sampledSmoothAngle_factorsThrough f hr hq hn))

private theorem sampledSmoothFamily_exp (hn : 0 < n) (x : X) (t : ℝ) :
    sampledSmoothFamily f hr hq hn x (Circle.exp t) =
      smoothGeodesicPolygon hr (hq x) (t / (2 * π / n)) := by
  calc
    _ = sampledSmoothAngle f hr hq (x, t) := by
      rw [sampledSmoothFamily, ContinuousMap.curry_apply]
      simpa using DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
        (f := (ContinuousMap.id X).prodMap ⟨Circle.exp, Circle.exp.continuous⟩)
        TauCeti.isQuotientMap_prodMap_id_circleExp (sampledSmoothAngle f hr hq)
        (sampledSmoothAngle_factorsThrough f hr hq hn)) (x, t)
    _ = _ := sampledSmoothAngle_apply f hr hq x t

private theorem sampledSmoothFamily_vertex (hn : 0 < n) (x : X) (k : ℤ) :
    sampledSmoothFamily f hr hq hn x (Circle.exp (meshAngle n k)) = meshVertex f n x k := by
  rw [sampledSmoothFamily_exp]
  simp only [meshAngle, mul_div_cancel_right₀ _ (by positivity : 2 * π / (n : ℝ) ≠ 0)]
  exact smoothGeodesicPolygon_intCast hr (hq x) k

private theorem contMDiff_sampledSmoothFamily (hn : 0 < n) (x : X) :
    ContMDiff 𝓘(ℝ) I ∞ (sampledSmoothFamily f hr hq hn x ∘ Circle.exp) := by
  convert (contMDiff_smoothGeodesicPolygon hr (hq x)).comp
    ((contDiff_id.div_const (2 * π / n)).contMDiff) using 1
  ext t
  exact sampledSmoothFamily_exp f hr hq hn x t

private theorem pathELength_sampledSmoothFamily (hn : 0 < n) (x : X) :
    pathELength I (sampledSmoothFamily f hr hq hn x ∘ Circle.exp) 0 (2 * π) =
      ∑ i : Fin n, edist (meshVertex f n x i.val) (meshVertex f n x ((i.val : ℤ) + 1)) := by
  let σ : ℝ → ℝ := fun t ↦ t / (2 * π / n)
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.div_const _
  have hmono : Monotone σ := fun _ _ hab ↦ div_le_div_of_nonneg_right hab (by positivity)
  have h₀ : σ 0 = 0 := zero_div _
  have h₁ : σ (2 * π) = n := by
    dsimp [σ]
    field_simp
  have heq : EqOn (sampledSmoothFamily f hr hq hn x ∘ Circle.exp)
      (smoothGeodesicPolygon hr (hq x) ∘ σ) (Icc 0 (2 * π)) :=
    fun t _ ↦ sampledSmoothFamily_exp f hr hq hn x t
  rw [pathELength_congr heq, pathELength_comp_of_monotoneOn
    (by positivity : 0 ≤ 2 * π) (hmono.monotoneOn _)
    (hσ.differentiable (by simp)).differentiableOn
    (((contMDiff_smoothGeodesicPolygon hr (hq x)).mdifferentiable (by simp)).mdifferentiableOn),
    h₀, h₁]
  exact pathELength_smoothGeodesicPolygon hr (hq x) n

private theorem pathELength_sampledSmoothFamily_le (hn : 0 < n) (x : X)
    (hf : ContMDiff 𝓘(ℝ) I 1 (f x ∘ Circle.exp)) :
    pathELength I (sampledSmoothFamily f hr hq hn x ∘ Circle.exp) 0 (2 * π) ≤
      pathELength I (f x ∘ Circle.exp) 0 (2 * π) := by
  let τ : Fin (n + 1) → ℝ := fun i ↦ meshAngle n i.val
  have hτ (i : Fin n) : τ i.castSucc ≤ τ i.succ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ i.val
  have h₀ : τ 0 = 0 := by simp [τ, meshAngle]
  have h₁ : τ (Fin.last n) = 2 * π := by
    dsimp [τ, meshAngle]
    field_simp
  rw [pathELength_sampledSmoothFamily f hr hq hn,
    ← h₀, ← h₁, ← sum_pathELength_eq (I := I) (γ := f x ∘ Circle.exp) τ hτ]
  apply Finset.sum_le_sum
  intro i _
  have hstart : (f x ∘ Circle.exp) (τ i.castSucc) = meshVertex f n x i.val := by
    simp only [comp_apply, τ, meshVertex, Fin.val_castSucc, Int.cast_natCast]
  have hend : (f x ∘ Circle.exp) (τ i.succ) = meshVertex f n x ((i.val : ℤ) + 1) := by
    simp only [comp_apply, τ, meshVertex, Fin.val_succ, meshAngle_natCast_succ]
  rw [← hstart, ← hend]
  exact IsRiemannianManifold.edist_le_pathELength (I := I) hf.contMDiffOn (hτ i)

private theorem dist_lt_of_mesh_angle {δ : ℝ} (hn : 0 < n) (hδ : 2 * π / n < δ)
    (k : ℤ) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    dist (Circle.exp (meshAngle n t)) (Circle.exp (meshAngle n k)) < δ := by
  apply (lipschitzWith_one_circleExp.dist_le_mul _ _).trans_lt
  rw [NNReal.coe_one, one_mul, Real.dist_eq, meshAngle, meshAngle, ← sub_mul,
    abs_of_nonneg (mul_nonneg (sub_nonneg.2 ht.1) (by positivity))]
  exact (mul_le_of_le_one_left (by positivity) (by linarith [ht.2])).trans_lt hδ

private theorem dist_meshVertex_lt {n : ℕ} {ε : ℝ}
    (hclose : ∀ x (k : ℤ) {t : ℝ}, t ∈ Icc (k : ℝ) (k + 1) →
      dist (f x (Circle.exp (meshAngle n t))) (meshVertex f n x k) < ε)
    (x : X) (k : ℤ) : dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < ε := by
  have hk : (↑(k + 1) : ℝ) ∈ Icc (k : ℝ) (k + 1) := by simp [Int.cast_add]
  simpa only [dist_comm, meshVertex_def, meshAngle] using hclose x k hk

private theorem dist_sampledSmoothFamily_lt (hn : 0 < n) {ε : ℝ}
    (hclose : ∀ x (k : ℤ) {t : ℝ}, t ∈ Icc (k : ℝ) (k + 1) →
      dist (f x (Circle.exp (meshAngle n t))) (meshVertex f n x k) < ε)
    (x : X) (z : Circle) :
    dist (sampledSmoothFamily f hr hq hn x z) (f x z) < 2 * ε := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let u := t / (2 * π / n)
  let k := ⌊u⌋
  have hu : u ∈ Icc (k : ℝ) (k + 1) := ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  have h₁ := hclose x k hu
  have h₂ := dist_meshVertex_lt f hclose x k
  rw [meshAngle_inv hn] at h₁
  rw [sampledSmoothFamily_exp]
  exact (dist_triangle _ (meshVertex f n x k) _).trans_lt
    (by
      have hd := dist_smoothGeodesicPolygon_le hr (hq x) hu
      rw [dist_comm _ (meshVertex f n x k)] at h₁
      exact (add_lt_add (hd.trans_lt h₂) h₁).trans_eq (two_mul ε).symm)

private theorem exists_fine_mesh [CompactSpace X] {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ x (k : ℤ) {t : ℝ}, t ∈ Icc (k : ℝ) (k + 1) →
      dist (f x (Circle.exp (meshAngle n t))) (meshVertex f n x k) < η := by
  have he := (isCompact_range f.continuous).equicontinuous
  have hu : UniformEquicontinuous (fun x : X ↦ (f x : Circle → M)) :=
    (CompactSpace.uniformEquicontinuous_of_equicontinuous he).comp
      (fun x ↦ (⟨f x, mem_range_self x⟩ : range f))
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformEquicontinuous_iff.1 hu η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / δ)
  have hNpos : 0 < N := by exact_mod_cast (by positivity : 0 ≤ 2 * π / δ).trans_lt hN
  refine ⟨N, hNpos, fun n hn x k t ht ↦ ?_⟩
  have hnpos := hNpos.trans_le hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmesh : 2 * π / n < δ := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).2
    exact ((div_lt_iff₀ hδ).1 (hN.trans_le hn')).trans_eq (mul_comm _ _)
  exact hclose _ _ (dist_lt_of_mesh_angle hnpos hmesh k ht) x

public section

/-- On a compact Riemannian manifold, every sufficiently fine uniform subdivision of a
compact family of loops gives a continuous family of smooth loops.
These loops agree with the original family at the samples, are uniformly close in the
sup distance, and are homotopic to the original family relative to the samples.
The approximation of each `C¹` input loop has length no greater than the input. -/
theorem exists_smoothLoopFamily_dist_lt_homotopicRel [CompactSpace M] [CompactSpace X] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∃ g : C(X, C(Circle, M)),
      (∀ x, ContMDiff 𝓘(ℝ) I ∞ (g x ∘ Circle.exp)) ∧
      (∀ x, dist (g x) (f x) < ε) ∧
      (∀ x (k : ℤ), g x (Circle.exp (k * (2 * π / n))) =
        f x (Circle.exp (k * (2 * π / n)))) ∧
      (∀ x, ContMDiff 𝓘(ℝ) I 1 (f x ∘ Circle.exp) →
        pathELength I (g x ∘ Circle.exp) 0 (2 * π) ≤
          pathELength I (f x ∘ Circle.exp) 0 (2 * π)) ∧
      f.uncurry.HomotopicRel g.uncurry
        (Set.univ ×ˢ range (fun k : ℤ ↦ Circle.exp (k * (2 * π / n)))) := by
  obtain ⟨ρ, hρ, U, -, hU, hnorm⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  have hnormal (x : M) : IsNormalDomain I M x (ball 0 ρ) := hnorm x (hU (mem_univ x))
  let η := min (ε / 3) (ρ / 3)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN, hmesh⟩ := exists_fine_mesh f hη
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  have hnpos := hN.trans_le hn
  have hηρ : η ≤ ρ / 3 := min_le_right _ _
  have hηε : η ≤ ε / 3 := min_le_left _ _
  have hq (x : X) (k : ℤ) : dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < ρ :=
    (dist_meshVertex_lt f (hmesh n hn) x k).trans (by linarith)
  let g := sampledSmoothFamily f hnormal hq hnpos
  have hclose (x : X) (z : Circle) : dist (g x z) (f x z) < 2 * η :=
    dist_sampledSmoothFamily_lt f hnormal hq hnpos (hmesh n hn) x z
  have hsup (x : X) : dist (g x) (f x) ≤ 2 * η :=
    (ContinuousMap.dist_le (by positivity)).2 fun z ↦ (hclose x z).le
  have hvert (x : X) (k : ℤ) : g x (Circle.exp (k * (2 * π / n))) =
      f x (Circle.exp (k * (2 * π / n))) := by
    simpa only [g, meshAngle, meshVertex_def] using
      sampledSmoothFamily_vertex f hnormal hq hnpos x k
  refine ⟨g, contMDiff_sampledSmoothFamily f hnormal hq hnpos,
    fun x ↦ (hsup x).trans_lt (by linarith), hvert,
    pathELength_sampledSmoothFamily_le f hnormal hq hnpos, ?_⟩
  apply homotopicRel_of_forall_edist_lt (fun p ↦ hnormal (f.uncurry p))
  · rintro ⟨x, z⟩
    rw [edist_lt_ofReal, ContinuousMap.uncurry_apply, ContinuousMap.uncurry_apply, dist_comm]
    exact (hclose x z).trans (by linarith)
  · rintro ⟨x, z⟩ ⟨-, k, rfl⟩
    exact (hvert x k).symm

/-- Every compact family of loops in a compact Riemannian manifold admits a finite net
of smooth loops in the sup distance. -/
theorem exists_finite_smoothLoop_net [CompactSpace M] [CompactSpace X] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s : Set C(Circle, M), s.Finite ∧
      (∀ g ∈ s, ContMDiff 𝓘(ℝ) I ∞ (g ∘ Circle.exp)) ∧
      ∀ x, ∃ g ∈ s, dist (f x) g < ε := by
  obtain ⟨N, -, hN⟩ := exists_smoothLoopFamily_dist_lt_homotopicRel (I := I) f (half_pos hε)
  obtain ⟨g, hsmooth, hclose, -, -, -⟩ := hN N le_rfl
  obtain ⟨s, hs, hfinite, hcover⟩ :=
    (isCompact_range g.continuous).finite_cover_balls (half_pos hε)
  refine ⟨s, hfinite, fun c hc ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hs hc
    exact hsmooth x
  · obtain ⟨c, hc, hdist⟩ := mem_iUnion₂.1 (hcover (mem_range_self x))
    exact ⟨c, hc, (dist_triangle _ (g x) _).trans_lt (by
      rw [dist_comm (f x)]
      linarith [hclose x, mem_ball.1 hdist])⟩

/-- Every free loop on a compact Riemannian manifold is freely homotopic to a smooth loop. -/
theorem exists_smooth_loop_joined [CompactSpace M] (γ : C(Circle, M)) :
    ∃ γ' : C(Circle, M), ContMDiff 𝓘(ℝ) I ∞ (γ' ∘ Circle.exp) ∧ Joined γ γ' := by
  let F : C(Unit, C(Circle, M)) := ContinuousMap.const Unit γ
  obtain ⟨N, -, hfamily⟩ :=
    exists_smoothLoopFamily_dist_lt_homotopicRel (I := I) (M := M) (f := F) (ε := 1) one_pos
  obtain ⟨g, hgsmooth, -, -, -, hghom⟩ := hfamily N le_rfl
  -- Precompose the uncurried homotopy with the section `z ↦ ((), z)`.
  let e : C(Circle, Unit × Circle) :=
    ContinuousMap.prodMk (ContinuousMap.const Circle ()) (ContinuousMap.id Circle)
  have hF : F.uncurry.comp e = γ := by
    ext z
    simp [F, e]
  have hg : g.uncurry.comp e = g () := by
    ext z
    simp [e]
  have hhom : γ.Homotopic (g ()) := by
    obtain ⟨H⟩ := hghom.homotopic
    have H' : (F.uncurry.comp e).Homotopic (g.uncurry.comp e) :=
      ⟨H.compContinuousMap e⟩
    simpa [hF, hg] using H'
  have hjoined : Joined γ (g ()) := (ContinuousMap.homotopic_iff_joined).1 hhom
  exact ⟨g (), hgsmooth (), hjoined⟩

end

end TauCeti.Manifold
