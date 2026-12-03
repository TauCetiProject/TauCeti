/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.SmoothPolygon
import Mathlib.Algebra.Field.Periodic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath
import TauCeti.Topology.Circle.UniformMesh

/-!
# Smooth approximation of compact families by sampled geodesic polygons

For a compact set of loops in a Riemannian manifold, sample every loop on the same
mesh and interpolate with collared short geodesics. The compact set swept out
by the loops gives a common normal radius near their images. The smooth loops vary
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
  {r : ℝ} {U : Set M} (hU : IsOpen U) (hr : ∀ q ∈ U, IsNormalDomain I M q (ball 0 r))

/-- The angular coordinate of a real mesh index for a subdivision into `n` arcs. -/
private def meshAngle (n : ℕ) (t : ℝ) : ℝ :=
  t * (2 * π / n)

private theorem meshAngle_inv {n : ℕ} (hn : 0 < n) (t : ℝ) :
    meshAngle n (t / (2 * π / n)) = t := by
  rw [meshAngle, div_mul_cancel₀ _ (by positivity)]

/-- Sample a circle map at the vertices of the uniform mesh. -/
public def meshVertex (n : ℕ) (x : X) (k : ℤ) : M :=
  f x (Circle.exp (meshAngle n k))

/-- A sampled vertex is the original loop evaluated at the corresponding uniform mesh angle. -/
public theorem meshVertex_def (n : ℕ) (x : X) (k : ℤ) :
    meshVertex f n x k = f x (Circle.exp (k * (2 * π / n))) :=
  (rfl)

private theorem meshAngle_natCast_succ (n k : ℕ) :
    meshAngle n (↑((k : ℤ) + 1) : ℝ) = meshAngle n (↑(k + 1) : ℝ) := by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]

private theorem meshVertex_periodic {n : ℕ} (hn : 0 < n) (x : X) :
    Periodic (meshVertex f n x) (n : ℤ) := by
  have hperiod : 2 * π / (2 * π / (n : ℝ)) = n := by
    field_simp
  have hp := Circle.periodic_exp.mul_const' (2 * π / (n : ℝ))
  rw [hperiod] at hp
  intro k
  rw [meshVertex_def, meshVertex_def, Int.cast_add, Int.cast_natCast]
  exact congrArg (f x) (hp (k : ℝ))

variable {n : ℕ}
  (hqmem : ∀ x k, meshVertex f n x k ∈ U)
  (hq : ∀ x k, dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < r)

include hU hr hqmem hq in
/-- A family of smooth polygons, expressed in the real angular coordinate of the circle. -/
private def sampledSmoothAngle : C(X × ℝ, M) where
  toFun p := smoothGeodesicPolygon I r (meshVertex f n p.1) (p.2 / (2 * π / n))
  continuous_toFun := by
    have hc (k : ℤ) : Continuous (fun x ↦ meshVertex f n x k) :=
      (continuous_eval_const (Circle.exp (meshAngle n k))).comp f.continuous
    have htime : Continuous (fun p : X × ℝ ↦ (p.1, p.2 / (2 * π / n))) :=
      continuous_fst.prodMk (continuous_snd.div_const _)
    exact (continuous_smoothGeodesicPolygon hU hr hqmem hq hc).comp htime

private theorem sampledSmoothAngle_apply (x : X) (t : ℝ) :
    sampledSmoothAngle f hU hr hqmem hq (x, t) =
      smoothGeodesicPolygon I r (meshVertex f n x) (t / (2 * π / n)) :=
  rfl

private theorem sampledSmoothAngle_periodic (hn : 0 < n) (x : X) :
    Periodic (fun t ↦ sampledSmoothAngle f hU hr hqmem hq (x, t)) (2 * π) := by
  have hperiod : (n : ℝ) * (2 * π / n) = 2 * π := by
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  simpa only [sampledSmoothAngle_apply, Int.cast_natCast, hperiod] using
    (smoothGeodesicPolygon_periodic (I := I) (r := r)
      (meshVertex_periodic f hn x)).div_const (2 * π / n)

private theorem sampledSmoothAngle_factorsThrough (hn : 0 < n) :
    FactorsThrough (sampledSmoothAngle f hU hr hqmem hq) (Prod.map (id : X → X) Circle.exp) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  simp only [Prod.map_apply, id_eq, Prod.mk.injEq, Circle.exp_eq_exp] at h
  obtain ⟨rfl, k, rfl⟩ := h
  simpa only [zsmul_eq_mul] using ((sampledSmoothAngle_periodic f hU hr hqmem hq hn x).zsmul k) t

/-- The continuous family of collared geodesic polygons through the uniform mesh samples. -/
public def sampledSmoothFamily (hn : 0 < n) : C(X, C(Circle, M)) :=
  ContinuousMap.curry (Topology.IsQuotientMap.lift
    (f := (ContinuousMap.id X).prodMap ⟨Circle.exp, Circle.exp.continuous⟩)
    Circle.isQuotientMap_prodMap_id_exp (sampledSmoothAngle f hU hr hqmem hq)
    (sampledSmoothAngle_factorsThrough f hU hr hqmem hq hn))

/-- In the real angular coordinate, the sampled family follows the collared polygon at the
mesh time corresponding to that angle. -/
public theorem sampledSmoothFamily_exp (hn : 0 < n) (x : X) (t : ℝ) :
    sampledSmoothFamily f hU hr hqmem hq hn x (Circle.exp t) =
      smoothGeodesicPolygon I r (meshVertex f n x) (t / (2 * π / n)) := by
  calc
    _ = sampledSmoothAngle f hU hr hqmem hq (x, t) := by
      rw [sampledSmoothFamily, ContinuousMap.curry_apply]
      simpa using DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp
        (f := (ContinuousMap.id X).prodMap ⟨Circle.exp, Circle.exp.continuous⟩)
        Circle.isQuotientMap_prodMap_id_exp (sampledSmoothAngle f hU hr hqmem hq)
        (sampledSmoothAngle_factorsThrough f hU hr hqmem hq hn)) (x, t)
    _ = _ := sampledSmoothAngle_apply f hU hr hqmem hq x t

/-- Each polygon agrees with its input loop at every uniform mesh vertex. -/
public theorem sampledSmoothFamily_vertex (hn : 0 < n) (x : X) (k : ℤ) :
    sampledSmoothFamily f hU hr hqmem hq hn x (Circle.exp (k * (2 * π / n))) =
      f x (Circle.exp (k * (2 * π / n))) := by
  rw [sampledSmoothFamily_exp]
  rw [mul_div_cancel_right₀ _ (by positivity : 2 * π / (n : ℝ) ≠ 0),
    smoothGeodesicPolygon_intCast, meshVertex_def]

/-- Each sampled polygon is smooth in the real angular coordinate. -/
public theorem contMDiff_sampledSmoothFamily (hn : 0 < n) (x : X) :
    ContMDiff 𝓘(ℝ) I ∞ (sampledSmoothFamily f hU hr hqmem hq hn x ∘ Circle.exp) := by
  convert (contMDiff_smoothGeodesicPolygon (fun k ↦ hr _ (hqmem x k)) (hq x)).comp
    ((contDiff_id.div_const (2 * π / n)).contMDiff) using 1
  ext t
  exact sampledSmoothFamily_exp f hU hr hqmem hq hn x t

/-- The length of each sampled polygon over one angular period is the sum of its side lengths. -/
public theorem pathELength_sampledSmoothFamily (hn : 0 < n) (x : X) :
    pathELength I (sampledSmoothFamily f hU hr hqmem hq hn x ∘ Circle.exp) 0 (2 * π) =
      ∑ i : Fin n, edist (meshVertex f n x i.val) (meshVertex f n x ((i.val : ℤ) + 1)) := by
  let σ : ℝ → ℝ := fun t ↦ t / (2 * π / n)
  have hσ : ContDiff ℝ ∞ σ := contDiff_id.div_const _
  have hmono : Monotone σ := fun _ _ hab ↦ div_le_div_of_nonneg_right hab (by positivity)
  have h₀ : σ 0 = 0 := zero_div _
  have h₁ : σ (2 * π) = n := by
    dsimp [σ]
    field_simp
  have heq : EqOn (sampledSmoothFamily f hU hr hqmem hq hn x ∘ Circle.exp)
      (smoothGeodesicPolygon I r (meshVertex f n x) ∘ σ) (Icc 0 (2 * π)) :=
    fun t _ ↦ sampledSmoothFamily_exp f hU hr hqmem hq hn x t
  have hnorm : ∀ k, IsNormalDomain I M (meshVertex f n x k) (ball 0 r) := fun k ↦ hr _ (hqmem x k)
  have hpoly := contMDiff_smoothGeodesicPolygon hnorm (hq x)
  rw [pathELength_congr heq, pathELength_comp_of_monotoneOn
    (by positivity : 0 ≤ 2 * π) (hmono.monotoneOn _)
    (hσ.differentiable (by simp)).differentiableOn
    (hpoly.mdifferentiable (by simp)).mdifferentiableOn,
    h₀, h₁]
  exact pathELength_smoothGeodesicPolygon hnorm (hq x) n

private theorem pathELength_sampledSmoothFamily_le (hn : 0 < n) (x : X)
    (hf : ContMDiff 𝓘(ℝ) I 1 (f x ∘ Circle.exp)) :
    pathELength I (sampledSmoothFamily f hU hr hqmem hq hn x ∘ Circle.exp) 0 (2 * π) ≤
      pathELength I (f x ∘ Circle.exp) 0 (2 * π) := by
  let τ : Fin (n + 1) → ℝ := fun i ↦ meshAngle n i.val
  have hτ (i : Fin n) : τ i.castSucc ≤ τ i.succ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.le_succ i.val
  have h₀ : τ 0 = 0 := by simp [τ, meshAngle]
  have h₁ : τ (Fin.last n) = 2 * π := by
    dsimp [τ, meshAngle]
    field_simp
  rw [pathELength_sampledSmoothFamily f hU hr hqmem hq hn,
    ← h₀, ← h₁, ← sum_pathELength_eq (I := I) (γ := f x ∘ Circle.exp) τ hτ]
  apply Finset.sum_le_sum
  intro i _
  have hstart : (f x ∘ Circle.exp) (τ i.castSucc) = meshVertex f n x i.val := by
    simp only [comp_apply, τ, meshVertex, Fin.val_castSucc, Int.cast_natCast]
  have hend : (f x ∘ Circle.exp) (τ i.succ) = meshVertex f n x ((i.val : ℤ) + 1) := by
    simp only [comp_apply, τ, meshVertex, Fin.val_succ, meshAngle_natCast_succ]
  rw [← hstart, ← hend]
  exact IsRiemannianManifold.edist_le_pathELength (I := I) hf.contMDiffOn (hτ i)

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
    dist (sampledSmoothFamily f hU hr hqmem hq hn x z) (f x z) < 2 * ε := by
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
      have hd := dist_smoothGeodesicPolygon_le (fun k ↦ hr _ (hqmem x k)) (hq x) hu
      rw [dist_comm _ (meshVertex f n x k)] at h₁
      exact (add_lt_add (hd.trans_lt h₂) h₁).trans_eq (two_mul ε).symm)

public section

/-- Every sufficiently fine uniform subdivision of a compact set of loops in a Riemannian
manifold gives a continuous family of smooth loops.
These loops agree with the original family at the samples, are uniformly close in the
sup distance, and are homotopic to the original family relative to the samples.
The approximation of each `C¹` input loop has length no greater than the input. -/
theorem exists_smoothLoopFamily_dist_lt_homotopicRel (hf : IsCompact (range f)) {ε : ℝ}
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
        (Set.univ ×ˢ range (fun k : ℤ ↦ Circle.exp (k * (2 * π / n)))) ∧
      ∃ (r : ℝ) (U : Set M) (hU : IsOpen U)
        (hr : ∀ q ∈ U, IsNormalDomain I M q (ball 0 r))
        (hqmem : ∀ x k, meshVertex f n x k ∈ U)
        (hq : ∀ x k, dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < r)
        (hnpos : 0 < n), g = sampledSmoothFamily f hU hr hqmem hq hnpos := by
  let K := (fun p : C(Circle, M) × Circle ↦ p.1 p.2) '' (range f ×ˢ (univ : Set Circle))
  have hK : IsCompact K := (hf.prod isCompact_univ).image continuous_eval
  obtain ⟨ρ, hρ, U, hU, hKU, hnorm⟩ :=
    hK.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I)
  have hmem (x : X) (z : Circle) : f x z ∈ U :=
    hKU ⟨(f x, z), ⟨mem_range_self x, mem_univ z⟩, rfl⟩
  let η := min (ε / 3) (ρ / 3)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN, hmesh⟩ := hf.exists_fine_circle_mesh hη
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  have hnpos := hN.trans_le hn
  have hηρ : η ≤ ρ / 3 := min_le_right _ _
  have hηε : η ≤ ε / 3 := min_le_left _ _
  have hmesh' (x : X) (k : ℤ) {t : ℝ} (ht : t ∈ Icc (k : ℝ) (k + 1)) :
      dist (f x (Circle.exp (meshAngle n t))) (meshVertex f n x k) < η :=
    hmesh n hn (f x) (mem_range_self x) k ht
  have hqmem (x : X) (k : ℤ) : meshVertex f n x k ∈ U := hmem x _
  have hq (x : X) (k : ℤ) : dist (meshVertex f n x k) (meshVertex f n x (k + 1)) < ρ :=
    (dist_meshVertex_lt f hmesh' x k).trans (by linarith)
  let g := sampledSmoothFamily f hU hnorm hqmem hq hnpos
  have hclose (x : X) (z : Circle) : dist (g x z) (f x z) < 2 * η :=
    dist_sampledSmoothFamily_lt f hU hnorm hqmem hq hnpos hmesh' x z
  have hsup (x : X) : dist (g x) (f x) ≤ 2 * η :=
    (ContinuousMap.dist_le (by positivity)).2 fun z ↦ (hclose x z).le
  have hvert (x : X) (k : ℤ) : g x (Circle.exp (k * (2 * π / n))) =
      f x (Circle.exp (k * (2 * π / n))) := by
    exact sampledSmoothFamily_vertex f hU hnorm hqmem hq hnpos x k
  refine ⟨g, contMDiff_sampledSmoothFamily f hU hnorm hqmem hq hnpos,
    fun x ↦ (hsup x).trans_lt (by linarith), hvert,
    pathELength_sampledSmoothFamily_le f hU hnorm hqmem hq hnpos, ?_,
    ⟨ρ, U, hU, hnorm, hqmem, hq, hnpos, rfl⟩⟩
  apply homotopicRel_of_forall_edist_lt (fun p ↦ hnorm (f.uncurry p) (hmem p.1 p.2))
  · rintro ⟨x, z⟩
    rw [edist_lt_ofReal, ContinuousMap.uncurry_apply, ContinuousMap.uncurry_apply, dist_comm]
    exact (hclose x z).trans (by linarith)
  · rintro ⟨x, z⟩ ⟨-, k, rfl⟩
    exact (hvert x k).symm

/-- Every compact set of loops in a Riemannian manifold admits a finite net
of smooth loops in the sup distance. -/
theorem exists_finite_smoothLoop_net {K : Set C(Circle, M)} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s : Set C(Circle, M), s.Finite ∧
      (∀ g ∈ s, ContMDiff 𝓘(ℝ) I ∞ (g ∘ Circle.exp)) ∧
      ∀ l ∈ K, ∃ g ∈ s, dist l g < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(K, C(Circle, M)) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨N, -, hN⟩ :=
    exists_smoothLoopFamily_dist_lt_homotopicRel (I := I) F
      (isCompact_range F.continuous) (half_pos hε)
  obtain ⟨g, hsmooth, hclose, -, -, -, -⟩ := hN N le_rfl
  obtain ⟨s, hs, hfinite, hcover⟩ :=
    (isCompact_range g.continuous).finite_cover_balls (half_pos hε)
  refine ⟨s, hfinite, fun c hc ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hs hc
    exact hsmooth x
  · let y : K := ⟨l, hl⟩
    obtain ⟨c, hc, hdist⟩ := mem_iUnion₂.1 (hcover (mem_range_self y))
    exact ⟨c, hc, (dist_triangle _ (g y) _).trans_lt (by
      rw [dist_comm l]
      exact (add_lt_add (hclose y) (mem_ball.1 hdist)).trans_eq (add_halves ε))⟩

end

end TauCeti.Manifold
