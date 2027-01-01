/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Smoothing
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Topology
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Time
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Bending.Cylinder

/-!
# Relative smoothing of isotopies of positive scalar curvature metrics

On a closed manifold a compact family of isotopies admits a simultaneous smoothing in time.
The endpoints are unchanged and each path remains fixed wherever it was constant in time.
The straight homotopy from the given paths to the smooth ones has a common positive scalar
curvature bound, and can be kept within any prescribed open neighbourhood of the original
graph in the chart C² topology.

The smooth cylinder metrics witnessing joint smoothness have slices of positive scalar
curvature. To make the cylinders themselves have positive scalar curvature, we use
`ContMDiffRiemannianMetric.scalarCurvature_compTime_of_forall_inner_eq_cylinder`.
At constant speed `c` the discrepancy between cylinder and slice scalar curvature is
multiplied by `c²`. It vanishes on the product tails, so a bound on a compact slab suffices.

`Continuous.exists_pos_le_scalarCurvature_cylinder_of_isotopy` produces the slowed cylinders
with a common positive scalar gap. They are continuous in the auxiliary parameter and the
speed. We retain the long interval `[0, 1/c]` so that the metric stays exactly `g₀ + dt²`
wherever the input isotopy was stationary.

## References

* S. Stolz, *Positive scalar curvature: constructions and obstructions*, arXiv:2202.05904,
  for isotopies and concordances of metrics of positive scalar curvature.
-/

public section

open Bundle ContMDiffRiemannianMetric Set
open scoped ContDiff Manifold TauCeti.MetricC2

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {P : Type*} [TopologicalSpace P] [CompactSpace P]

local notation "Metrics" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "Cylinders" => ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) ∞ (E × ℝ)
  (fun q : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) q)

/-- A compact family of isotopies admits a smoothing relative to the endpoints and to the
spatial points fixed by each path. The straight homotopy stays in the open neighbourhood
`W` of the graph and has scalar curvature at least `ε > 0` uniformly in both parameters,
time and position. The metric `G p` records the smooth path at parameter `p` on the cylinder. -/
theorem Continuous.exists_smoothMetricPath_pos_le_scalarCurvature
    {γ : P × unitInterval → Metrics} (hγ : Continuous γ)
    (hpos : ∀ z, (γ z).HasPositiveScalarCurvature)
    {W : Set ((P × unitInterval) × Metrics)} (hW : IsOpen W) (hmem : ∀ z, (z, γ z) ∈ W) :
    ∃ (g : P × ℝ → Metrics) (G : P → Cylinders), Continuous g ∧ Continuous G ∧
      (∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q) ∧
      (∀ p t, t ≤ 0 → g (p, t) = γ (p, 0)) ∧ (∀ p t, 1 ≤ t → g (p, t) = γ (p, 1)) ∧
      (∀ p x, (∀ t, (γ (p, t)).inner x = (γ (p, 0)).inner x) →
        ∀ t, (g (p, t)).inner x = (γ (p, 0)).inner x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : P × unitInterval, ∀ v,
        (z, (γ z).convexCombination (g (z.1, z.2)) v) ∈ W ∧
        ∀ x, ε ≤ ((γ z).convexCombination (g (z.1, z.2)) v).scalarCurvature x := by
  have hopen := isOpen_setOf_hasPositiveScalarCurvature_chartC2 (I := I) (M := M)
  obtain ⟨g, G, hg, hG, hi, hl, hr, hfix, h⟩ :=
    hγ.exists_smoothMetricPath_mem (hW.inter (hopen.preimage continuous_snd))
      fun z ↦ ⟨hmem z, hpos z⟩
  let F (q : (P × unitInterval) × unitInterval) :=
    (γ q.1).convexCombination (g (q.1.1, q.1.2)) q.2
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨ε, hε, hbound⟩ := (isCompact_range hc).exists_pos_forall_le_scalarCurvature_chartC2
    (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2).2)
  exact ⟨g, G, hg, hG, hi, hl, hr, hfix, ε, hε, fun z v ↦
    ⟨(h z v).1, hbound _ (mem_range_self (f := F) (z, v))⟩⟩

open Filter Topology

/-- For a compact family of paths with constant ends, the scalar curvature of the cylinder
traversed at speed `c` differs from that of the corresponding slice by at most `c² C`.
The bound holds for all real times and speeds. No curvature sign is required. -/
theorem Continuous.exists_bound_abs_scalarCurvature_compTime_mul_sub
    {g : P × ℝ → Metrics} {G : P → Cylinders} (hG : Continuous G)
    (hi : ∀ p q, (G p).inner q = (g (p, q.2)).cylinder.inner q)
    (hl : ∀ p t, t ≤ 0 → g (p, t) = g (p, 0))
    (hr : ∀ p t, 1 ≤ t → g (p, t) = g (p, 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) p x t,
      |((G p).compTime (φ := (c * ·)) (contDiff_const.mul contDiff_id)).scalarCurvature (x, t) -
        (g (p, c * t)).scalarCurvature x| ≤ c ^ 2 * C := by
  let D (q : P × M × ℝ) :=
    |(G q.1).scalarCurvature q.2 - (g (q.1, q.2.2)).scalarCurvature q.2.1|
  -- At zero speed the cylinder is the product over the slice at the chosen time.
  have hfrozen : Continuous fun q : P × M × ℝ ↦ (g (q.1, q.2.2)).cylinder := by
    refine (continuous_compTime_affine 2 (hG.comp continuous_fst) continuous_snd.snd
      (continuous_const (y := 0))).congr fun q ↦ ?_
    ext ⟨x, t⟩
    simp only [Function.comp_apply, compTime_inner, hi, zero_mul, add_zero]
    rw [cylinder_inner_mk _ x q.2.2 t]
  have hd : Continuous D :=
    ((continuous_scalarCurvature_chartC2.comp (hG.prodMap continuous_id)).sub
      ((continuous_scalarCurvature_chartC2.comp (hfrozen.prodMk continuous_snd)).congr
        fun q ↦ scalarCurvature_cylinder _ q.2)).abs
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_univ.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).bddAbove_image hd.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun c p x t ↦ ?_⟩
  have hderiv₂ : iteratedDeriv 2 (fun t : ℝ ↦ c * t) t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_mul_id' c, deriv_const]
  rw [scalarCurvature_compTime_of_forall_inner_eq_cylinder (g := fun s ↦ g (p, s))
    (hi p) _ (Module.finBasis ℝ E) BoundarylessManifold.isInteriorPoint,
    deriv_const_mul_id' c, hderiv₂]
  have halg (a b : ℝ) : c ^ 2 * a + (1 - c ^ 2) * b - b = c ^ 2 * (a - b) := by ring
  rw [zero_mul, sub_zero, halg, abs_mul, abs_of_nonneg (sq_nonneg c)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
  by_cases ht : c * t ∈ Icc (0 : ℝ) 1
  · exact (hC (mem_image_of_mem D (x := (p, x, c * t)) ⟨trivial, trivial, ht⟩)).trans
      (le_max_right _ _)
  -- Outside the closed slab the cylinder is locally a product.
  have he : ∀ᶠ q : M × ℝ in 𝓝 (x, c * t), (G p).inner q = (g (p, c * t)).cylinder.inner q := by
    rcases not_and_or.mp ht with h | h
    · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds (not_le.mp h))]
        with q hq
      rw [hi, hl p _ (le_of_lt hq), hl p _ (not_le.mp h).le]
    · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds (not_le.mp h))]
        with q hq
      rw [hi, hr p _ (le_of_lt hq), hr p _ (not_le.mp h).le]
  rw [scalarCurvature_eq_of_eventually_inner_eq he, scalarCurvature_cylinder, sub_self, abs_zero]
  exact le_max_left _ _

/-- **Simultaneous slowing of isotopies.** For a compact family of continuous isotopies on
a closed manifold there are smooth cylinder metrics depending continuously on the speed and
the parameter. For all sufficiently small positive speeds `c` they have a common positive
scalar gap and the prescribed product ends outside `[0, 1/c]`. At every spatial point where
an isotopy is fixed, the corresponding cylinder has the product inner product at all times. -/
theorem Continuous.exists_pos_le_scalarCurvature_cylinder_of_isotopy
    {γ : P × unitInterval → Metrics} (hγ : Continuous γ)
    (hpos : ∀ z, (γ z).HasPositiveScalarCurvature) :
    ∃ F : ℝ × P → Cylinders, Continuous F ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p, ∀ q : M × ℝ,
        δ ≤ (F (c, p)).scalarCurvature q ∧
        (q.2 ≤ 0 → (F (c, p)).inner q = (γ (p, 0)).cylinder.inner q) ∧
        (c⁻¹ ≤ q.2 → (F (c, p)).inner q = (γ (p, 1)).cylinder.inner q) ∧
        ((∀ t, (γ (p, t)).inner q.1 = (γ (p, 0)).inner q.1) →
          (F (c, p)).inner q = (γ (p, 0)).cylinder.inner q) := by
  obtain ⟨g, G, -, hG, hi, hl, hr, hfix, ε, hε, hb⟩ :=
    hγ.exists_smoothMetricPath_pos_le_scalarCurvature hpos isOpen_univ fun _ ↦ trivial
  have hslice (p : P) (t : ℝ) (x : M) : ε ≤ (g (p, t)).scalarCurvature x := by
    have h (s : unitInterval) : ε ≤ (g (p, s)).scalarCurvature x := by
      simpa only [convexCombination_one] using (hb (p, s) 1).2 x
    rcases le_total t 0 with ht | ht
    · rw [hl p t ht, ← hl p 0 le_rfl]
      exact h 0
    rcases le_total 1 t with ht' | ht'
    · rw [hr p t ht', ← hr p 1 le_rfl]
      exact h 1
    exact h ⟨t, ht, ht'⟩
  obtain ⟨C, -, hC⟩ := hG.exists_bound_abs_scalarCurvature_compTime_mul_sub hi
    (fun p t ht ↦ (hl p t ht).trans (hl p 0 le_rfl).symm)
    (fun p t ht ↦ (hr p t ht).trans (hr p 1 le_rfl).symm)
  let F (z : ℝ × P) := (G z.2).compTime (φ := (z.1 * ·)) (contDiff_const.mul contDiff_id)
  have hF : Continuous F := by
    refine (continuous_compTime_affine 2 (hG.comp (continuous_snd (X := ℝ)))
      (continuous_const (y := 0)) continuous_fst).congr fun z ↦ ?_
    ext q
    simp only [F, Function.comp_apply, compTime_inner, zero_add]
  refine ⟨F, hF, ε / 2, half_pos hε, ?_⟩
  have hs : ∀ᶠ c in 𝓝 (0 : ℝ), c ^ 2 * C < ε / 2 :=
    (continuousAt_id.pow 2 |>.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with c hs' hc
  have hc' : 0 < c := hc
  rintro p ⟨x, t⟩
  have he : (F (c, p)).inner (x, t) = (g (p, c * t)).cylinder.inner (x, t) := by
    simp only [F, compTime_inner, hi]
    exact cylinder_inner_mk _ _ _ _
  refine ⟨?_, fun ht ↦ ?_, fun ht ↦ ?_, fun hx ↦ ?_⟩
  · dsimp only [F]
    linarith [(abs_le.mp (hC c p x t)).1, hslice p (c * t) x]
  · rw [he, hl p _ (mul_nonpos_of_nonneg_of_nonpos hc'.le ht)]
  · rw [he, hr p (c * t) ((inv_le_iff_one_le_mul₀' hc').mp ht)]
  · rw [he]
    ext v w
    simp only [cylinder_inner, hfix p x hx]
