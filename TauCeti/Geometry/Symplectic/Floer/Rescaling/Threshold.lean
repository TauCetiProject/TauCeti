/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Geometry.Manifold.ContMDiff.AddSmul

/-!
# A uniform energy threshold for rescaled Floer solutions

To build the tree of spheres at a bubbling point `z₀` of a sequence of Floer solutions `uᵢ` in a
closed manifold `M`, one rescales the solutions at centres `zᵢ → z₀` by scales `εᵢ → 0⁺` to the
maps `v ↦ uᵢ(zᵢ + εᵢ v)`, which solve the Floer equation for the rescaled perturbation
`εᵢ K(zᵢ + εᵢ v)` and the structures `J(zᵢ + εᵢ v, ·)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_rescale_iff`), and looks for the
points where the rescaled maps bubble in turn. With the soft rescaling of McDuff and Salamon
(`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`) the scales are
chosen so that a fixed part of the energy lies in the unit disc, and the point is that every
bubbling point of the rescaled maps absorbs a definite amount of energy, independent of where in
the plane of the rescaled maps it lies. This file proves that, and deduces that the softly
rescaled maps can only bubble in the closed unit disc.

* **The uniform threshold** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_rescale`).
  There is a threshold `δ > 0`, depending only on the data near `(p₀, z₀)`, with the following
  property. If the energy densities of the rescaled maps blow up along points `wᵢ → w₀`, then
  for every `r > 0` the disc `B_r(w₀)` eventually carries rescaled energy at least `δ`, whatever
  `w₀`. The energy densities blow up at `wᵢ` exactly when those of the maps recentred at
  `zᵢ + εᵢ w₀` blow up at `wᵢ - w₀`, and the data of the recentred maps form one family over the
  parameters `((p, z), ε)` near `((p₀, z₀), 0)`, on the fixed window of the closed unit disc. So
  the threshold is that of energy concentration for this family over a compact parameter window
  (`IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball`),
  which depends neither on `w₀` nor on the centres and scales.
* **No bubbling outside the unit disc** (in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_pos_forall_exists_eventually_floerEnergyDensity_rescale_le`). If
  eventually the energy of `uᵢ` on `Ω` outside the disc `B_{εᵢ}(zᵢ)` is less than this threshold,
  as the soft rescaling arranges when the mass at `z₀` minus the energy kept in the unit disc is
  small, then near every point `w₀` with `‖w₀‖ > 1` the rescaled energy densities
  `εᵢ² ρᵢ(zᵢ + εᵢ v)` are eventually bounded. The disc `B_r(w₀)` with `r = ‖w₀‖ - 1` is carried by
  the rescaling into `Ω` outside `B_{εᵢ}(zᵢ)`, where there is not enough energy for a bubble.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (the soft rescaling at a bubbling point,
  Proposition 4.7.1) and Section 5.3 (the bubbles of the softly rescaled curves in the proof of
  Gromov compactness, Theorem 5.3.1).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The rescaled family -/

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Rescaling at centres and scales near `(z₀, 0)` keeps the closed unit disc in a neighbourhood
`C × D` of `(p₀, z₀)`: there is `η > 0` such that for every parameter `((p, z), ε)` within `η` of
`((p₀, z₀), 0)` and every `v` in the closed unit disc, `(p, z + ε v) ∈ C × D`, and `|ε| ≤ 1`. -/
private theorem exists_pos_forall_closedBall_rescale_mem {C : Set P} {D : Set (ℝ × ℝ)} {p₀ : P}
    {z₀ : ℝ × ℝ} (hC : C ∈ 𝓝 p₀) (hD : D ∈ 𝓝 z₀) :
    ∃ η > 0, ∀ q ∈ closedBall ((p₀, z₀), (0 : ℝ)) η, ∀ v ∈ closedBall (0 : ℝ × ℝ) 1,
      (q.1.1, q.1.2 + q.2 • v) ∈ C ×ˢ D ∧ |q.2| ≤ 1 := by
  obtain ⟨η, hη, h⟩ := nhds_basis_closedBall.eventually_iff.1 <|
    (isCompact_closedBall (0 : ℝ × ℝ) 1).eventually_forall_of_forall_eventually
      (x₀ := ((p₀, z₀), (0 : ℝ))) (P := fun q v ↦ (q.1.1, q.1.2 + q.2 • v) ∈ C ×ˢ D) fun v _ ↦
      (by fun_prop : Continuous fun q : ((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) ↦
        (q.1.1.1, q.1.1.2 + q.1.2 • q.2)).continuousAt (x := (((p₀, z₀), 0), v)) |>.eventually_mem
          (by simpa using prod_mem_nhds hC hD)
  refine ⟨min η 1, lt_min hη one_pos, fun q hq v hv ↦
    ⟨h (closedBall_subset_closedBall (min_le_left _ _) hq) v hv, ?_⟩⟩
  have hq' : dist q ((p₀, z₀), (0 : ℝ)) ≤ 1 := (mem_closedBall.1 hq).trans (min_le_right _ _)
  rw [Prod.dist_eq] at hq'
  simpa [Real.dist_eq] using (le_max_right _ _).trans hq'

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ P] in
/-- The structures `J_p(z + ε v)` of the rescaled maps form one family over the parameters
`((p, z), ε)`, as regular in the chart at `α` as the family `J_p(z)`, wherever `(p, z + ε v)`
lies in the open set on which `J_p(z)` is. -/
private theorem contDiffOn_almostComplexInChartAt_rescale {W : Set (P × (ℝ × ℝ))} {α : M}
    {n : WithTop ℕ∞}
    (hJ : ContDiffOn ℝ n (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ n (Floer.almostComplexInChartAt I α
        (uncurry fun (q : (P × (ℝ × ℝ)) × ℝ) (v : ℝ × ℝ) ↦ J q.1.1 (q.1.2 + q.2 • v)))
      ({qv : ((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) | (qv.1.1.1, qv.1.1.2 + qv.1.2 • qv.2) ∈ W} ×ˢ
        (extChartAt I α).target) := by
  have hg : ContDiff ℝ n fun q : (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E ↦
      ((q.1.1.1.1, q.1.1.1.2 + q.1.1.2 • q.1.2), q.2) := by fun_prop
  refine (hJ.comp hg.contDiffOn fun _ hq ↦ hq).congr fun ⟨⟨q, v⟩, x⟩ _ ↦ ?_
  simp only [Function.comp_apply, Floer.almostComplexInChartAt_uncurry]
  exact Floer.almostComplexInChartAt_comp (f := fun v ↦ q.1.2 + q.2 • v) (v, x)

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The rescaled Hamiltonians `ε K_p(z + ε v)` form one family over the parameters `((p, z), ε)`,
whose Hamiltonian vector fields are as regular in the chart at `α` as those of `K_p(z)`, wherever
`(p, z + ε v)` lies in the open set on which those of `K_p(z)` are. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_rescale {K : P → ℝ × ℝ → M → ℝ}
    {W : Set (P × (ℝ × ℝ))} {α : M} {n : WithTop ℕ∞}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (uncurry K))
      (W ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α
        (uncurry fun (q : (P × (ℝ × ℝ)) × ℝ) (v : ℝ × ℝ) (x : M) ↦
          q.2 * K q.1.1 (q.1.2 + q.2 • v) x))
      ({qv : ((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) | (qv.1.1.1, qv.1.1.2 + qv.1.2 • qv.2) ∈ W} ×ˢ
        (extChartAt I α).target) := by
  have hg : ContDiff ℝ n fun q : (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E ↦
      ((q.1.1.1.1, q.1.1.1.2 + q.1.1.2 • q.1.2), q.2) := by fun_prop
  refine ((contDiff_fst.fst.snd.contDiffOn).smul
    (hX.comp hg.contDiffOn fun _ hq ↦ hq)).congr fun ⟨⟨q, v⟩, x⟩ _ ↦ ?_
  rw [hamiltonianVectorFieldInChartAt_uncurry, hamiltonianVectorFieldInChartAt_rescale]
  simp only [Pi.smul_apply', Function.comp_apply, hamiltonianVectorFieldInChartAt_uncurry]

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- A bound on the pushforward of a Hamiltonian vector field persists for the Hamiltonian
multiplied by a constant of absolute value at most one. -/
private theorem norm_mvfderiv_hamiltonianVectorField_const_mul_le {e : M → F} {f : M → ℝ}
    {t B : ℝ} (ht : |t| ≤ 1) {x : M}
    (h : ‖mvfderiv I e x (ω.hamiltonianVectorField f x)‖ ≤ B) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField (fun y ↦ t * f y) x)‖ ≤ B := by
  have hX : ω.hamiltonianVectorField (fun y ↦ t * f y) x = t • ω.hamiltonianVectorField f x :=
    ω.hamiltonianVectorField_const_smul (f := f) t x
  rw [hX, map_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans h

/-- Rescaled discs shrink to the limit of their centres: if `zᵢ → z₀` and `εᵢ → 0`, then for every
`R` and every neighbourhood `U` of `z₀`, eventually `zᵢ + εᵢ v ∈ U` for all `v` with `‖v‖ ≤ R`. -/
private theorem eventually_forall_closedBall_add_smul_mem {ι : Type*} {l : Filter ι}
    {z : ι → ℝ × ℝ} {ε : ι → ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z l (𝓝 z₀))
    (hε : Tendsto ε l (𝓝 0)) (R : ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 z₀) :
    ∀ᶠ i in l, ∀ v ∈ closedBall (0 : ℝ × ℝ) R, z i + ε i • v ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  have h : Tendsto (fun i ↦ dist (z i) z₀ + |ε i| * R) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hz).add (hε.abs.mul_const R)
  filter_upwards [h.eventually (gt_mem_nhds hρ)] with i hi v hv
  refine hρU (mem_ball.2 (lt_of_le_of_lt ?_ hi))
  calc dist (z i + ε i • v) z₀ ≤ dist (z i) z₀ + ‖ε i • v‖ := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
        exact norm_add_le _ _
    _ ≤ dist (z i) z₀ + |ε i| * R := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        simpa using hv

omit [CompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
/-- The energy density of a solution is continuous wherever the data are `C²` in the charts and the
solution is `C³`. -/
private theorem continuousOn_floerEnergyDensity_inter {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {p : P} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u Ω) :
    ContinuousOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (Ω ∩ {y | (p, y) ∈ W}) :=
  ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt
    (hΩ.inter (hW.preimage (by fun_prop))) ((hu.of_le (by norm_num)).mono inter_subset_left)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
      fun y hy ↦ ⟨hy.1.2, hy.2⟩)
    (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
      fun y hy ↦ ⟨hy.1.2, hy.2⟩)

/-! ### The uniform threshold -/

/-- **Energy concentration for the rescaled data on the unit disc.** The rescaled data
`J_p(z + ε v)`, `ε K_p(z + ε v)` form one family over the parameters `q = ((p, z), ε)`, and on a
closed ball of parameters about `((p₀, z₀), 0)`, which keeps the rescaled closed unit disc in
`C × D`, energy concentration
(`IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball`) holds for
it on the unit disc with a single threshold `δ`. -/
private theorem IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_rescale_disc
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} {p₀ : P}
    {z₀ : ℝ × ℝ} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hD : D ∈ 𝓝 z₀) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ η > 0, (∀ q ∈ closedBall ((p₀, z₀), (0 : ℝ)) η, ∀ v ∈ closedBall (0 : ℝ × ℝ) 1,
      (q.1.1, q.1.2 + q.2 • v) ∈ C ×ˢ D) ∧ ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄
      ⦃q : ι → (P × (ℝ × ℝ)) × ℝ⦄ ⦃u : ι → ℝ × ℝ → M⦄ ⦃w : ι → ℝ × ℝ⦄,
      (∀ i, q i ∈ closedBall ((p₀, z₀), (0 : ℝ)) η) →
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (ball 0 1)) →
      (∀ i, ∀ v ∈ ball (0 : ℝ × ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (q i).1.1 ((q i).1.2 + (q i).2 • v) (u i v))
        (ω.perturbedMFDeriv (fun v x ↦ (q i).2 * Ks (q i).1.1 ((q i).1.2 + (q i).2 • v) x)
          (fun v x ↦ (q i).2 * Kt (q i).1.1 ((q i).1.2 + (q i).2 • v) x) (u i) v).toLinearMap) →
      (∀ i, IntegrableOn (ω.floerEnergyDensity
        (fun v x ↦ (q i).2 * Ks (q i).1.1 ((q i).1.2 + (q i).2 • v) x)
        (fun v x ↦ (q i).2 * Kt (q i).1.1 ((q i).1.2 + (q i).2 • v) x) (u i)) (ball 0 1)) →
      Tendsto w l (𝓝 0) → Tendsto (fun i ↦ ω.floerEnergyDensity
        (fun v x ↦ (q i).2 * Ks (q i).1.1 ((q i).1.2 + (q i).2 • v) x)
        (fun v x ↦ (q i).2 * Kt (q i).1.1 ((q i).1.2 + (q i).2 • v) x) (u i) (w i)) l atTop →
      ∀ r > 0, ∀ᶠ i in l, δ ≤ ∫ v in ball 0 r ∩ ball 0 1, ω.floerEnergyDensity
        (fun v x ↦ (q i).2 * Ks (q i).1.1 ((q i).1.2 + (q i).2 • v) x)
        (fun v x ↦ (q i).2 * Kt (q i).1.1 ((q i).1.2 + (q i).2 • v) x) (u i) v := by
  obtain ⟨η, hη, hηCD⟩ := exists_pos_forall_closedBall_rescale_mem hC hD
  obtain ⟨δ, hδ, hconc⟩ := hω.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_ball
    (J := fun (q : (P × (ℝ × ℝ)) × ℝ) v ↦ J q.1.1 (q.1.2 + q.2 • v))
    (Ks := fun q v x ↦ q.2 * Ks q.1.1 (q.1.2 + q.2 • v) x)
    (Kt := fun q v x ↦ q.2 * Kt q.1.1 (q.1.2 + q.2 • v) x) he he_inj
    (W := {qv | (qv.1.1.1, qv.1.1.2 + qv.1.2 • qv.2) ∈ W}) (hW.preimage (by fun_prop))
    (isCompact_closedBall _ η) (isCompact_closedBall (0 : ℝ × ℝ) 1)
    (fun qv hqv ↦ hCDW (hηCD _ hqv.1 _ hqv.2).1)
    (fun α ↦ contDiffOn_almostComplexInChartAt_rescale (hJ α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXs α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_rescale (hXt α))
    (fun q hq v hv ↦ hJt _ (hηCD q hq v hv).1.1 _ (hηCD q hq v hv).1.2) hc
    (fun q hq v hv ↦ hJc _ (hηCD q hq v hv).1.1 _ (hηCD q hq v hv).1.2)
    (fun q hq v hv x ↦ norm_mvfderiv_hamiltonianVectorField_const_mul_le (hηCD q hq v hv).2
      (hBs _ (hηCD q hq v hv).1.1 _ (hηCD q hq v hv).1.2 x))
    (fun q hq v hv x ↦ norm_mvfderiv_hamiltonianVectorField_const_mul_le (hηCD q hq v hv).2
      (hBt _ (hηCD q hq v hv).1.1 _ (hηCD q hq v hv).1.2 x))
  exact ⟨η, hη, fun q hq v hv ↦ (hηCD q hq v hv).1, δ, hδ, fun ι l q u w hq hu hfl hint hw hblow ↦
    hconc isOpen_ball ball_subset_closedBall hq hu hfl hint (mem_ball_self one_pos) hw hblow⟩

/-- **The uniform threshold at the origin of the rescaled maps.** This is
`IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_rescale` for
`w₀ = 0` and discs of radius at most one: it is energy concentration for the rescaled data
`J_p(z + ε v)`, `ε K_p(z + ε v)`, as one family over the parameters `((p, z), ε)`, on the closed
unit disc. -/
private theorem IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_rescale_zero
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} {p₀ : P}
    {z₀ : ℝ × ℝ} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hD : D ∈ 𝓝 z₀) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃z : ι → ℝ × ℝ⦄ ⦃ε : ι → ℝ⦄ ⦃w : ι → ℝ × ℝ⦄, IsOpen Ω → z₀ ∈ Ω →
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) Ω) →
      (∀ i, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) y (u i y))
        (ω.perturbedMFDeriv (Ks (p i)) (Kt (p i)) (u i) y).toLinearMap) →
      Tendsto p l (𝓝 p₀) → Tendsto z l (𝓝 z₀) → Tendsto ε l (𝓝[>] 0) → Tendsto w l (𝓝 0) →
      Tendsto (fun i ↦ ε i ^ 2 *
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (z i + ε i • w i)) l atTop →
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in l, δ ≤ ∫ v in ball 0 r,
        ε i ^ 2 * ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (z i + ε i • v) := by
  obtain ⟨η, hη, hηCD, δ, hδ, hconc⟩ := hω.exists_pos_forall_eventually_le_setIntegral_rescale_disc
    he he_inj hW hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l Ω p u z ε w hΩ hz₀ hu hfl hp hz hε hw hblow r hr ↦ ?_⟩
  set ρ : ι → ℝ × ℝ → ℝ := fun i ↦ ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i)
  have hε0 : Tendsto ε l (𝓝 0) := tendsto_nhdsWithin_iff.1 hε |>.1
  -- The indices whose parameters `((pᵢ, zᵢ), εᵢ)` lie in the window, with `εᵢ > 0` and the
  -- rescaled closed unit disc in `Ω`; eventually every index is one of them.
  set S : Set ι := {i | ((p i, z i), ε i) ∈ closedBall ((p₀, z₀), (0 : ℝ)) η ∧ 0 < ε i ∧
    ∀ v ∈ closedBall (0 : ℝ × ℝ) 1, z i + ε i • v ∈ Ω}
  have hS : ∀ᶠ i in l, i ∈ S := by
    filter_upwards [((hp.prodMk_nhds hz).prodMk_nhds hε0).eventually (closedBall_mem_nhds _ hη),
      (tendsto_nhdsWithin_iff.1 hε).2,
      eventually_forall_closedBall_add_smul_mem hz hε0 1 (hΩ.mem_nhds hz₀)] with i h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have hSmem (i : S) : ((p i, z i), ε i) ∈ closedBall ((p₀, z₀), (0 : ℝ)) η ∧ 0 < ε i ∧
      ∀ v ∈ closedBall (0 : ℝ × ℝ) 1, z i + ε i • v ∈ Ω := i.property
  -- The energy densities of the rescaled maps are `εᵢ² ρᵢ(zᵢ + εᵢ v)`, continuous on the closed
  -- unit disc for the indices of `S`.
  have hdens (i : ι) : ω.floerEnergyDensity (fun v x ↦ ε i * Ks (p i) (z i + ε i • v) x)
      (fun v x ↦ ε i * Kt (p i) (z i + ε i • v) x) (fun v ↦ u i (z i + ε i • v)) =
        fun v ↦ ε i ^ 2 * ρ i (z i + ε i • v) :=
    funext fun _ ↦ ω.floerEnergyDensity_rescale
  have hint (i : S) : IntegrableOn (fun v ↦ ε i ^ 2 * ρ i (z i + ε i • v)) (ball 0 1) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_).mono_set
      ball_subset_closedBall
    refine continuousOn_const.mul ((continuousOn_floerEnergyDensity_inter hW hXs hXt hΩ
      (hu i)).comp (by fun_prop) fun v hv ↦ ⟨(hSmem i).2.2 v hv, ?_⟩)
    exact hCDW (hηCD _ (hSmem i).1 v hv)
  have key := hconc (ι := S) (l := l.comap (↑)) (q := fun i ↦ ((p i, z i), ε i))
    (u := fun i v ↦ u i (z i + ε i • v)) (w := fun i ↦ w i) (fun i ↦ (hSmem i).1)
    (fun i ↦ ((hu i).comp_add_smul (z i) (ε i)).mono fun v hv ↦
      (hSmem i).2.2 v (ball_subset_closedBall hv))
    (fun i v hv ↦ (ω.isComplexLinearMap_perturbedMFDeriv_rescale_iff (hSmem i).2.1.ne').2
      (hfl i _ ((hSmem i).2.2 v (ball_subset_closedBall hv))))
    (fun i ↦ by convert hint i using 1; exact hdens i)
    (hw.comp tendsto_comap) ((hblow.comp tendsto_comap).congr fun i ↦
      (congrFun (hdens i) (w i)).symm) r hr.1
  filter_upwards [eventually_comap.1 key, hS] with i hi hiS
  have h := hi ⟨i, hiS⟩ rfl
  rwa [inter_eq_left.2 (ball_subset_ball hr.2), hdens i] at h

/-- **A uniform energy threshold for rescaled Floer solutions.** Let `ω` be a nondegenerate
two-form on a compact boundaryless manifold `M`. Let the structures `J_p(z, x)` and the
Hamiltonian vector fields of `K_{s,p}` and `K_{t,p}` depend on a parameter `p` of a
finite-dimensional normed space `P`, and, read in the chart at every point, be jointly `C²` on
`W × (extChartAt I α).target` for an open set `W ⊆ P × (ℝ × ℝ)` containing `C × D`, where `C` and
`D` are neighbourhoods of `p₀` and of the domain point `z₀`. On `C × D` let the structures be tamed
by `ω` and uniformly tame with respect to an injective differentiable map `e : M → F` into a normed
space, such as the Whitney embedding, and let the pushforwards `d e (X_{K_{s,p}})`,
`d e (X_{K_{t,p}})` be at most `B`. There is a threshold `δ > 0` with the following property.

Let `uᵢ` be `C³` solutions of the Floer equation for `K_{pᵢ}` and `J_{pᵢ}` on an open set
`Ω ∋ z₀`, with parameters `pᵢ → p₀`, and rescale them at centres `zᵢ → z₀` by scales `εᵢ → 0⁺`.
If the energy densities `εᵢ² ρᵢ(zᵢ + εᵢ v)` of the rescaled maps `v ↦ uᵢ(zᵢ + εᵢ v)`, where
`ρᵢ` is the Floer energy density of `uᵢ`, blow up along points `wᵢ → w₀`, then for every `r > 0`,
eventually the disc `B_r(w₀)` carries rescaled energy at least `δ`:
`δ ≤ ∫_{B_r(w₀)} εᵢ² ρᵢ(zᵢ + εᵢ v) dv`, which is the energy of `uᵢ` on `B_{εᵢ r}(zᵢ + εᵢ w₀)`.

The threshold depends neither on `w₀` nor on the centres and scales: every bubbling point of the
rescaled maps, wherever it lies in their plane, absorbs at least `δ`. This is what lets the
bubbling analysis be iterated at the bubbling points of the rescaled maps. -/
theorem IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_rescale
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} {p₀ : P}
    {z₀ : ℝ × ℝ} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hD : D ∈ 𝓝 z₀) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃z : ι → ℝ × ℝ⦄ ⦃ε : ι → ℝ⦄ ⦃w : ι → ℝ × ℝ⦄ ⦃w₀ : ℝ × ℝ⦄, IsOpen Ω → z₀ ∈ Ω →
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) Ω) →
      (∀ i, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p i) y (u i y))
        (ω.perturbedMFDeriv (Ks (p i)) (Kt (p i)) (u i) y).toLinearMap) →
      Tendsto p l (𝓝 p₀) → Tendsto z l (𝓝 z₀) → Tendsto ε l (𝓝[>] 0) → Tendsto w l (𝓝 w₀) →
      Tendsto (fun i ↦ ε i ^ 2 *
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (z i + ε i • w i)) l atTop →
      ∀ r > 0, ∀ᶠ i in l, δ ≤ ∫ v in ball w₀ r,
        ε i ^ 2 * ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (z i + ε i • v) := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_eventually_le_setIntegral_rescale_zero he he_inj hW
    hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun ι l Ω p u z ε w w₀ hΩ hz₀ hu hfl hp hz hε hw hblow r hr ↦ ?_⟩
  set ρ : ι → ℝ × ℝ → ℝ := fun i ↦ ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i)
  have hε0 : Tendsto ε l (𝓝 0) := (tendsto_nhdsWithin_iff.1 hε).1
  -- Recentred at `zᵢ + εᵢ w₀`, the densities blow up along `wᵢ - w₀ → 0`.
  have hkey := h hΩ hz₀ hu hfl hp (by simpa using hz.add (hε0.smul_const w₀)) hε
    (by simpa using hw.sub_const w₀) (hblow.congr fun i ↦ by rw [smul_sub, add_add_sub_cancel])
    (min r 1) ⟨lt_min hr one_pos, min_le_right _ _⟩
  -- Eventually the rescaled disc `closedBall w₀ r` lies in `Ω ∩ D`, and `pᵢ ∈ C`.
  have hmem := eventually_forall_closedBall_add_smul_mem hz hε0 (‖w₀‖ + r)
    (inter_mem (hΩ.mem_nhds hz₀) hD)
  filter_upwards [hkey, hmem, hp.eventually hC] with i hi hmemi hpi
  have hin (v : ℝ × ℝ) (hv : v ∈ closedBall w₀ r) : z i + ε i • v ∈ Ω ∩ D := by
    refine hmemi v (mem_closedBall_zero_iff.2 ?_)
    calc ‖v‖ ≤ ‖w₀‖ + ‖v - w₀‖ := by simpa using norm_add_le w₀ (v - w₀)
      _ ≤ ‖w₀‖ + r := by gcongr; exact mem_closedBall_iff_norm.1 hv
  -- Translating the disc `B_{min r 1}(0)` to `B_{min r 1}(w₀)`.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have htrans : ∫ v in ball 0 (min r 1), ε i ^ 2 * ρ i (z i + ε i • w₀ + ε i • v) =
      ∫ v in ball w₀ (min r 1), ε i ^ 2 * ρ i (z i + ε i • v) := by
    have := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) w₀).setIntegral_preimage_emb
      (measurableEmbedding_addLeft w₀) (fun v ↦ ε i ^ 2 * ρ i (z i + ε i • v)) (ball w₀ (min r 1))
    rw [show (w₀ + ·) ⁻¹' ball w₀ (min r 1) = ball 0 (min r 1) by ext v; simp] at this
    simpa [smul_add, add_assoc] using this
  -- The rescaled densities are continuous and nonnegative on `closedBall w₀ r`.
  have hcont : ContinuousOn (fun v ↦ ε i ^ 2 * ρ i (z i + ε i • v)) (closedBall w₀ r) :=
    continuousOn_const.mul ((continuousOn_floerEnergyDensity_inter hW hXs hXt hΩ (hu i)).comp
      (by fun_prop) fun v hv ↦ ⟨(hin v hv).1, hCDW ⟨hpi, (hin v hv).2⟩⟩)
  have hnn : 0 ≤ᵐ[volume.restrict (ball w₀ r)] fun v ↦ ε i ^ 2 * ρ i (z i + ε i • v) :=
    (ae_restrict_iff' measurableSet_ball).2 <| .of_forall fun v hv ↦ mul_nonneg (sq_nonneg _)
      (floerEnergyDensity_nonneg hω (hJt _ hpi _ (hin v (ball_subset_closedBall hv)).2 _)
        (hfl i _ (hin v (ball_subset_closedBall hv)).1))
  calc δ ≤ ∫ v in ball 0 (min r 1), ε i ^ 2 * ρ i (z i + ε i • w₀ + ε i • v) := hi
    _ = ∫ v in ball w₀ (min r 1), ε i ^ 2 * ρ i (z i + ε i • v) := htrans
    _ ≤ ∫ v in ball w₀ r, ε i ^ 2 * ρ i (z i + ε i • v) :=
      setIntegral_mono_set ((hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall) hnn
        (ball_subset_ball (min_le_left _ _)).eventuallySubset

/-! ### No bubbling outside the unit disc -/

/-- **Softly rescaled Floer solutions do not bubble outside the closed unit disc.** Under the
hypotheses of
`IsNondegenerate.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_rescale`
there is a threshold `δ > 0` with the following property. Let `uₙ` be `C³` solutions of the Floer
equation for `K_{pₙ}` and `J_{pₙ}` on an open set `Ω ⊆ D` containing `z₀`, with integrable energy
densities `ρₙ` and parameters `pₙ → p₀`, and rescale them at centres `zₙ → z₀` by scales
`εₙ → 0⁺`. If eventually the energy of `uₙ` on `Ω` outside the disc `B_{εₙ}(zₙ)` is less than
`δ`, then every point `w₀` with `‖w₀‖ > 1` has a neighbourhood `B_r(w₀)` on which the energy
densities `εₙ² ρₙ(zₙ + εₙ v)` of the rescaled maps are eventually bounded.

The soft rescaling (`TauCeti.exists_setIntegral_ball_inter_eq_and_le_of_tendsto_setIntegral_ball`)
provides such centres and scales when the mass `m` at `z₀` and the part `a < m` of it kept in the
unit disc leave less than `δ` outside: the energy of `B_δ'(z₀) \ B_{εₙ}(zₙ)` tends to `m - a`
plus the energy of the limit on the punctured disc. So the bubbling points of the softly rescaled
maps lie in the closed unit disc. -/
theorem IsNondegenerate.exists_pos_forall_exists_eventually_floerEnergyDensity_rescale_le
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} {p₀ : P}
    {z₀ : ℝ × ℝ} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hD : D ∈ 𝓝 z₀) (hCDW : C ×ˢ D ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p z x)) {c B : ℝ}
    (hc : 0 < c)
    (hJc : ∀ p ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J p z x v))
    (hBs : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B)
    (hBt : ∀ p ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃z : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄, IsOpen Ω → z₀ ∈ Ω → Ω ⊆ D → (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      Tendsto p atTop (𝓝 p₀) → Tendsto z atTop (𝓝 z₀) → Tendsto ε atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop,
        ∫ y in Ω \ ball (z n) (ε n), ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y < δ) →
      ∀ w₀ : ℝ × ℝ, 1 < ‖w₀‖ → ∃ r > 0, ∃ A, ∀ᶠ n in atTop, ∀ v ∈ ball w₀ r,
        ε n ^ 2 * ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (z n + ε n • v) ≤ A := by
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_eventually_le_setIntegral_floerEnergyDensity_rescale
    he he_inj hW hC hD hCDW hJ hXs hXt hJt hc hJc hBs hBt
  refine ⟨δ, hδ, fun Ω p u z ε hΩ hz₀ hΩD hu hfl hint hp hz hε hE w₀ hw₀ ↦ ?_⟩
  set ρ : ℕ → ℝ × ℝ → ℝ := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)
  -- Otherwise the rescaled densities blow up along a subsequence at points `vₖ → w₀`.
  by_contra! hcon
  obtain ⟨φ, hφ, hφv⟩ := extraction_forall_of_frequently fun k : ℕ ↦
    hcon (1 / (k + 1)) Nat.one_div_pos_of_nat k
  choose v hv hvA using hφv
  have hvw : Tendsto v atTop (𝓝 w₀) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (mem_ball.1 (hv k)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hφt := hφ.tendsto_atTop
  -- Then the disc `B_{‖w₀‖ - 1}(w₀)` eventually carries rescaled energy at least `δ`.
  have hkey := h hΩ hz₀ (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k)) (hp.comp hφt) (hz.comp hφt)
    (hε.comp hφt) hvw (tendsto_atTop_mono (fun k ↦ (hvA k).le) tendsto_natCast_atTop_atTop)
    (‖w₀‖ - 1) (by linarith)
  obtain ⟨k, hk, hEk, hεk, hpk, hmemk⟩ := (hkey.and ((hφt.eventually hE).and
    ((hφt.eventually (tendsto_nhdsWithin_iff.1 hε).2).and ((hφt.eventually (hp.eventually hC)).and
      (eventually_forall_closedBall_add_smul_mem (hz.comp hφt)
        ((tendsto_nhdsWithin_iff.1 hε).1.comp hφt) (2 * ‖w₀‖)
        (hΩ.mem_nhds hz₀)))))).exists
  -- The rescaling carries `B_{‖w₀‖ - 1}(w₀)` into `Ω` outside `B_{εₙ}(zₙ)`.
  have hsub : MapsTo (fun y ↦ z (φ k) + ε (φ k) • y) (ball w₀ (‖w₀‖ - 1))
      (Ω \ ball (z (φ k)) (ε (φ k))) := by
    intro y hy
    have hy' : ‖y - w₀‖ < ‖w₀‖ - 1 := mem_ball_iff_norm.1 hy
    have hy₁ : 1 < ‖y‖ := by linarith [norm_sub_norm_le w₀ y, norm_sub_rev w₀ y]
    refine ⟨hmemk y (mem_closedBall_zero_iff.2 (by linarith [norm_le_insert' y w₀])), fun hb ↦ ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mem_Ioi.1 hεk)] at hb
    nlinarith [mul_lt_mul_of_pos_left hy₁ (mem_Ioi.1 hεk)]
  -- Changing variables, that energy is at most the energy of `uₙ` on `Ω \ B_{εₙ}(zₙ)`.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have himg := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_ball
    (x := w₀) (ε := ‖w₀‖ - 1)) (f := fun y : ℝ × ℝ ↦ z (φ k) + ε (φ k) • y)
    (f' := fun _ ↦ ε (φ k) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    (fun y _ ↦ (((hasFDerivAt_id y).const_smul (ε (φ k))).const_add (z (φ k))).hasFDerivWithinAt)
    (fun a _ b _ hab ↦ smul_right_injective _ (mem_Ioi.1 hεk).ne' (add_left_cancel hab)) (ρ (φ k))
  have hle : ∫ y in ball w₀ (‖w₀‖ - 1), ε (φ k) ^ 2 * ρ (φ k) (z (φ k) + ε (φ k) • y) ≤
      ∫ y in Ω \ ball (z (φ k)) (ε (φ k)), ρ (φ k) y := by
    calc _ = ∫ y in (fun y ↦ z (φ k) + ε (φ k) • y) '' ball w₀ (‖w₀‖ - 1), ρ (φ k) y := by
          rw [himg]
          exact setIntegral_congr_fun measurableSet_ball fun y _ ↦ by
            simp [ContinuousLinearMap.det, sq]
      _ ≤ _ := setIntegral_mono_set ((hint (φ k)).mono_set sdiff_subset)
          ((ae_restrict_iff' (hΩ.measurableSet.diff measurableSet_ball)).2 <| .of_forall
            fun y hy ↦ floerEnergyDensity_nonneg hω (hJt _ hpk _ (hΩD hy.1) _) (hfl _ y hy.1))
          (MapsTo.image_subset hsub).eventuallySubset
  exact (hk.trans hle).not_gt hEk

end TauCeti.SmoothTwoForm
