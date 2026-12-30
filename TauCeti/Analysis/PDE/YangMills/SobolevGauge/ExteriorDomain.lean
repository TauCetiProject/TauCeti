/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.HomotopyClass
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.ChangeOfVariables
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.OrderTwo
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.VanishingGradient
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Critical gauge transformations on exterior domains

Let `G` be a closed subgroup of `U(n)` and let `O` be a critical gauge transformation outside a ball
`{‖x‖ ≤ a}` of a real inner product space of dimension `d ≠ 1`, whose weak derivative lies in `Lᵈ`
there. Then the homotopy class of `O` on spheres (`ClosedSubgroup.sphereClass`) is that of a
constant map (`ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp`). The
hypothesis is on the derivative only: `O` has constant norm, so for `n, d ≠ 0` it lies in no `Lᵖ`
space with `p < ∞` on this domain of infinite measure.

The `Lᵈ` norm of the derivative is invariant under dilations, so the maps `x ↦ O (t x)` on the shell
`{1 < ‖x‖ < 2}` have derivatives that tend to zero in `Lᵈ` as `t → ∞`. A sequence of them converges
to a constant `g ∈ G` (`TauCeti.exists_strictMono_tendsto_eLpNorm_sub_const`), and the class is
locally constant (`ClosedSubgroup.MemWkpLoc.exists_pos_forall_sphereClass_eq`).

In dimension one the statement fails: the shell is disconnected, and a locally constant map may
take values in different components of `G` on the two half-lines.

## Main results

* `ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp`: the case of
  `O ∈ G^{1,d}_loc`.
* `ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp_of_two`: the case of
  `O ∈ G^{2,d/2}_loc`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemmas 3.20–3.22.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {μ : Measure E} [μ.IsAddHaarMeasure] {a : ℝ}
  {Ω : Opens E} {O : E → Matrix n n 𝕜}

/-- The unit shell `{1 < ‖x‖ < 2}` as an open set. -/
private def unitShell (E : Type*) [NormedAddCommGroup E] : Opens E :=
  ⟨(fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 2, isOpen_preimage_norm_Ioo⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem isConnected_unitShell (hd : 1 < finrank ℝ E) :
    IsConnected (unitShell E : Set E) := by
  have : Nontrivial E := finrank_pos_iff.1 (zero_lt_one.trans hd)
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]
    exact_mod_cast hd
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := 3 / 2) |>.2 (by norm_num)
  have hx' : ‖x‖ = 3 / 2 := mem_sphere_zero_iff_norm.1 hx
  refine ⟨⟨x, mem_preimage.2 ?_⟩, ?_⟩
  · rw [hx']
    norm_num
  · simpa [unitShell, preimage] using isPreconnected_setOf_norm_sub_mem hrank (0 : E)
      (isPreconnected_Ioo (a := (1 : ℝ)) (b := 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem mapsTo_smul_unitShell {t : ℝ} (ht : 0 < t) (hat : a ≤ t) :
    MapsTo (t • ·) (unitShell E : Set E) ((fun x : E ↦ ‖x‖) ⁻¹' Ioi a) := fun x hx ↦ by
  have hx1 : 1 < ‖x‖ := (mem_preimage.1 hx).1
  rw [mem_preimage, mem_Ioi, norm_smul, Real.norm_of_nonneg ht.le]
  nlinarith

omit [DecidableEq n] in
/-- The rescaled maps `x ↦ O (t x)` on the unit shell have a weak derivative whose `Lᵈ` norm is at
most that of the derivative of `O` on `{‖x‖ > a}` outside the ball of radius `t`. -/
private theorem exists_hasWeakFDerivOn_comp_smul_eLpNorm_le (hd : finrank ℝ E ≠ 0)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioi a ⊆ Ω) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) {t : ℝ}
    (ht : 0 < t) (hat : a ≤ t) :
    ∃ D', TauCeti.HasWeakFDerivOn μ (unitShell E) (fun x ↦ O (t • x)) D' ∧
      eLpNorm D' (finrank ℝ E) (μ.restrict (unitShell E)) ≤ eLpNorm D (finrank ℝ E)
        ((μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioi a)).restrict (ball 0 t)ᶜ) := by
  have hmaps := (mapsTo_smul_unitShell (E := E) ht hat).mono_right hΩ
  have h := hD.comp_continuousLinearEquiv_add (U := unitShell E)
    (.smulLeft (Units.mk0 t ht.ne')) 0 (by simpa [Units.smul_def] using hmaps)
  refine ⟨fun x ↦ t • D (t • x), ?_, ?_⟩
  · convert h using 1
    · ext x
      simp [Units.smul_def]
    · ext x v
      simp [Units.smul_def]
  -- The `Lᵈ` norm of the derivative is invariant under dilations.
  have hpre : (unitShell E : Set E) = (t • ·) ⁻¹' ((fun x : E ↦ ‖x‖) ⁻¹' Ioo t (t * 2)) := by
    ext x
    simp [unitShell, norm_smul, abs_of_pos ht, ht]
  rw [hpre, Measure.eLpNorm_smul_comp_smul_restrict_preimage μ D ht.ne' (by simp [hd]),
    Measure.restrict_restrict measurableSet_ball.compl]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono_set μ fun x hx ↦ ⟨?_, ?_⟩)
  · simpa using (mem_preimage.1 hx).1.le
  · exact hat.trans_lt (mem_preimage.1 hx).1

/-- On the unit shell, some rescaled map `x ↦ O (t x)`, `t ≥ a`, has the class of a constant map. -/
private theorem MemWkpLoc.exists_sphereClass_comp_smul_eq_mk_const (hd : 1 < finrank ℝ E)
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioi a ⊆ Ω) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D)
    (hDd : MemLp D (finrank ℝ E) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioi a))) :
    ∃ g : G, ∃ t : ℝ, 0 < t ∧ a ≤ t ∧ G.sphereClass 1 2 (fun x ↦ O (t • x)) μ =
      HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
  have hd1 : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast hd.le
  let t : ℕ → ℝ := fun j ↦ a + (j + 1)
  have ht (j : ℕ) : 0 < t j := by positivity
  have hat (j : ℕ) : a ≤ t j := le_add_of_nonneg_right (by positivity)
  have htlim : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose D' hD' hD'le using fun j ↦
    exists_hasWeakFDerivOn_comp_smul_eLpNorm_le (by omega) hΩ hD (ht j) (hat j)
  have hD'0 : Tendsto (fun j ↦ eLpNorm (D' j) (finrank ℝ E) (μ.restrict (unitShell E))) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_eLpNorm_restrict_compl_ball (ENNReal.natCast_ne_top _) hDd 0).comp htlim)
      (fun _ ↦ zero_le) hD'le
  have hO' (j : ℕ) : G.MemWkpLoc 1 (finrank ℝ E) (unitShell E) (fun x ↦ O (t j • x)) μ :=
    h.comp_smul (ht j).ne' ((mapsTo_smul_unitShell (ht j) (hat j)).mono_right hΩ)
  obtain ⟨_, ⟨g, hg, rfl⟩, φ, hφ, hlim⟩ := exists_strictMono_tendsto_eLpNorm_sub_const hd1
    (isConnected_unitShell hd) G.isCompact_image_coe_matrix (fun j ↦ (hO' j).ae_mem) hD'
    fun S _ hS ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD'0
      (fun _ ↦ zero_le) fun _ ↦ eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hS)
  -- The class is constant near the constant map `g`.
  obtain ⟨ε, hε, hεO⟩ := (memWkpLoc_const (G := G) (k := 1) (p := finrank ℝ E) (Ω := unitShell E)
    (μ := μ) ⟨g, hg⟩).exists_pos_forall_sphereClass_eq (a := 1) (b := 2) (a' := 5 / 4) (b' := 7 / 4)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) Subset.rfl 0
  have hsub : (fun x : E ↦ ‖x‖) ⁻¹' Ioo (5 / 4) (7 / 4) ⊆ unitShell E :=
    preimage_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  have hcl : closure ((fun x : E ↦ ‖x‖) ⁻¹' Ioo (5 / 4) (7 / 4)) ⊆ unitShell E :=
    closure_preimage_norm_Ioo_subset.trans
      (preimage_mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  obtain ⟨j, hj₀, hj₁⟩ := (((hlim _ isCompact_closure_preimage_norm_Ioo hcl).eventually_lt_const
    hε).and ((hD'0.comp hφ.tendsto_atTop).eventually_lt_const hε)).exists
  refine ⟨⟨g, hg⟩, t (φ j), ht _, hat _, (hεO (hO' _) (hD' _) ?_ ?_).trans
    (sphereClass_const one_lt_two _)⟩
  · exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ subset_closure)).trans_lt hj₀
  · rw [sub_zero]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hsub)).trans_lt hj₁

/-- **A critical gauge transformation outside a ball whose derivative lies in `Lᵈ` has the class of
a constant map.** In dimension `d ≠ 1`, let `O ∈ G^{1,d}_loc(Ω)`, where the open set `Ω` contains
`{‖x‖ > a}`, `0 ≤ a`, and suppose that the weak derivative of `O` lies in `Lᵈ({‖x‖ > a})`. Then
there is `g ∈ G` such that on every annulus `a < ‖x‖ < b` the class of `O` is that of the constant
map `g`. Since `G` may be disconnected, `g` need not be homotopic to `1`. The statement is
false in dimension one, for a map with values `1` and `-1` on the two half-lines. -/
theorem MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp (hd : finrank ℝ E ≠ 1)
    (h : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioi a ⊆ Ω) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D)
    (hDd : MemLp D (finrank ℝ E) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioi a))) :
    ∃ g : G, ∀ b > a, G.sphereClass a b O μ =
      HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _⟩
  have hd1 : 1 < finrank ℝ E := lt_of_le_of_ne finrank_pos hd.symm
  obtain ⟨g, t, ht, hat, hg⟩ := h.exists_sphereClass_comp_smul_eq_mk_const hd1 ha hΩ hD hDd
  rw [sphereClass_comp_smul ht, mul_one] at hg
  have hΩ' (b : ℝ) : (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b ⊆ Ω :=
    (preimage_mono Ioo_subset_Ioi_self).trans hΩ
  refine ⟨g, fun b hb ↦ ?_⟩
  -- Both annuli lie in a common one.
  rw [h.sphereClass_eq_of_le ha (hΩ' (max b (t * 2))) le_rfl hb (le_max_left _ _),
    ← h.sphereClass_eq_of_le ha (hΩ' (max b (t * 2))) hat (by linarith) (le_max_right _ _), hg]

/-- `ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp` for
`O ∈ G^{2,d/2}_loc(Ω)`: outside a ball in dimension `d ≠ 1`, a gauge transformation of this class
whose weak derivative lies in `Lᵈ` has the class of a constant map. -/
theorem MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp_of_two (hd : finrank ℝ E ≠ 1)
    (h : G.MemWkpLoc 2 (finrank ℝ E / 2) Ω O μ) (ha : 0 ≤ a)
    (hΩ : (fun x : E ↦ ‖x‖) ⁻¹' Ioi a ⊆ Ω) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D)
    (hDd : MemLp D (finrank ℝ E) (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioi a))) :
    ∃ g : G, ∀ b > a, G.sphereClass a b O μ =
      HomotopyClassGroup.mk _ G (ContinuousMap.const _ g) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨1, fun _ _ ↦ Subsingleton.elim _ _⟩
  have hd2 : 2 ≤ finrank ℝ E := lt_of_le_of_ne finrank_pos hd.symm
  exact (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two hd2 h)
    |>.exists_forall_sphereClass_eq_mk_const_of_memLp hd ha hΩ hD hDd

end ClosedSubgroup
