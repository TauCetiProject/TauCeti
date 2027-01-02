/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Uniform
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Structure
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Convergence of Floer planes without loss of energy is uniform

Let `(M, ω)` be a closed manifold with a nondegenerate two-form, and let `K` and `J` be smooth Floer
data on a PSS plane, equal to `H(t) dt` and `J_e(t)` far out on the end, with `J` tamed by `ω` and
`H` of class `C³` with isolated one-periodic orbits, as nondegenerate orbits are. This file shows
that if Floer planes `u k` converge locally uniformly on the plane to a Floer plane `v`, and their
energies converge to the energy of `v`, then `u k` tends to `v` uniformly on the whole plane, also
along the end
(`TauCeti.SmoothTwoForm.IsFloerPlane.eventually_forall_mem_of_tendsto_integral_floerEnergyDensity`).

## The proof

* **No energy escapes.** The energy is lower semicontinuous on discs, so if the energies of the
  `u k` tend to that of `v`, then the energy of `u k` outside a large disc is small uniformly in
  `k`.
* **Uniform convergence on the end.** As the orbits of `H` are isolated, `u k` is then near an orbit
  far out on the end, and tends to `v` uniformly there. On the compact rest of the plane locally
  uniform convergence is uniform.

This is the plane counterpart of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.UniformConvergence`, whose statements and
proofs are adapted here to the single end of the plane.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, on the convergence of solutions without loss of energy.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open TauCeti.Complex (realChart)
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsFloerPlane

open Floer Floer.PSSPlane

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {p : PSSPlane} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Jₑ : ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {u : ℕ → ℝ × ℝ → M} {x : ℕ → ℝ → M} {v : ℝ × ℝ → M} {y : ℝ → M}
  (hu : ∀ k, IsFloerPlane ω p K J (x k) (u k)) (hv : IsFloerPlane ω p K J y v)
  (hω : ω.IsNondegenerate)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
  (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
    J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y)
  (hlim : ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))
  (hE : Tendsto (fun k ↦ ∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) atTop
    (𝓝 (∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z)))

include hu hv hω hK hJ hJt hlim

/-- The energy of `v`, up to `δ`, is carried for almost all `k` by `u k` over a fixed disc. -/
private theorem exists_eventually_lt_setIntegral_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ᶠ k in atTop, (∫ z, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) - δ <
      ∫ z in equivRealProdCLM.symm ⁻¹' ball 0 n, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  -- The discs exhaust the plane, so a large one carries almost all the energy of `v`.
  have hex := tendsto_setIntegral_of_monotone (μ := volume)
    (s := fun n : ℕ ↦ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) n)
    (fun n ↦ (isOpen_ball.preimage equivRealProdCLM.symm.continuous).measurableSet)
    (fun m n h ↦ preimage_mono (ball_subset_ball (by exact_mod_cast h))) hv.integrable.integrableOn
  rw [← preimage_iUnion, iUnion_ball_nat, preimage_univ, setIntegral_univ] at hex
  obtain ⟨n, hn⟩ := (hex.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  have hX (w : ℂ) (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := univ ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
      (K := fun z x ↦ K (equivRealProdCLM.symm z) x w)
      (fun z _ x ↦ (hK w (z, x)).of_le (by norm_num)) α) fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  exact ⟨n, hω.eventually_lt_setIntegral_floerEnergyDensity (P := ℝ) (C := {0}) (W := univ)
    (D := equivRealProdCLM.symm ⁻¹' closedBall 0 n) (J := fun _ ↦ J) isOpen_univ
    isCompact_singleton
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    (subset_univ _)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const ((hJ α).of_le (by norm_num))
      fun _ hq ↦ ⟨mem_univ _, hq.2⟩) (hX 1) (hX Complex.I) (fun _ _ z _ ↦ hJt z)
    (he.of_le (by simp)) hemb.injective (isOpen_ball.preimage equivRealProdCLM.symm.continuous)
    (preimage_mono ball_subset_closedBall) (p := fun _ ↦ 0) (fun _ ↦ rfl) tendsto_const_nhds
    (fun k ↦ ((hu k).contMDiff hω hK hJ).contMDiffOn) (fun k z _ ↦ (hu k).isComplexLinearMap z)
    (fun k ↦ (hu k).integrable.integrableOn) (Z := ∅) (by simp) (v := v) (m := 0)
    (fun z _ ↦ (hemb.continuous.tendsto _).comp
      ((hlim z).comp (tendsto_id.prodMk tendsto_const_nhds))) (by simp) (by simpa using hn)⟩

include hE

/-- **No energy escapes along the end if none is lost in the limit.** -/
private theorem exists_eventually_setLIntegral_end_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ k in atTop, ∫⁻ z in {z | R < ‖equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ := by
  obtain ⟨n, hlow⟩ := exists_eventually_lt_setIntegral_ball hu hv hω hK hJ hJt hlim (half_pos hδ)
  refine ⟨n, ?_⟩
  filter_upwards [hlow, hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))]
    with k hk₁ hk₂
  have hρ (z) := (hu k).floerEnergyDensity_nonneg hω z (hJt z _)
  have hB : IsOpen {z : ℝ × ℝ | (n : ℝ) < ‖equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const equivRealProdCLM.symm.continuous.norm
  have hdisj : Disjoint (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) n)
      {z : ℝ × ℝ | (n : ℝ) < ‖equivRealProdCLM.symm z‖} :=
    Set.disjoint_left.2 fun z hz hzB ↦ lt_asymm hzB (mem_ball_zero_iff.1 hz)
  exact (hu k).integrable.integrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add (s := univ)
    (ae_of_all _ hρ) (subset_univ _) (subset_univ _) hB.measurableSet hdisj
    (by rw [setIntegral_univ]; linarith)

variable (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    y' 0 = m → y' = y)

include hKH hH hHs hJe hiso

/-- **Uniform convergence along the end.** Outside a disc `u k` tends to `v` uniformly, measured by
an embedding `e` of `M` in a Euclidean space. -/
private theorem exists_tendstoUniformlyOn_setOf_le_norm {N : ℕ}
    {e : M → EuclideanSpace ℝ (Fin N)} (he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e)
    (hinj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop univ) :
    ∃ R, TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop
      {z | R ≤ ‖equivRealProdCLM.symm z‖} := by
  obtain ⟨hJ₁, hJₑs, hJₑt, hJₑp⟩ :=
    hω.apply_eq_and_contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hHs (fun α ↦ (hJₑs α).of_le (by norm_num)) α).1
  -- The end structures are uniformly tame, by periodicity.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJₑp
    isCompact_univ (fun α _ ↦ (hJₑs α).continuousOn.mono fun _ hq ↦ ⟨mem_univ _, hq.2⟩)
    (fun t _ x _ ↦ hJₑt t x) he₁
  -- Outside the disc of radius `r` the perturbation is that of the plane `p` for `H`.
  set r := Real.exp (2 * Real.pi * max T₀ 2)
  have hKp (z : ℝ × ℝ) (hz : r < ‖equivRealProdCLM.symm z‖) (w : ℂ) :
      (fun x ↦ K (equivRealProdCLM.symm z) x w) =
        fun x ↦ p.perturbation H (equivRealProdCLM.symm z) x w := by
    rw [p.eq_perturbation_of_exp_le_norm hKH le_rfl hz.le]
  -- The loops of `v` along the end converge uniformly to its orbit.
  have hvy : TendstoUniformly (fun R t ↦ e (v (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I))))) (e ∘ y) atTop := by
    simpa only [endLoopMap_apply] using tendstoUniformly_of_forall_tendsto_prod
      (u := fun z ↦ e (p.endLoopMap v z)) (x := e ∘ y) (l := atTop) one_pos
      (fun s t ↦ congrArg e (p.periodic_endLoopMap v s t))
      fun t ↦ (he₁.continuous.tendsto _).comp (hv.tendsto t)
  refine ⟨_, hω.tendstoUniformlyOn_setOf_exp_le_norm_of_floer_pssPlanePerturbation p hH
    hHs hJ₁ hJ' he₁ hinj hde hc (fun t x v ↦ hJc t x (mem_univ x) v) hiso (r := r)
    (fun k ↦ (((hu k).contMDiff hω hK hJ).of_le (by simp)).contMDiffOn) (fun k z hz ↦ ?_)
    (fun δ hδ ↦ ?_) hloc (R₀ := 0) (fun _ _ ↦ mem_univ _) hvy one_pos⟩
  · rw [← ω.perturbedMFDeriv_congr_perturbation (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) (hKp z hz 1)
      (hKp z hz Complex.I)]
    exact (hu k).isComplexLinearMap z
  · obtain ⟨R, hR⟩ := exists_eventually_setLIntegral_end_lt hu hv hω hK hJ hJt hlim hE hδ
    -- Take a height beyond both `R` and the radius `r`.
    obtain ⟨R', hR'⟩ := ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop Real.two_pi_pos)).eventually_ge_atTop (max R r)).exists
    refine ⟨R', hR.mono fun k hk ↦ lt_of_le_of_lt ?_ hk⟩
    have hsub {z : ℝ × ℝ} (hz : Real.exp (2 * Real.pi * R') < ‖equivRealProdCLM.symm z‖) :
        max R r < ‖equivRealProdCLM.symm z‖ := hR'.trans_lt hz
    rw [setLIntegral_congr_fun (g := fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z))
      (isOpen_lt continuous_const equivRealProdCLM.symm.continuous.norm).measurableSet fun z hz ↦
        congrArg ENNReal.ofReal <| (ω.floerEnergyDensity_congr_perturbation (u k)
          (hKp z ((le_max_right _ _).trans_lt (hsub hz)) 1)
          (hKp z ((le_max_right _ _).trans_lt (hsub hz)) Complex.I)).symm]
    exact lintegral_mono_set fun z hz ↦ (le_max_left _ _).trans_lt (hsub hz)

/-- **Uniform convergence without loss of energy.** Let `(M, ω)` be a closed manifold with a
nondegenerate two-form, and let `K` and `J` be smooth Floer data on the PSS plane `p`, equal beyond
the height `T₀` of its end to `H(t) dt` and `J_e(t)`, with `J` tamed by `ω` and `H` of class `C³`.
Let every one-periodic orbit of `H` be isolated at `t = 0` among these orbits, as nondegenerate
orbits are. Let the Floer planes `u k` converge locally uniformly to a Floer plane `v`, and their
energies to the energy of `v`. Then `u k` tends to `v` uniformly on the plane, also along the end:
for every neighbourhood `D` of the diagonal of `M`, almost all `u k` satisfy `(v z, u k z) ∈ D` for
all `z`. The asymptotic loops may be different. -/
theorem eventually_forall_mem_of_tendsto_integral_floerEnergyDensity {D : Set (M × M)}
    (hD : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) : ∀ᶠ k in atTop, ∀ z, (v z, u k z) ∈ D := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop univ :=
    (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      (hemb.continuous.comp hv.contMDiff_one.continuous).continuousOn).2 fun z _ ↦
        (hemb.continuous.tendsto _).comp (hlim z)
  obtain ⟨R, hend⟩ := exists_tendstoUniformlyOn_setOf_le_norm hu hv hω hK hKH hH hHs hJ hJt hJe
    hlim hE hiso (he.of_le (by simp)) hemb.injective (fun x ↦ injective_mvfderiv_iff.2 (hde x)) hloc
  have hcore := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 R))).1
      (hloc.mono (subset_univ _))
  -- Points whose images under `e` are close are near the diagonal.
  obtain ⟨ε, hε, hclose⟩ := exists_pos_forall_dist_lt_prodMk_mem hemb.continuous hemb.injective hD
    hdiag
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcore ε hε,
    Metric.tendstoUniformlyOn_iff.1 hend ε hε] with k hk₁ hk₂ z
  obtain hz | hz := le_total ‖equivRealProdCLM.symm z‖ R
  · exact hclose _ _ (hk₁ z (mem_closedBall_zero_iff.2 hz))
  · exact hclose _ _ (hk₂ z hz)

end TauCeti.SmoothTwoForm.IsFloerPlane
