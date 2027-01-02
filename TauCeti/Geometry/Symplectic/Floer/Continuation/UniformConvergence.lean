/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.FiniteEnergyCylinder
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.CompactSet
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Convergence of continuation cylinders without loss of energy is uniform

Let `(M, ω)` be a closed manifold with a nondegenerate two-form, and let `H` and `J` be continuation
data from `(H₀, J₀)` to `(H₁, J₁)` such that the one-periodic orbits of `H₀` and of `H₁` are
isolated, as nondegenerate orbits are. This file shows that if continuation cylinders `u k` converge
locally uniformly to a continuation cylinder `v`, and their energies converge to the energy of `v`,
then `u k` tends to `v` uniformly on the whole cylinder
(`TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder.`
`eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity`).

## The proof

* **No energy escapes.** The energy is lower semicontinuous on bounded windows, so if the energies
  of the `u k` tend to that of `v`, then the energy of `u k` outside a large window is small
  uniformly in `k`.
* **Uniform convergence on the ends.** As the orbits of `H₀` and `H₁` are isolated, `u k` is then
  near an orbit far out on each end, and tends to `v` uniformly there
  (`TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_Ici_of_floer`). On the compact rest of
  the cylinder locally uniform convergence is uniform. The argument is made for the right end; the
  left end is the right end of the reflected cylinders `(s, t) ↦ u k (-s, -t)`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, on the convergence of solutions without loss of energy.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014),
  Chapter 11, on the compactness of the spaces of continuation cylinders.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {hω : ω.IsNondegenerate} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {u : ℕ → ℝ × ℝ → M} {x₀ x₁ : ℕ → ℝ → M} {v : ℝ × ℝ → M} {y₀ y₁ : ℝ → M}
  (hD : IsContinuationData hω H₀ H₁ J₀ J₁ H J)
  (hu : ∀ k, IsFiniteEnergyContinuationCylinder ω H J (x₀ k) (x₁ k) (u k))
  (hv : IsFiniteEnergyContinuationCylinder ω H J y₀ y₁ v)
  (hlim : ∀ z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))

include hD hu hv hlim

/-- The energy of `v`, up to `δ`, is carried for almost all `k` by `u k` over a fixed bounded
window. -/
private theorem exists_eventually_lt_setIntegral_window {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ᶠ k in atTop,
      (∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H v z) - δ <
        ∫ z in Ioo (-n : ℝ) n ×ˢ Ioo 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H (u k) z := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hae : ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Ioo 0 1 :=
    Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm
  have hun : ⋃ n : ℕ, Ioo (-n : ℝ) n ×ˢ Ioo (0 : ℝ) 1 = univ ×ˢ Ioo 0 1 := by
    rw [← iUnion_prod_const]
    congr 1
    refine eq_univ_of_forall fun s ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |s|
    exact mem_iUnion.2 ⟨n, abs_lt.1 hn⟩
  -- The windows exhaust the cylinder, so a large one carries almost all the energy of `v`.
  have hex := tendsto_setIntegral_of_monotone (μ := volume)
    (s := fun n : ℕ ↦ Ioo (-n : ℝ) n ×ˢ Ioo (0 : ℝ) 1)
    (fun n ↦ (measurableSet_Ioo.prod measurableSet_Ioo))
    (fun m n h ↦ prod_mono_left (Ioo_subset_Ioo (by simpa using h) (by simpa using h)))
    (by rw [hun]; exact hv.integrableOn.congr_set_ae hae.symm)
  rw [hun, ← setIntegral_congr_set hae] at hex
  obtain ⟨n, hn⟩ := (hex.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry K))
      (α : M) := contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := ℝ)
    (T := univ ×ˢ (extChartAt I α).target)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ) (K := K)
      (fun z _ x ↦ (hK (z, x)).of_le (by norm_num)) α) fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  exact ⟨n, hω.eventually_lt_setIntegral_floerEnergyDensity (P := ℝ) (C := {0}) (W := univ)
    (D := Icc (-n : ℝ) n ×ˢ Icc 0 1) (J := fun _ ↦ J) isOpen_univ isCompact_singleton
    (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const
      ((hD.contDiffOn_almostComplex α).of_le (by norm_num)) fun _ hq ↦ ⟨mem_univ _, hq.2⟩)
    (hX (K := fun _ _ ↦ 0) contMDiff_const) (hX hD.contMDiff) (fun _ _ z _ ↦ hD.tames z)
    (he.of_le (by simp)) hemb.injective (isOpen_Ioo.prod isOpen_Ioo)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (p := fun _ ↦ 0) (fun _ ↦ rfl)
    tendsto_const_nhds (fun k ↦ ((hu k).contMDiff hD).contMDiffOn)
    (fun k z _ ↦ (hu k).isComplexLinearMap z)
    (fun k ↦ (hu k).integrableOn.mono_set (prod_mono (subset_univ _) Ioo_subset_Ico_self))
    (Z := ∅) (by simp) (v := v) (m := 0)
    (fun z _ ↦ (hemb.continuous.tendsto _).comp
      ((hlim z).comp (tendsto_id.prodMk tendsto_const_nhds))) (by simp) (by simpa using hn)⟩

variable (hE : Tendsto
  (fun k ↦ ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H (u k) z) atTop
  (𝓝 (∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H v z)))

include hE

/-- **No energy escapes along the ends if none is lost in the limit.** -/
private theorem exists_eventually_setLIntegral_ends_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ R, ∀ᶠ k in atTop, ∫⁻ z in {s | R < |s|} ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H (u k) z) < ENNReal.ofReal δ := by
  obtain ⟨n, hlow⟩ := exists_eventually_lt_setIntegral_window hD hu hv hlim (half_pos hδ)
  refine ⟨n, ?_⟩
  filter_upwards [hlow, hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))]
    with k hk₁ hk₂
  have hB : MeasurableSet {s : ℝ | (n : ℝ) < |s|} := measurableSet_lt measurable_const (by fun_prop)
  have hae : ({s : ℝ | (n : ℝ) < |s|} ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      {s : ℝ | (n : ℝ) < |s|} ×ˢ Ico 0 1 := Measure.set_prod_ae_eq .rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae]
  refine (hu k).integrableOn.setLIntegral_ofReal_lt_of_setIntegral_lt_add
    (t := Ioo (-n : ℝ) n ×ˢ Ioo 0 1)
    (.of_forall fun z ↦ (hu k).floerEnergyDensity_nonneg hω z (hD.tames z _))
    (prod_mono (subset_univ _) Ioo_subset_Ico_self) (prod_mono_left (subset_univ _))
    (hB.prod measurableSet_Ico) (Set.disjoint_left.2 fun z hz hzB ↦ ?_) (by linarith)
  exact lt_asymm hzB.1 (abs_lt.2 hz.1)

variable {N : ℕ} {e : M → EuclideanSpace ℝ (Fin N)}
  (he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e) (hinj : Injective e)
  (hde : ∀ x, Injective (mvfderiv I e x))
  (hloc : TendstoLocallyUniformly (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop)

include he₁ hinj hde hloc

/-- **Uniform convergence along the right end**, measured by an embedding `e` of `M` in a Euclidean
space. -/
private theorem tendstoUniformlyOn_Ici
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        y' 0 = m → y' = y) :
    TendstoUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop (Ici 0 ×ˢ Icc 0 1) := by
  obtain ⟨r, -, -, hr⟩ := hD.exists_forall_eq
  have hJX (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      (hD.contMDiff_right.of_le (by norm_num))
      (fun α ↦ (hD.contDiffOn_almostComplex_right α).of_le (by norm_num)) α
  -- The end structures are uniformly tame, by periodicity.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    hD.periodic_almostComplex_right isCompact_univ
    (fun α _ ↦ (hD.contDiffOn_almostComplex_right α).continuousOn.mono fun _ hq ↦
      ⟨mem_univ _, hq.2⟩) (fun t _ x _ ↦ hD.tames_right t x) he₁
  refine hω.tendstoUniformlyOn_Ici_of_floer (hD.contMDiff_right.of_le (by norm_num))
    hD.periodic_right (fun α ↦ (hJX α).1) (fun α ↦ (hJX α).2) he₁ hinj hde hc
    (fun t x w ↦ hJc t x (mem_univ x) w) hiso (a := r) (R₀ := -1)
    (fun k ↦ (((hu k).contMDiff hD).of_le (by norm_num)).contMDiffOn)
    (fun k s _ ↦ (hu k).apply_add_one s) (fun k z hz ↦ ?_) (fun δ hδ ↦ ?_)
    (tendstoLocallyUniformlyOn_univ.2 hloc |>.mono (subset_univ _)) (x := y₁) ?_ (by norm_num)
  · have h := (hu k).isComplexLinearMap z
    have hz' := hr z (le_of_lt hz.1)
    rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₁ w.2) (u k) rfl hz'.1,
      hz'.2] at h
  · obtain ⟨R, hR⟩ := exists_eventually_setLIntegral_ends_lt hD hu hv hlim hE hδ
    refine ⟨max R r, hR.mono fun k hk ↦ lt_of_le_of_lt ?_ hk⟩
    rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Icc) fun z hz ↦
      congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation (u k) rfl
        (hr z ((le_max_right R r).trans (le_of_lt hz.1))).1).symm]
    exact lintegral_mono_set (prod_mono_left fun s hs ↦
      ((le_max_left R r).trans_lt hs).trans_le (le_abs_self s))
  · exact (tendstoUniformly_of_forall_tendsto_prod (u := fun z ↦ e (v z)) one_pos
      (fun s t ↦ congrArg e (hv.apply_add_one s t))
      fun t ↦ (he₁.continuous.tendsto _).comp (hv.tendsto_atTop t)).tendstoUniformlyOn

omit he₁ hinj hde hloc

/-- **Uniform convergence on the half `s ≥ 0` of the cylinder.** -/
private theorem eventually_forall_mem_of_nonneg
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        y' 0 = m → y' = y)
    {D : Set (M × M)} (hDo : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∀ᶠ k in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 → (v z, u k z) ∈ D := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hloc : TendstoLocallyUniformly (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop :=
    tendstoLocallyUniformlyOn_univ.1 <|
      (isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
        (hemb.continuous.comp hv.contMDiff_one.continuous).continuousOn).2 fun z _ ↦
          (hemb.continuous.tendsto _).comp (hlim z)
  -- Points whose images under `e` are close are near the diagonal.
  obtain ⟨ε, hε, hclose⟩ := exists_pos_forall_dist_lt_prodMk_mem hemb.continuous hemb.injective hDo
    hdiag
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_Ici hD hu hv hlim hE
    (he.of_le (by simp)) hemb.injective (fun x ↦ injective_mvfderiv_iff.2 (hde x)) hloc hiso) ε hε]
    with k hk z hz
  -- By periodicity it is enough to consider the strip `0 ≤ t ≤ 1`.
  have hfract {w : ℝ × ℝ → M} (hw : ∀ s t, w (s, t + 1) = w (s, t)) :
      w z = w (z.1, Int.fract z.2) :=
    (Periodic.apply_fract (f := fun t ↦ w (z.1, t)) (hw z.1) z.2).symm
  rw [hfract hv.apply_add_one, hfract (hu k).apply_add_one]
  exact hclose _ _
    (hk (z.1, Int.fract z.2) ⟨hz, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

/-- **Uniform convergence without loss of energy.** Let `(M, ω)` be a closed manifold with a
nondegenerate two-form, and let `H` and `J` be continuation data from `(H₀, J₀)` to `(H₁, J₁)`. Let
every one-periodic orbit of `H₀` and of `H₁` be isolated at `t = 0` among these orbits, as
nondegenerate orbits are. Let the continuation cylinders `u k` converge locally uniformly to a
continuation cylinder `v`, and their energies to the energy of `v`. Then `u k` tends to `v`
uniformly on the cylinder, also along the ends: for every neighbourhood `D` of the diagonal of `M`,
almost all `u k` satisfy `(v z, u k z) ∈ D` for all `z`. The ends of the cylinders may be
different. -/
theorem eventually_forall_mem_of_tendsto_setIntegral_floerEnergyDensity
    (hiso₀ : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
        y' 0 = m → y' = y)
    (hiso₁ : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      ∀ᶠ m in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        y' 0 = m → y' = y)
    {D : Set (M × M)} (hDo : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∀ᶠ k in atTop, ∀ z, (v z, u k z) ∈ D := by
  -- The left end is the right end of the reflected cylinders `z ↦ u k (-z)`.
  have hE' {w : ℝ × ℝ → M} {x x' : ℝ → M} (hw : IsFiniteEnergyContinuationCylinder ω H J x x' w) :
      ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z x ↦ -H (-z) x)
        (fun z ↦ w (-z)) z = ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) H w z :=
    ω.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico w (by simp) (fun _ _ ↦ rfl)
      hw.apply_add_one (fun _ _ ↦ rfl) hD.apply_add_one
  have hneg := eventually_forall_mem_of_nonneg hD.comp_neg
    (fun k ↦ (hu k).comp_neg hD.apply_add_one) (hv.comp_neg hD.apply_add_one)
    (fun z ↦ (hlim (-z)).comp (tendsto_id.prodMap (continuous_neg.tendsto z)))
    (by simpa only [hE' (hu _), hE' hv] using hE) (fun y hy ↦ by
      have h := hiso₀ _ ((ω.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff H₀).2 hy)
      simp only [neg_zero] at h
      filter_upwards [h] with m hm y' hy' hm'
      have := hm _ ((ω.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff H₀).2 hy')
        (by simpa using hm')
      exact funext fun t ↦ by simpa using congrFun this (-t)) hDo hdiag
  filter_upwards [hneg, eventually_forall_mem_of_nonneg hD hu hv hlim hE hiso₁ hDo hdiag]
    with k hk₀ hk₁ z
  obtain hz | hz := le_total z.1 0
  · simpa using hk₀ (-z) (neg_nonneg.2 hz)
  · exact hk₁ z hz

end TauCeti.SmoothTwoForm.IsFiniteEnergyContinuationCylinder
