/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Gluing.Family
import TauCeti.Geometry.Symplectic.Floer.Gluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev

/-!
# Connecting trajectories glued from a broken one

Let `u` and `v` be connecting trajectories of the Floer equation in a symplectic vector space, from
`x₀` to `x` and from `x` to `x₁`, and let `w_R = TauCeti.Floer.preglue x u v R` be the pre-glued
maps. The gluing theorem produces corrections `ξ_R ∈ W^{1,q}(ℝ × S¹, V)` for which `w_R + ξ_R`
solves the Floer equation almost everywhere.

* **Glued cylinders are connecting trajectories.** Let `K` be a compact set on which `ω` tames `J`
  and that contains the values of `u`, of `v` and of `w_R + ξ`. If `w_R + ξ` solves the Floer
  equation almost everywhere, then it is a connecting trajectory from `x₀` to `x₁`
  (`TauCeti.SymplecticForm.isConnectingTrajectory_preglue_add_continuousValue`): it is smooth, it
  solves the equation everywhere, its loops converge uniformly to `x₀` and `x₁`, and it has finite
  energy.
* **A broken trajectory is a limit of connecting trajectories.** Let `u` and `v` be nonstationary,
  between nondegenerate orbits, with linearized operators that are onto with kernels of dimension
  one. Then there is a continuous family `G_R` of connecting trajectories from `x₀` to `x₁`, for
  large `R`, whose translates by `R` and `-R` in `s` converge to `u` and to `v` as `R → ∞`
  (`TauCeti.SymplecticForm.exists_continuousOn_isConnectingTrajectory_tendstoLocallyUniformly`).
  This is the existence half of the statement that a broken trajectory is an end of a
  one-dimensional space of trajectories, on which `∂² = 0` for the Floer differential rests. That
  the `G_R` are different up to translation, and that all trajectories near the broken one are
  among them up to translation, is proved in `TauCeti.Geometry.Symplectic.Floer.Gluing.End`, when
  all one-periodic orbits in the compact set are nondegenerate.

Smoothness is elliptic regularity, and the ends are those of `u` and `v` since `ξ` decays. The
energy is finite because the derivative of `w_R` is bounded
(`TauCeti.Floer.exists_forall_norm_fderiv_preglue_le`) and `∂_s ξ` lies in `L^q`
(`TauCeti.SymplecticForm.isConnectingTrajectory_of_memLp_fderiv_sub`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing index-one trajectories.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x x₁ : ℝ → V} {u v : ℝ × ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Glued cylinders are connecting trajectories.** Let `u` and `v` be connecting trajectories from
`x₀` to `x` and from `x` to `x₁` between orbits, in a compact set `K` on which `ω` tames `J`, and
let `2 < q < ∞`. If the map `w_R + ξ`, with `ξ ∈ W^{1,q}(ℝ × S¹, V)`, takes values in `K` and solves
the Floer equation almost everywhere, then it is a connecting trajectory in `K` from `x₀` to
`x₁`. -/
theorem isConnectingTrajectory_preglue_add_continuousValue (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) {R : ℝ}
    {ξ : CylinderSobolev.W1p V q}
    (hmem : ∀ z, preglue x u v R z + continuousValue q ξ z ∈ K)
    (hξ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ (preglue x u v R) z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
          (J z.2 (preglue x u v R z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ (preglue x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q ξ z)) = 0) :
    ω.IsConnectingTrajectory H J K x₀ x₁
      fun z ↦ preglue x u v R z + continuousValue q ξ z := by
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) (by simpa using hH) hx).of_le
      (by simp)
  have hw : ContDiff ℝ (⊤ : ℕ∞) (preglue x u v R) := contDiff_preglue hxs hu.contDiff hv.contDiff
  have hwper := periodic_preglue (R := R) hu.right_periodic hu.periodic hv.periodic
  obtain ⟨hsm, hfl⟩ :=
    ω.contDiff_add_continuousValue_and_isComplexLinearMap_perturbedFDeriv_of_ae_floer hq hqt
      le_top hH hHper hJ hJper hw hwper hξ
  have hξs : ContDiff ℝ (⊤ : ℕ∞) (continuousValue q ξ) := by
    simpa only [add_sub_cancel_left] using hsm.sub hw
  -- The correction decays at both ends, where `w_R` is a translate of `u` or of `v`.
  have hdecay {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
      TendstoUniformly (fun s t ↦ continuousValue q ξ (s, t)) (0 : ℝ → V) l := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have h := (Metric.tendsto_nhds.1
      (CylinderSobolev.tendsto_continuousValue_comap_fst_cocompact hq hqt ξ)) ε hε
    filter_upwards [hl (eventually_comap.1 h)] with s hs t
    rw [dist_comm]
    exact hs (s, t) rfl
  have hbot := tendstoUniformly_preglue_atBot (x := x) (v := v) (R := R) hu.tendstoUniformly_atBot
  have htop := tendstoUniformly_preglue_atTop (x := x) (u := u) (R := R) hv.tendstoUniformly_atTop
  obtain ⟨Bu, hBu⟩ := hu.exists_forall_norm_fderiv_le (hH.of_le h2) hHper (hJ.of_le h2) hK hJt
  obtain ⟨Bv, hBv⟩ := hv.exists_forall_norm_fderiv_le (hH.of_le h2) hHper (hJ.of_le h2) hK hJt
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_preglue_le (hw.of_le h1) hwper hBu hBv
  refine isConnectingTrajectory_of_memLp_fderiv_sub hq.le hqt (hH.of_le h2) (hJ.of_le h2) hJper hK
    hJt hx₀ hx₁ hsm (fun s t ↦ ?_) hmem
    hfl (by simpa only [add_zero, Pi.add_def] using hbot.add (hdecay atBot_le_cocompact))
    (by simpa only [add_zero, Pi.add_def] using htop.add (hdecay atTop_le_cocompact))
    (((hw.of_le h1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hwper s t])
    (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hM z)) ?_
  · simp only [hwper s t, continuousValue_add_one hq hqt]
  · have hj := (Lp.memLp (ξ : Lp (V × V × V) q stripMeasure)).ae_eq
      (ae_eq_jet_continuousValue hq hqt ξ (hξs.of_le h1))
    refine (hj.fderiv_apply_of_jet (1, 0)).ae_eq (.of_forall fun z ↦ ?_)
    simp only
    rw [fderiv_fun_add ((hw.differentiable (by simp)) z) ((hξs.differentiable (by simp)) z),
      add_apply, add_sub_cancel_left]

/-- **A broken trajectory is a limit of connecting trajectories.** Let `H` and `J` be smooth of
period one in `t`, with a globally Lipschitz suspended Hamiltonian vector field, and let `K` be a
compact set on which `ω` tames `J`. Let `u` and `v` be nonstationary connecting trajectories from
`x₀` to `x` and from `x` to `x₁`, between nondegenerate orbits, in a compact set `K₀` of which `K`
is a neighbourhood. Suppose that, for some `2 < q < ∞`, the linearized operators `D_u` and `D_v` on
`W^{1,q}(ℝ × S¹, V)` are onto with kernels of dimension one. Then there are maps `G_R`, depending
continuously on `R > R₀` in the compact-open topology, that are connecting trajectories in `K` from
`x₀` to `x₁` and break at the end: as `R → ∞`, the maps `(s, t) ↦ G_R(s - R, t)` converge to `u` and
the maps `(s, t) ↦ G_R(s + R, t)` to `v`, locally uniformly. -/
theorem exists_continuousOn_isConnectingTrajectory_tendstoLocallyUniformly (hq : 2 < q)
    (hqt : q ≠ ∞) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    {K₀ : Set V} (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hu : ω.IsConnectingTrajectory H J K₀ x₀ x u) (hv : ω.IsConnectingTrajectory H J K₀ x x₁ v)
    (hnu : ∃ s t, u (s, t) ≠ u (0, t)) (hnv : ∃ s t, v (s, t) ≠ v (0, t))
    (hsu : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u))
    (hku : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).ker = 1)
    (hsv : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1) :
    ∃ (R₀ : ℝ) (G : ℝ → C(ℝ × ℝ, V)), ContinuousOn G (Ioi R₀) ∧
      (∀ R > R₀, ω.IsConnectingTrajectory H J K x₀ x₁ (G R)) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z - (R, 0))) u atTop ∧
      TendstoLocallyUniformly (fun (R : ℝ) (z : ℝ × ℝ) ↦ G R (z + (R, 0))) v atTop := by
  have hK₀K' : K₀ ⊆ K := subset_of_mem_nhdsSet hK₀K
  -- Choose hyperplanes transverse to `u` and `v`.
  obtain ⟨zu, hzu⟩ := hu.exists_fderiv_apply_one_zero_ne_zero hnu
  obtain ⟨zv, hzv⟩ := hv.exists_fderiv_apply_one_zero_ne_zero hnv
  have hlu : innerSL ℝ (fderiv ℝ u zu (1, 0)) (fderiv ℝ u zu (1, 0)) ≠ 0 := by simpa using hzu
  have hlv : innerSL ℝ (fderiv ℝ v zv (1, 0)) (fderiv ℝ v zv (1, 0)) ≠ 0 := by simpa using hzv
  obtain ⟨r, -, R₁, ξ, hξ0, hξc, hξ⟩ :=
    exists_continuousOn_neckConstraint_eq_zero_ae_floer_preglue_add hq hqt
      (hH.of_le (WithTop.coe_le_coe.2 le_top)) hHper (hJ.of_le (WithTop.coe_le_coe.2 le_top)) hJper
      hK₀ (fun t y hy ↦ hJt t y (hK₀K' hy)) hL hx₀ hnd₀ hx hnd hx₁ hnd₁ hu hv hsu hku hsv hkv hlu
      hlv
  -- The glued cylinders are connecting trajectories in `K`.
  obtain ⟨r₂, hr₂, hmem⟩ := exists_pos_eventually_preglue_add_continuousValue_mem hK₀ hu.mem hv.mem
    hu.tendstoUniformly_atTop hv.tendstoUniformly_atBot hK₀K q
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    (hmem.and (hξ0.norm.eventually_le_const (u := r₂) (by simpa using hr₂)))
  have hw := continuous_uncurry_preglue (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)
    hu.contDiff.continuous hv.contDiff.continuous
  let G : ℝ → C(ℝ × ℝ, V) := fun R ↦ ⟨fun z ↦ preglue x u v R z + continuousValue q (ξ R) z,
    (hw.comp (Continuous.prodMk_right R)).add (continuousValue q (ξ R)).continuous⟩
  refine ⟨max R₁ R₂, G, ?_, fun R hR ↦ ?_,
    tendstoLocallyUniformly_preglue_add_continuousValue_sub hξ0,
    tendstoLocallyUniformly_preglue_add_continuousValue_add hξ0⟩
  · refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
    have hξ' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ continuousValue q (ξ p.1))
        (Ioi (max R₁ R₂) ×ˢ univ) :=
      (continuousValue q).continuous.comp_continuousOn ((hξc.mono
        (Ioi_subset_Ioi (le_max_left _ _))).comp continuousOn_fst fun _ hp ↦ hp.1)
    exact hw.continuousOn.add (hξ'.eval continuousOn_snd)
  · obtain ⟨hR₁, hR₂'⟩ := max_lt_iff.1 hR
    obtain ⟨h0, hrR, h⟩ := hξ R hR₁
    obtain ⟨hmemR, hξr⟩ := hR₂ R hR₂'.le
    exact isConnectingTrajectory_preglue_add_continuousValue hq hqt hH hHper hJ hJper hK hJt
      (hu.mono hK₀K') (hv.mono hK₀K') hx₀ hx hx₁ (hmemR _ hξr) ((h _ h0 hrR).2 rfl)

end TauCeti.SymplecticForm
