/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Convergence
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Limit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of connecting trajectories

Let `K` be a compact set on which `ω` tames the almost complex structures `J_t` and in which all
one-periodic orbits are nondegenerate, for a Hamiltonian whose suspended vector field is globally
Lipschitz, so that the time-one flow is defined. A sequence of nonstationary connecting trajectories
`u_k` of the Floer equation in `K` between the same orbits `x₀` and `x₁` has a
subsequence that converges to a broken trajectory, a chain of nonstationary connecting trajectories
`x₀ = y₀ → y₁ → ⋯ → y_{ℓ + 1} = x₁`
(`TauCeti.SymplecticForm.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_floer`). For
smooth data the members of the chain are again connecting trajectories in `K`
(`IsConnectingTrajectory.exists_subseq_forall_tendstoLocallyUniformly_comp_add`).
This file also treats the case in which an index excludes breaking.

Let `μ` be a real-valued function of loops that increases by at least one from the negative to the
positive end of every nonstationary connecting trajectory in `K`. If `μ x₁ < μ x₀ + 2`, the chain
has only one member. Then, after translation, a subsequence of the `u_k` converges *uniformly on the
plane* to a connecting trajectory from `x₀` to `x₁`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_subseq_tendstoUniformly_comp_add`). For
regular data the Conley–Zehnder index is such a function.

Uniform convergence is stronger than the locally uniform convergence on which the compactness
theorem rests, and is the convergence to which a local uniqueness theorem applies. It holds because
no energy escapes to the ends: the trajectories are uniformly close to `x₀` and `x₁` near the ends
(`TauCeti.SymplecticForm.IsConnectingTrajectory.tendstoUniformly_of_tendstoLocallyUniformly`).

Connecting trajectories with common ends have the same energy, so that their pointwise convergence
to a `C¹` map implies the locally uniform convergence of their derivatives
(`TauCeti.SymplecticForm.IsConnectingTrajectory.tendstoLocallyUniformly_fderiv`).

The limits given by the compactness theorem are of class `C¹`, and connecting trajectories are
smooth by definition. The passage between the two is elliptic regularity
(`TauCeti.SymplecticForm.contDiffOn_of_isComplexLinearMap_perturbedFDeriv`).

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Chain

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V}

namespace IsConnectingTrajectory

/-- **A chain of trajectories raises `μ` by its length.** Let `μ` be a function of loops that
increases by at least one along every nonstationary connecting trajectory in `K` between orbits. If
`g j` is a nonstationary connecting trajectory in `K` from the orbit `y j` to the orbit `y (j + 1)`
for every `j ≤ ℓ`, then `μ` increases by at least `ℓ + 1` from `y 0` to `y (ℓ + 1)`. -/
theorem add_natCast_add_one_le_of_forall_isConnectingTrajectory (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    {ℓ : ℕ} {y : Fin (ℓ + 2) → ℝ → V} {g : Fin (ℓ + 1) → ℝ × ℝ → V}
    (hy : ∀ i t, HasDerivAt (y i) (ω.hamiltonianVectorField (H t) (y i t)) t)
    (hg : ∀ j, ω.IsConnectingTrajectory H J K (y j.castSucc) (y j.succ) (g j))
    (hgns : ∀ j, ∃ s t, g j (s, t) ≠ g j (0, t)) :
    μ (y 0) + ℓ + 1 ≤ μ (y (Fin.last (ℓ + 1))) := by
  have hchain := Fin.add_nsmul_le_last_of_add_le_succ (m := fun i ↦ μ (y i)) (a := 1)
    fun j ↦ hμ _ _ (hy j.castSucc) (hy j.succ) _ (hg j) (hgns j)
  simpa only [nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, ← add_assoc] using hchain

/-- A chain with a single member `g 0`, from `y 0 = x₀` to `y 1 = x₁`, is a connecting trajectory
from `x₀` to `x₁`. -/
theorem isConnectingTrajectory_of_forall_fin_one {y : Fin 2 → ℝ → V} {g : Fin 1 → ℝ × ℝ → V}
    (hy₀ : y 0 = x₀) (hy₁ : y (Fin.last 1) = x₁)
    (hg : ∀ j, ω.IsConnectingTrajectory H J K (y j.castSucc) (y j.succ) (g j)) :
    ω.IsConnectingTrajectory H J K x₀ x₁ (g 0) := by
  have h := hg 0
  rwa [Fin.castSucc_zero, ← Fin.last_zero, Fin.succ_last, hy₀, hy₁] at h

end IsConnectingTrajectory

end Chain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V}

namespace IsConnectingTrajectory

/-- **Pointwise limits of connecting trajectories are limits in `C¹`.** If connecting trajectories
`w_k` between the same orbits `x₀` and `x₁`, in a compact set `K` on which `ω` tames `J`, converge
pointwise to a `C¹` map `f` along a countably generated filter, then their derivatives converge to
that of `f`, locally uniformly. The limit need not be a connecting trajectory from `x₀` to
`x₁`. -/
theorem tendstoLocallyUniformly_fderiv {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, ω.IsConnectingTrajectory H J K x₀ x₁ (w k))
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) {f : ℝ × ℝ → V}
    (hf : ContDiff ℝ 1 f)
    (hlim : ∀ z, Tendsto (fun k ↦ w k z) l (𝓝 (f z))) :
    TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ f) l := by
  -- The energies of the `w_k` are all equal, so their derivatives are uniformly bounded.
  obtain ⟨M, hM⟩ := ω.exists_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le hH hHper
    hJ hK hJt (ω.hamiltonianAction H x₁ - ω.hamiltonianAction H x₀)
  have hwM (k : ι) := hM (hw k).contDiff (fun s t ↦ (hw k).periodic s t) (hw k).isComplexLinearMap
    (hw k).mem ((hw k).lintegral_floerEnergyDensity_eq hH hHper hJ hK hJt hx₀ hx₁).le
  -- Convergence in the compact-open topology is detected by sequences.
  let F (k : ι) : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) :=
    ⟨fderiv ℝ (w k), ((hw k).contDiff_nat 1).continuous_fderiv one_ne_zero⟩
  let F' : C(ℝ × ℝ, ℝ × ℝ →L[ℝ] V) := ⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩
  have hF : Tendsto F l (𝓝 F') → TendstoLocallyUniformly (fun k ↦ ⇑(F k)) F' l :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
  refine hF (tendsto_of_seq_tendsto fun k hk ↦ ?_)
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2
    (tendstoLocallyUniformly_fderiv_of_floer_of_periodic hH hHper isOpen_univ
      (hJ.of_le one_le_two).contDiffOn hJper (fun n ↦ (hw (k n)).contDiff)
      (fun n ↦ (hw (k n)).periodic) (fun n z _ ↦ (hw (k n)).isComplexLinearMap z)
      (fun _ _ ↦ ⟨M, fun n z _ ↦ hwM (k n) z⟩) (fun _ ↦ mem_univ _)
      fun z ↦ (hlim z).comp hk).2.1

/-- **No energy escapes to the ends.** Connecting trajectories `w_n` from `x₀` to `x₁` that converge
locally uniformly to a connecting trajectory with the same ends are close to `x₀` and `x₁` near the
ends, uniformly in `n`. -/
private theorem exists_eventually_norm_sub_le_ends
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {w : ℕ → ℝ × ℝ → V} (hw : ∀ n, ω.IsConnectingTrajectory H J K x₀ x₁ (w n))
    {g : ℝ × ℝ → V} (hg : ω.IsConnectingTrajectory H J K x₀ x₁ g)
    (hlim : TendstoLocallyUniformly w g atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ᶠ n in atTop, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -T → ‖w n (s, t) - x₀ t‖ ≤ ε) ∧ (T ≤ s → ‖w n (s, t) - x₁ t‖ ≤ ε) := by
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hKW : (univ : Set ℝ) ×ˢ K ⊆ univ := subset_univ _
  obtain ⟨M, hM⟩ := ω.exists_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le hH2 hHper
    hJ hK hJt (ω.hamiltonianAction H x₁ - ω.hamiltonianAction H x₀)
  have hd : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ g) atTop :=
    (tendstoLocallyUniformly_fderiv_of_floer_of_periodic hH2 hHper isOpen_univ
      (hJ.of_le one_le_two).contDiffOn hJper (fun n ↦ (hw n).contDiff) (fun n ↦ (hw n).periodic)
      (fun n z _ ↦ (hw n).isComplexLinearMap z)
      (fun _ _ ↦ ⟨M, fun n z _ ↦ hM (hw n).contDiff (fun s t ↦ (hw n).periodic s t)
        (hw n).isComplexLinearMap (hw n).mem
        ((hw n).lintegral_floerEnergyDensity_eq hH2 hHper hJ hK hJt hx₀ hx₁).le z⟩)
      (fun _ ↦ mem_univ _) hlim.tendsto_at).2.1
  have hzero (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := add_zero z
  -- The positive end, where the trajectories stay close to `x₁`.
  obtain ⟨T₁, hT₁⟩ := exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd
    (l := atTop) hH hHper isOpen_univ hJ.contDiffOn hJper hK hKW hJt hL hnd hg.right_periodic hx₁
    (hg.right_mem hK.isClosed) (hg.contDiff_nat 1) (hg.tendstoUniformly_atTop.tendsto_at 0)
    (hg.tendsto_hamiltonianAction_atTop hH2 hHper hJ hK hJt hx₁) (w := w) (R := fun _ ↦ 0)
    (fun n ↦ (hw n).contDiff_nat 3) (fun n ↦ (hw n).periodic) (fun n _ _ ↦ (hw n).mem _)
    (fun n z _ ↦ (hw n).isComplexLinearMap z)
    (.of_forall fun n ↦ (hw n).tendsto_hamiltonianAction_atTop hH2 hHper hJ hK hJt hx₁)
    (by simpa only [hzero] using hlim) (by simpa only [hzero] using hd) ε hε
  -- The negative end, where the trajectories stay close to `x₀`.
  obtain ⟨T₀, hT₀⟩ := exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd
    (l := atTop) hH hHper isOpen_univ hJ.contDiffOn hJper hK hKW hJt hL hnd hg.left_periodic hx₀
    (hg.left_mem hK.isClosed) (hg.contDiff_nat 1) (hg.tendstoUniformly_atBot.tendsto_at 0)
    (hg.tendsto_hamiltonianAction_atBot hH2 hHper hJ hK hJt hx₀)
    (w := fun n z ↦ w n (z + ((n : ℝ), 0))) (R := fun n ↦ n) tendsto_natCast_atTop_atTop
    (fun n ↦ ((hw n).comp_add_right n).contDiff_nat 3)
    (fun n ↦ ((hw n).comp_add_right n).periodic) (fun n _ _ ↦ (hw n).mem _)
    (fun n z _ ↦ ((hw n).comp_add_right n).isComplexLinearMap z)
    (.of_forall fun n ↦
      ((hw n).comp_add_right n).tendsto_hamiltonianAction_atBot hH2 hHper hJ hK hJt hx₀)
    (by simpa using hlim) (by simpa [fderiv_comp_add_right] using hd) ε hε
  refine ⟨max T₀ T₁, ?_⟩
  filter_upwards [hT₁, hT₀] with n h₁ h₀ s t ht
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa using (h₀ (s - n)).1 (s - n, t) ⟨⟨le_rfl, by linarith [le_max_left T₀ T₁]⟩, ht⟩
  · exact (h₁ s).1 (s, t) ⟨⟨by linarith [le_max_right T₀ T₁], le_rfl⟩, ht⟩

/-- **Translates that converge locally uniformly to a trajectory with the same ends converge
uniformly.** Let `w_n` be connecting trajectories from the orbit `x₀` to the orbit `x₁` in the
compact set `K`, on which `ω` tames `J` and in which all one-periodic orbits are nondegenerate, for
a Hamiltonian whose suspended vector field is globally Lipschitz. If the `w_n` converge locally
uniformly to a connecting trajectory `g` from `x₀` to `x₁`, then they converge uniformly on the
plane. -/
theorem tendstoUniformly_of_tendstoLocallyUniformly
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {w : ℕ → ℝ × ℝ → V} (hw : ∀ n, ω.IsConnectingTrajectory H J K x₀ x₁ (w n))
    {g : ℝ × ℝ → V} (hg : ω.IsConnectingTrajectory H J K x₀ x₁ g)
    (hlim : TendstoLocallyUniformly w g atTop) :
    TendstoUniformly w g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := exists_eventually_norm_sub_le_ends hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁ hw hg
    hlim (by positivity : 0 < ε / 3)
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 hg.tendstoUniformly_atTop (ε / 2) (half_pos hε))
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.1 hg.tendstoUniformly_atBot (ε / 2) (half_pos hε))
  have hmid := Metric.tendstoUniformlyOn_iff.1 (hlim.tendstoUniformlyOn
    ((isCompact_Icc (a := min S₀ (-T)) (b := max S₁ T)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))) ε hε
  filter_upwards [hT, hmid] with n h₀₁ hm
  -- By periodicity, it suffices to consider the strip.
  suffices hstrip : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, dist (g (s, t)) (w n (s, t)) < ε by
    rintro ⟨s, t⟩
    rw [← (hg.periodic s).apply_fract t, ← ((hw n).periodic s).apply_fract t]
    exact hstrip s _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  intro s t ht
  rcases le_or_gt (max S₁ T) s with hs | hs
  · have hw₁ := (h₀₁ s t ht).2 ((le_max_right _ _).trans hs)
    have hg₁ := hS₁ s ((le_max_left _ _).trans hs) t
    rw [dist_eq_norm] at hg₁
    rw [dist_eq_norm']
    linarith [norm_sub_le_norm_sub_add_norm_sub (w n (s, t)) (x₁ t) (g (s, t))]
  rcases le_or_gt s (min S₀ (-T)) with hs' | hs'
  · have hw₀ := (h₀₁ s t ht).1 (hs'.trans (min_le_right _ _))
    have hg₀ := hS₀ s (hs'.trans (min_le_left _ _)) t
    rw [dist_eq_norm] at hg₀
    rw [dist_eq_norm']
    linarith [norm_sub_le_norm_sub_add_norm_sub (w n (s, t)) (x₀ t) (g (s, t))]
  · exact hm (s, t) ⟨⟨hs'.le, hs.le⟩, ht⟩

/-- **Compactness of connecting trajectories up to breaking.** Let `H` and `J` be smooth and
one-periodic in time, with `J` tamed by `ω` on the compact set `K` and the suspended Hamiltonian
vector field of `H` globally Lipschitz, and let all one-periodic orbits in `K` be nondegenerate.
Every sequence of nonstationary connecting trajectories in `K` between the orbits `x₀` and `x₁` has
a subsequence that converges to a broken trajectory: there are orbits
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁`, nonstationary connecting trajectories `g j` in `K` from `y j` to
`y (j + 1)`, and shifts `τ j`, consecutive ones drifting apart, such that the translates of the
subsequence by `τ j` converge locally uniformly to `g j`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ k, ω.IsConnectingTrajectory H J K x₀ x₁ (u k))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → V, ∃ y : Fin (ℓ + 2) → ℝ → V,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i t, HasDerivAt (y i) (ω.hamiltonianVectorField (H t) (y i t)) t) ∧
      (∀ j, ω.IsConnectingTrajectory H J K (y j.castSucc) (y j.succ) (g j)) ∧
      (∀ j, ∃ s t, g j (s, t) ≠ g j (0, t)) ∧
      (∀ j, TendstoLocallyUniformly (fun n z ↦ u (φ n) (z + (τ j n, 0))) (g j) atTop) ∧
      ∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop := by
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (by simp)
  have hJ2 := hJ.of_le (m := 2) (by simp)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy₀, hy₁, hy, -, hconv, hdiv, hg, hends, henergy, -⟩ :=
    exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_floer hH3 hHper hJ2 hJper hK hJt hL hnd
      (fun k ↦ (hu k).contDiff) (fun k ↦ (hu k).periodic) (fun k ↦ (hu k).mem)
      (fun k ↦ (hu k).isComplexLinearMap)
      (fun k ↦ ((hu k).lintegral_floerEnergyDensity_eq (hH3.of_le (by norm_num)) hHper hJ2 hK hJt
        hx₀ hx₁).le) hns (hu 0).left_periodic hx₀ (hu 0).right_periodic hx₁
      (fun k ↦ (hu k).tendstoUniformly_atBot) (fun k ↦ (hu k).tendstoUniformly_atTop)
  have hlim (j) (z) : Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z)) :=
    (hconv j).tendsto_at z
  have hHz : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (uncurry fun w : ℝ × ℝ ↦ H w.2) :=
    contDiff_uncurry_cylindrical (hH.of_le (by simp))
  refine ⟨φ, hφ, ℓ, τ, g, y, hy₀, hy₁, fun i ↦ (hy i).2, fun j ↦ ?_, fun j ↦ (hg j).2.2,
    hconv, hdiv⟩
  -- Every level is a connecting trajectory.
  exact
    { contDiff := contDiffOn_univ.1 <| ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv
        isOpen_univ isOpen_univ
        (hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        contDiffOn_const hHz.contDiffOn (fun _ _ ↦ mem_univ _) (hg j).1.contDiffOn
        fun z _ ↦ (hg j).2.1 z
      periodic := fun s t ↦ tendsto_nhds_unique (hlim j (s, t + 1))
        ((hlim j (s, t)).congr fun n ↦ by
          simpa using ((hu (φ n)).periodic (s + τ j n) t).symm)
      mem := fun z ↦ hK.isClosed.mem_of_tendsto (hlim j z)
        (.of_forall fun n ↦ (hu (φ n)).mem _)
      isComplexLinearMap := (hg j).2.1
      lintegral_floerEnergyDensity_ne_top := (henergy j).trans_ne ENNReal.ofReal_ne_top
      tendstoUniformly_atBot := (hends j).1
      tendstoUniformly_atTop := (hends j).2 }

/-- **Compactness of connecting trajectories that cannot break.** Let `H` and `J` be smooth and
one-periodic in time, with `J` tamed by `ω` on the compact set `K` and the suspended Hamiltonian
vector field of `H` globally Lipschitz, let all one-periodic orbits in `K` be nondegenerate, and let
`μ` be a function of loops with `μ y₀ + 1 ≤ μ y₁` whenever there is a nonstationary connecting
trajectory in `K` from the orbit `y₀` to the orbit `y₁`. If `x₀` and `x₁` are orbits with
`μ x₁ < μ x₀ + 2`, then every sequence of nonstationary connecting trajectories in `K` from `x₀` to
`x₁` has a subsequence whose
translates, by suitable shifts in the `s` direction, converge uniformly on the plane to a
nonstationary connecting trajectory from `x₀` to `x₁`. -/
theorem exists_subseq_tendstoUniformly_comp_add
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 2) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ k, ω.IsConnectingTrajectory H J K x₀ x₁ (u k))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, ∃ g : ℝ × ℝ → V,
      ω.IsConnectingTrajectory H J K x₀ x₁ g ∧ (∃ s t, g (s, t) ≠ g (0, t)) ∧
        TendstoUniformly (fun n z ↦ u (φ n) (z + (τ n, 0))) g atTop := by
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy₀, hy₁, hy, hlevel, hgns, hconv, -⟩ :=
    exists_subseq_forall_tendstoLocallyUniformly_comp_add hH hHper hJ hJper
      hK hJt hL hnd hx₀ hx₁ hu hns
  -- The index increases by at least one along every level, so there is only one level.
  have hℓ : ℓ = 0 := by
    have hchain := add_natCast_add_one_le_of_forall_isConnectingTrajectory μ hμ hy hlevel hgns
    rw [hy₀, hy₁] at hchain
    have hlt : (ℓ : ℝ) < 1 := by linarith
    exact Nat.lt_one_iff.1 (mod_cast hlt)
  subst hℓ
  have hg0 := isConnectingTrajectory_of_forall_fin_one hy₀ hy₁ hlevel
  exact ⟨φ, hφ, τ 0, g 0, hg0, hgns 0, tendstoUniformly_of_tendstoLocallyUniformly
    (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hJper hK hJt hL hnd hx₀ hx₁
    (fun n ↦ (hu (φ n)).comp_add_right (τ 0 n)) hg0 (hconv 0)⟩

end IsConnectingTrajectory

end TauCeti.SymplecticForm
