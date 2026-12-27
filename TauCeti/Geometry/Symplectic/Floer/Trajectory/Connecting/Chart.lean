/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.ContDiff.Translation
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Fredholm.LevelSet.Compact
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Isolation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Charts of the moduli space of connecting trajectories

Let `H` be a time-dependent Hamiltonian on a symplectic vector space `(V, ω)`, let `K` be a compact
set in which its one-periodic orbits are nondegenerate, and let `x₀ ≠ x₁` be two of them. Let `w` be
a connecting trajectory from `x₀` to `x₁` in the interior of `K` which is *regular*: for some
`2 < q < ∞` its linearized operator `D_w : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` is onto. This file
shows that near the class of `w` the moduli space of connecting trajectories in `K` modulo
translation is homeomorphic to an open subset of `ℝ^d`, where `d + 1` is the dimension of the kernel
of `D_w` (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingModuliSpace`). If this
holds at every trajectory, the moduli space, which is Hausdorff
(`TauCeti.SymplecticForm.t2Space_connectingModuliSpace`) and second countable, is a topological
manifold of dimension `d`
(`TauCeti.SymplecticForm.nonempty_chartedSpace_connectingModuliSpace`).

For `d = 1` this is the one-dimensional moduli space in which each broken trajectory is one end
(`TauCeti.SymplecticForm.exists_isOpenEmbedding_connectingModuliSpace`). That there are no other
ends, by compactness up to breaking, is not treated here. Together these facts give the relation
`∂² = 0` for the Floer differential.

The proof takes a slice of the translation action.

* **The zero set.** For small `ξ ∈ W^{1,q}`, the map `w + ξ` is a connecting trajectory exactly when
  `ξ` is a zero of a section that is strictly differentiable at `0`, with derivative `D_w`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_hasStrictFDerivAt_eventually_eq_zero_iff`).
* **The slice.** Let `l` be a functional with `l (∂_s w z₀) ≠ 0`. Since `∂_s w` lies in the kernel
  of `D_w`, the equation `l (ξ z₀) = 0` cuts the zero set transversally, and the implicit function
  theorem gives a chart of the slice in `ℝ^d`.
* **The slice meets every nearby orbit once.** A trajectory uniformly close to `w` has a small
  translate `w + ξ` with `l (ξ z₀) = 0`, and `ξ` is small in `W^{1,q}`
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.`
  `exists_pos_forall_exists_comp_add_eq_add_continuousValue`). Two small
  elements of the slice that are translates of each other are equal, by the convergence of
  derivatives of trajectories.

The slice therefore maps homeomorphically onto an open subset of the moduli space.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the manifolds of trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapters 8 and 9.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

/-- Maps `w + ξ`, for `w` with values in a compact set `K₀` and `ξ` small in `W^{1,q}`, take values
in a given neighbourhood of `K₀`. -/
private theorem eventually_forall_add_continuousValue_mem {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)] {w : ℝ × ℝ → V} {K₀ U : Set V}
    (hK₀ : IsCompact K₀) (hw : ∀ z, w z ∈ K₀) (hU : U ∈ 𝓝ˢ K₀) :
    ∀ᶠ ξ : CylinderSobolev.W1p V q in 𝓝 0, ∀ z, w z + continuousValue q ξ z ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := (Metric.hasBasis_nhdsSet_thickening hK₀).mem_iff.1 hU
  have h : Tendsto (fun ξ : CylinderSobolev.W1p V q ↦ ‖continuousValue q ξ‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuousValue (V := V) q).continuous.tendsto 0).norm
  filter_upwards [h.eventually_lt_const hδ] with ξ hξ z
  refine hδU (Metric.mem_thickening_iff.2 ⟨w z, hw z, ?_⟩)
  rw [dist_eq_norm, add_sub_cancel_left]
  exact ((continuousValue q ξ).norm_coe_le_norm z).trans_lt hξ

/-- The Sobolev embedding bounds the values of an element of `W^{1,q}` by its norm. -/
private theorem norm_continuousValue_apply_le_of_norm_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {q : ℝ≥0∞} [Fact (1 ≤ q)] {ξ : CylinderSobolev.W1p V q}
    {r : ℝ} (hξ : ‖ξ‖ ≤ r) (z : ℝ × ℝ) :
    ‖continuousValue q ξ z‖ ≤ ‖continuousValue (V := V) q‖ * r :=
  ((continuousValue q ξ).norm_coe_le_norm z).trans ((continuousValue q).le_opNorm_of_le hξ)

/-- An operator on `W^{1,q}` with a kernel of positive finite rank has a finite-dimensional kernel.
It is stated for a general operator, so that the linearized Floer operator is not unfolded. -/
private theorem finiteDimensional_ker_of_finrank_eq_succ {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : CylinderSobolev.W1p V q →L[ℝ] Lp V q stripMeasure} {d : ℕ}
    (h : Module.finrank ℝ T.ker = d + 1) : FiniteDimensional ℝ T.ker :=
  .of_finrank_eq_succ h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K K₀ : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

namespace IsConnectingTrajectory

variable {w : ℝ × ℝ → V}

/-- **Trajectories near a trajectory are weak solutions.** If `w` is a connecting trajectory in `K`
between orbits and `w + ξ` takes values in `K`, for `ξ ∈ W^{1,q}(ℝ × S¹, V)`, then `w + ξ` is a
connecting trajectory with the same ends exactly when it solves the Floer equation almost
everywhere. -/
theorem add_continuousValue_iff_ae_floer (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hw : ω.IsConnectingTrajectory H J K x₀ x₁ w) {ξ : CylinderSobolev.W1p V q}
    (hmem : ∀ z, w z + continuousValue q ξ z ∈ K) :
    ω.IsConnectingTrajectory H J K x₀ x₁ (fun z ↦ w z + continuousValue q ξ z) ↔
      ∀ᵐ z ∂stripMeasure,
        fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
            (J z.2 (w z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H z.2) (w z + continuousValue q ξ z)) = 0 := by
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  refine ⟨fun h ↦ ?_, fun hξ ↦ ?_⟩
  · have hsub : (fun z ↦ w z + continuousValue q ξ z) - w = continuousValue q ξ :=
      funext fun z ↦ add_sub_cancel_left _ _
    have hξ1 : ContDiff ℝ 1 (continuousValue q ξ) :=
      hsub ▸ (h.contDiff_nat 1).sub (hw.contDiff_nat 1)
    have := ω.ae_floer_add_of_floerOperator_eq_zero hq hqt
      ((hw.contDiff_nat 1).differentiable one_ne_zero)
      ((h.contDiff_nat 1).differentiable one_ne_zero) hw.periodic h.periodic
      (fun z _ ↦ h.floerOperator_eq_zero z) (hsub ▸ ae_eq_jet_continuousValue hq hqt ξ hξ1)
    simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using this
  · obtain ⟨M, hM⟩ := hw.exists_forall_norm_fderiv_le (hH.of_le h2) hHper (hJ.of_le h2) hK hJt
    exact isConnectingTrajectory_add_continuousValue hq hqt hH hHper hJ hJper hK hJt hx₀ hx₁
      hw.contDiff hw.periodic hw.tendstoUniformly_atBot hw.tendstoUniformly_atTop
      (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hM z)) hmem hξ

/-- **Trajectories near a trajectory are the zeros of a section.** Let `w` be a connecting
trajectory between orbits in a compact set `K₀` of which `K` is a neighbourhood, where `K` is
compact and `ω` tames `J` on `K`, and let `2 < q < ∞`. There is a map
`S : W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` with `S 0 = 0`, strictly differentiable at `0` with
derivative the linearized operator `D_w`, such that, for small `ξ`, the map `w + ξ` is a connecting
trajectory in `K` with the ends of `w` exactly when `S ξ = 0`. -/
theorem exists_hasStrictFDerivAt_eventually_eq_zero_iff (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hw : ω.IsConnectingTrajectory H J K₀ x₀ x₁ w) :
    ∃ S : CylinderSobolev.W1p V q → Lp V q stripMeasure, S 0 = 0 ∧
      HasStrictFDerivAt S (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w) 0 ∧
      ∀ᶠ ξ in 𝓝 0, S ξ = 0 ↔
        ω.IsConnectingTrajectory H J K x₀ x₁ fun z ↦ w z + continuousValue q ξ z := by
  have hwK := hw.mono (subset_of_mem_nhdsSet hK₀K)
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := mod_cast le_top
  -- Truncate the data outside a neighbourhood of `K₀`.
  obtain ⟨J', H', hJ', hH', -, -, hKJ, A, hJC, hJ'K, hJ'L, hG'K, hG'L⟩ :=
    ω.exists_floerData_eventually_nhdsSet_eq_and_bounds (n := 2) le_rfl
      (J := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) (hJ.of_le (hle 2)) (H := H)
      (hH.of_le (hle 3)) (fun t ↦ by simp only [hJper t]) hHper hK₀
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ :=
    ω.floerData_of_contDiff (hJ'.of_le (by norm_num)) (hH'.of_le (by norm_num))
  obtain ⟨B, hB⟩ := hwK.exists_forall_norm_fderiv_le (hH.of_le (hle 2)) hHper (hJ.of_le (hle 2)) hK
    hJt
  have hwB (z : ℝ × ℝ) : ‖fderiv ℝ w z (0, 1)‖ ≤ B :=
    (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hB z)
  have hwm := hw.contDiff.continuous.aestronglyMeasurable (μ := stripMeasure)
  refine ⟨ω.floerSection (continuousValue q) (fun p ↦ J' p.2) (fun _ _ ↦ 0) (fun p ↦ H' p.2) w,
    floerSection_zero .., ?_, ?_⟩
  · rw [← ω.floerSobolevOperator_congr_data_of_eventually_nhdsSet q hKJ hw.mem]
    exact hasStrictFDerivAt_floerSection_zero hq hqt hJc hGc hJ'c hG'c hwm hwB (fun z ↦ hJC z.2) hJd
      (fun z ↦ hJ'K z.2)
      (LipschitzWith.uniformEquicontinuous (fun (z : ℝ × ℝ) y ↦ fderiv ℝ (J' z.2) y) A
        fun z ↦ hJ'L z.2) hGd hG'K
      (LipschitzWith.uniformEquicontinuous _ A hG'L) (fun z ↦ (hX z _).1) fun z ↦ (hX z _).2
  -- Near `K₀` the truncated data and the original ones give the same equation.
  filter_upwards [eventually_forall_add_continuousValue_mem hK₀ hw.mem hK₀K,
    eventually_forall_add_continuousValue_mem hK₀ hw.mem
      (ω.eventually_nhdsSet_forall_hamiltonianVectorField_eq hKJ)] with ξ hξK hξ
  rw [floerSection_eq_zero_iff (fst_ae_eq_continuousValue hq hqt) hJc hGc hwm hwB (fun z ↦ hJC z.2)
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z.2))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z))
    (.of_forall fun z ↦ (ω.floerOperator_congr_data_of_eventually_nhdsSet hKJ (hw.mem z)).trans
      (hw.floerOperator_eq_zero z)) ξ,
    hwK.add_continuousValue_iff_ae_floer hq hqt hH hHper hJ hJper hK hJt hx₀ hx₁ hξK]
  refine eventually_congr (.of_forall fun z ↦ ?_)
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero, (hξ z z.2).1, (hξ z z.2).2]

/-- **The slice of the translation action at a regular trajectory.** Let `w` be a connecting
trajectory between nondegenerate orbits in a compact set `K₀` of which `K` is a neighbourhood, whose
linearized operator on `W^{1,q}(ℝ × S¹, V)` is onto with a kernel of dimension `d + 1`, and let `l`
be a functional with `l (∂_s w z₀) ≠ 0`. For small `r > 0`, the set of the `ξ ∈ W^{1,q}` of norm at
most `r` with `l (ξ z₀) = 0` for which `w + ξ` is a connecting trajectory in `K` is compact, and the
set of those of norm less than `r` is homeomorphic to an open subset of `ℝ^d`. -/
theorem eventually_isCompact_and_exists_isOpenEmbedding_slice (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hw : ω.IsConnectingTrajectory H J K₀ x₀ x₁ w)
    (hs : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w))
    {d : ℕ} (hd : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) w).ker = d + 1)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ w z₀ (1, 0)) ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCompact {ξ : CylinderSobolev.W1p V q | ‖ξ‖ ≤ r ∧ ω.IsConnectingTrajectory H J K x₀ x₁
        (fun z ↦ w z + continuousValue q ξ z) ∧ l (continuousValue q ξ z₀) = 0} ∧
      ∃ e : {ξ : CylinderSobolev.W1p V q | ‖ξ‖ < r ∧ ω.IsConnectingTrajectory H J K x₀ x₁
        (fun z ↦ w z + continuousValue q ξ z) ∧ l (continuousValue q ξ z₀) = 0} →
          EuclideanSpace ℝ (Fin d), IsOpenEmbedding e := by
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := mod_cast le_top
  obtain ⟨S, hS0, hS, hSiff⟩ := hw.exists_hasStrictFDerivAt_eventually_eq_zero_iff hq hqt hH hHper
    hJ hJper hK hJt hK₀ hK₀K hx₀ hx₁
  have := finiteDimensional_ker_of_finrank_eq_succ hd
  obtain ⟨x, hx, hxw⟩ := hw.exists_mem_ker_floerSobolevOperator_continuousValue_eq hq hqt
    (hH.of_le (hle 3)) hHper (hJ.of_le (hle 2)) hJper hK₀
    (fun t y hy ↦ hJt t y (subset_of_mem_nhdsSet hK₀K hy)) hL hx₀ hnd₀ hx₁ hnd₁
    ((LinearMap.range_eq_top.2 hs).symm ▸ isClosed_univ)
  generalize ω.floerSobolevOperator q (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun w ↦ H w.2) w = D at hs hd hS hx this
  -- The slice functional does not vanish on the kernel of `D_w`, which contains `∂_s w`.
  let ℓ : CylinderSobolev.W1p V q →L[ℝ] ℝ :=
    l ∘L BoundedContinuousFunction.evalCLM ℝ z₀ ∘L continuousValue q
  have hℓ (ξ : CylinderSobolev.W1p V q) : ℓ ξ = l (continuousValue q ξ z₀) := rfl
  have hsurj : Surjective (D.prod ℓ) :=
    (ContinuousLinearMap.surjective_prod_iff D ℓ).2 ⟨hs, LinearMap.surjective
      (f := (ℓ.domRestrict D.ker : D.ker →ₗ[ℝ] ℝ)) fun h0 ↦ hl <| by
        simpa [hℓ, hxw] using LinearMap.congr_fun h0 ⟨x, hx⟩⟩
  have hker : Module.finrank ℝ (D.prod ℓ).ker = d := by
    have := (ContinuousLinearMap.surjective_prod_iff_finrank_ker_add D ℓ hs).1 hsurj
    rw [hd, Module.finrank_self] at this
    omega
  have hΦ := eventually_isCompact_and_exists_isOpenEmbedding_levelSet
    (hS.prodMk ℓ.hasStrictFDerivAt) hsurj
    (ContinuousLinearMap.isFredholm_prod_iff.2 (.of_surjective hs)) hker
  obtain ⟨ε, hε, hεS⟩ := Metric.eventually_nhds_iff.1 hSiff
  filter_upwards [hΦ, Ioo_mem_nhdsGT hε] with r ⟨hr, e, he⟩ hrε
  have hiff (ξ : CylinderSobolev.W1p V q) (hξ : ‖ξ‖ ≤ r) : (S ξ, ℓ ξ) = (S 0, ℓ 0) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ (fun z ↦ w z + continuousValue q ξ z) ∧
        l (continuousValue q ξ z₀) = 0 := by
    rw [hS0, map_zero, Prod.mk_inj, hεS (by simpa using hξ.trans_lt hrε.2), hℓ]
  constructor
  · convert hr using 1
    ext ξ
    simpa using fun hξ ↦ (hiff ξ hξ).symm
  · have heq : {ξ : CylinderSobolev.W1p V q | ‖ξ‖ < r ∧ ω.IsConnectingTrajectory H J K x₀ x₁
        (fun z ↦ w z + continuousValue q ξ z) ∧ l (continuousValue q ξ z₀) = 0} =
          Metric.ball 0 r ∩ {ξ | (S ξ, ℓ ξ) = (S 0, ℓ 0)} := by
      ext ξ
      simpa using fun hξ ↦ (hiff ξ (le_of_lt hξ)).symm
    exact ⟨_, ((EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.isOpenEmbedding.comp he).comp
      (Homeomorph.setCongr heq).isOpenEmbedding⟩

/-- **Trajectories near a trajectory meet the slice.** Let `w` be a connecting trajectory in the
compact set `K` between nondegenerate orbits, whose linearized operator on `W^{1,q}(ℝ × S¹, V)` has
closed range and a finite-dimensional kernel, and let `l` be a functional with
`l (∂_s w z₀) ≠ 0`. For every `ρ > 0`, a connecting trajectory with the ends of `w` that is
uniformly close enough to `w` has a translate `w + ξ` with `ξ ∈ W^{1,q}` of norm at most `ρ` and
`l (ξ z₀) = 0`. -/
theorem exists_pos_forall_exists_comp_add_eq_add_continuousValue (hq : 2 < q) (hqt : q ≠ ∞)
    (hw : ω.IsConnectingTrajectory H J K x₀ x₁ w)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hcl : IsClosed ((ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      w).range : Set (Lp V q stripMeasure)))
    [FiniteDimensional ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
      w).ker]
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ w z₀ (1, 0)) ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v → (∀ z, ‖v z - w z‖ ≤ η) →
      ∃ (c : ℝ) (ξ : CylinderSobolev.W1p V q), ‖ξ‖ ≤ ρ ∧ l (continuousValue q ξ z₀) = 0 ∧
        ∀ z, v (z + (c, 0)) = w z + continuousValue q ξ z := by
  obtain ⟨δ, hδ, C, -, hnear⟩ := hw.exists_pos_forall_exists_ae_eq_jet_and_norm_le hq hqt hH hHper
    hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ hcl
  obtain ⟨M, hM⟩ := hw.exists_forall_norm_fderiv_le (hH.of_le (by norm_num)) hHper hJ hK hJt
  have hwd := (hw.contDiff_nat 1).differentiable one_ne_zero
  by_contra! hcon
  choose v hv hvw hne using fun n : ℕ ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- The crossing of the hyperplane `l = l (w z₀)` persists, at small translations.
  obtain ⟨c, hc, hcl⟩ := exists_tendsto_eventually_apply_add_smul_eq_of_hasLineDerivAt univ_mem
    (.of_forall fun n ↦ (hv n).contDiff.continuous.continuousOn)
    (.of_forall fun z ↦ tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hvw n z) h0))
    ((hwd z₀).hasFDerivAt.hasLineDerivAt (1, 0)) hl
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + M * |c n|) atTop (𝓝 0) := by
    simpa using h0.add (hc.abs.const_mul M)
  have hCε : Tendsto (fun n : ℕ ↦ C * (1 / ((n : ℝ) + 1) + M * |c n|)) atTop (𝓝 0) := by
    simpa using hε.const_mul C
  obtain ⟨n, hn, hnδ, hnρ⟩ :=
    (hcl.and ((hε.eventually_le_const hδ).and (hCε.eventually_le_const hρ))).exists
  have hvc := (hv n).comp_add_right (c n)
  obtain ⟨ξ, hξj, hξ⟩ := hnear _ hvc _ hnδ fun z ↦ by
    simpa using hwd.norm_comp_add_sub_le hM (hvw n) (c n, 0) z
  have hξv := coe_continuousValue_eq_of_ae_eq_jet hq hqt
    ((hvc.contDiff_nat 1).continuous.sub (hw.contDiff_nat 1).continuous)
    (fun s t ↦ congrArg₂ (· - ·) (hvc.periodic s t) (hw.periodic s t)) ξ hξj
  obtain ⟨z, hz⟩ := hne n (c n) ξ (hξ.trans hnρ) (by
    simpa [hξv, sub_eq_zero] using hn)
  exact hz (by simp [hξv])

/-- **Small elements of the slice are different modulo translation.** Let `w` be a connecting
trajectory in the compact set `K` between different orbits, and let `l` be a functional with
`l (∂_s w z₀) ≠ 0`. If `ξ` and `η` are small in `W^{1,q}(ℝ × S¹, V)` with
`l (ξ z₀) = l (η z₀) = 0`, and `w + η` is a connecting trajectory of which `w + ξ` is a translate,
then `ξ = η`. -/
theorem exists_pos_forall_eq_of_comp_add_eq (hq : 2 < q) (hqt : q ≠ ∞)
    (hw : ω.IsConnectingTrajectory H J K x₀ x₁ w)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ w z₀ (1, 0)) ≠ 0) :
    ∃ r > 0, ∀ ξ η : CylinderSobolev.W1p V q, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
      ω.IsConnectingTrajectory H J K x₀ x₁ (fun z ↦ w z + continuousValue q η z) →
      l (continuousValue q ξ z₀) = 0 → l (continuousValue q η z₀) = 0 → ∀ c : ℝ,
      (∀ z, w (z + (c, 0)) + continuousValue q η (z + (c, 0)) = w z + continuousValue q ξ z) →
        ξ = η := by
  by_contra! hcon
  choose ξ η hξ hη hwη hlξ hlη c hc hξη using fun n : ℕ ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hsmall {ζ : ℕ → CylinderSobolev.W1p V q} (hζ : ∀ n, ‖ζ n‖ ≤ 1 / ((n : ℝ) + 1))
      (z : ℕ → ℝ × ℝ) :
      Tendsto (fun n ↦ continuousValue q (ζ n) (z n)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ‖continuousValue (V := V) q‖
    rw [mul_zero] at h
    exact squeeze_zero_norm (fun n ↦ norm_continuousValue_apply_le_of_norm_le (hζ n) (z n)) h
  -- The translations tend to zero, since the translates of `w` converge to `w`.
  have hc0 : Tendsto c atTop (𝓝 0) := hw.tendsto_zero_of_tendsto_comp_add hne fun z ↦ by
    have h := ((hsmall hξ fun _ ↦ z).const_add (w z)).sub (hsmall hη fun n ↦ z + (c n, 0))
    simp only [add_zero, sub_zero] at h
    exact h.congr fun n ↦ sub_eq_of_eq_add (hc n z).symm
  -- They vanish, since the trajectories cross the hyperplane `l = l (w z₀)` once near `z₀`.
  have hd := tendstoLocallyUniformly_fderiv hwη hH hHper hJ hJper hK hJt hx₀ hx₁ (hw.contDiff_nat 1)
    fun z ↦ by simpa using (hsmall hη fun _ ↦ z).const_add (w z)
  obtain ⟨n, hn⟩ := (hd.eventually_eq_zero_of_apply_add_smul_eq
    ((hw.contDiff_nat 1).continuous_fderiv one_ne_zero).continuousAt hl hc0
    (.of_forall fun n ↦ by
      have : z₀ + c n • ((1 : ℝ), (0 : ℝ)) = z₀ + (c n, 0) := by simp
      rw [this, hc, map_add, map_add, hlξ, hlη])).exists
  refine hξη n (continuousValue_injective hq hqt (DFunLike.ext _ _ fun z ↦ ?_))
  have h := hc n z
  rw [hn, Prod.mk_zero_zero, add_zero] at h
  exact (add_left_cancel h).symm

end IsConnectingTrajectory

/-- **The classes near a trajectory close to `w` are represented in the slice.** Suppose that the
trajectories uniformly within `η` of `w` have translates `w + ξ` with `ξ` in the slice of norm at
most `ρ`. If `u` is uniformly within `η / 2` of `w`, all classes near that of `u` are represented by
such maps `w + ξ`. -/
private theorem eventually_nhds_mk_exists_slice
    (w u : ω.connectingTrajectorySpace H J K x₀ x₁) {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} {ρ η : ℝ}
    (hη : 0 < η) (hu : ∀ z, ‖u.val z - w.val z‖ ≤ η / 2)
    (hnear : ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v →
      (∀ z, ‖v z - w.val z‖ ≤ η) → ∃ (c : ℝ) (ξ : CylinderSobolev.W1p V q), ‖ξ‖ ≤ ρ ∧
        l (continuousValue q ξ z₀) = 0 ∧ ∀ z, v (z + (c, 0)) = w.val z + continuousValue q ξ z)
    (hunif : ∀ ε > 0, ∀ᶠ v in 𝓝 u, ∀ z, ‖v.val z - u.val z‖ ≤ ε) :
    ∀ᶠ m : ω.ConnectingModuliSpace H J K x₀ x₁ in 𝓝 (Quotient.mk _ u),
      ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ ρ ∧ l (continuousValue q ξ z₀) = 0 ∧
        ∃ v : ω.connectingTrajectorySpace H J K x₀ x₁,
          (∀ z, v.val z = w.val z + continuousValue q ξ z) ∧ Quotient.mk _ v = m := by
  filter_upwards [ConnectingModuliSpace.isOpenMap_mk.image_mem_nhds (hunif _ (half_pos hη))]
  rintro _ ⟨v, hv, rfl⟩
  have hv' := isConnectingTrajectory_val v
  obtain ⟨c, ξ, hξ, hl, hc⟩ := hnear _ hv' fun z ↦ by
    linarith [norm_sub_le_norm_sub_add_norm_sub (v.val z) (u.val z) (w.val z), hv z, hu z]
  let v' : ω.connectingTrajectorySpace H J K x₀ x₁ :=
    ⟨⟨fun z ↦ v.val (z + (c, 0)), (hv'.comp_add_right c).contDiff.continuous⟩,
      mem_connectingTrajectorySpace.2 (hv'.comp_add_right c)⟩
  exact ⟨ξ, hξ, hl, v', hc, ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨c, fun _ ↦ rfl⟩⟩

/-- **The chart of the moduli space from the slice.** The topological part of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingModuliSpace`: a slice of the
translation action with a chart, whose elements are different modulo translation and which every
nearby orbit meets, maps homeomorphically onto a neighbourhood in the moduli space. -/
private theorem exists_openPartialHomeomorph_of_slice {E : Type*} [TopologicalSpace E]
    [T2Space (ω.ConnectingModuliSpace H J K x₀ x₁)]
    (w : ω.connectingTrajectorySpace H J K x₀ x₁) {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ}
    (hslice : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      IsCompact {ξ : CylinderSobolev.W1p V q | ‖ξ‖ ≤ r ∧ ω.IsConnectingTrajectory H J K x₀ x₁
        (fun z ↦ w.val z + continuousValue q ξ z) ∧ l (continuousValue q ξ z₀) = 0} ∧
      ∃ e : {ξ : CylinderSobolev.W1p V q | ‖ξ‖ < r ∧ ω.IsConnectingTrajectory H J K x₀ x₁
        (fun z ↦ w.val z + continuousValue q ξ z) ∧ l (continuousValue q ξ z₀) = 0} → E,
          IsOpenEmbedding e)
    (hinj : ∃ r > 0, ∀ ξ η : CylinderSobolev.W1p V q, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
      ω.IsConnectingTrajectory H J K x₀ x₁ (fun z ↦ w.val z + continuousValue q η z) →
      l (continuousValue q ξ z₀) = 0 → l (continuousValue q η z₀) = 0 → ∀ c : ℝ,
      (∀ z, w.val (z + (c, 0)) + continuousValue q η (z + (c, 0)) =
        w.val z + continuousValue q ξ z) → ξ = η)
    (hnear : ∀ ρ > 0, ∃ η > 0, ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v →
      (∀ z, ‖v z - w.val z‖ ≤ η) → ∃ (c : ℝ) (ξ : CylinderSobolev.W1p V q), ‖ξ‖ ≤ ρ ∧
        l (continuousValue q ξ z₀) = 0 ∧ ∀ z, v (z + (c, 0)) = w.val z + continuousValue q ξ z)
    (hunif : ∀ u : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ ε > 0,
      ∀ᶠ v in 𝓝 u, ∀ z, ‖v.val z - u.val z‖ ≤ ε) :
    ∃ φ : OpenPartialHomeomorph (ω.ConnectingModuliSpace H J K x₀ x₁) E,
      Quotient.mk _ w ∈ φ.source := by
  -- The elements of the slice of norm less than `r` inject into the moduli space. Those of norm at
  -- most `ρ` form a compact set, whose image contains all classes near those of norm below `r'`.
  obtain ⟨r, hr, hinj⟩ := hinj
  obtain ⟨ρ, ⟨hρc, -⟩, hρ, hρr⟩ := (hslice.and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨η, hη, hnear⟩ := hnear ρ hρ
  have hcv : Tendsto (fun r' : ℝ ↦ ‖continuousValue (V := V) q‖ * r') (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id (X := ℝ)).tendsto 0).const_mul _ |>.mono_left nhdsWithin_le_nhds
  obtain ⟨r', ⟨⟨-, e, he⟩, hr', hr'ρ⟩, hr'η⟩ := ((hslice.and (Ioo_mem_nhdsGT hρ)).and
    (hcv.eventually_le_const (half_pos hη))).exists
  let X (r : ℝ) : Set (CylinderSobolev.W1p V q) := {ξ | ‖ξ‖ < r ∧
    ω.IsConnectingTrajectory H J K x₀ x₁ (fun z ↦ w.val z + continuousValue q ξ z) ∧
      l (continuousValue q ξ z₀) = 0}
  let G (ξ : X r) : ω.connectingTrajectorySpace H J K x₀ x₁ :=
    ⟨w.val + (continuousValue q ξ.val).toContinuousMap,
      mem_connectingTrajectorySpace.2 ξ.property.2.1⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue q).continuous.comp continuous_subtypeVal.fst').eval continuous_snd)
  have hXr : X r' ⊆ X r := fun ξ hξ ↦ ⟨hξ.1.trans (hr'ρ.trans hρr), hξ.2⟩
  have hi : IsOpenEmbedding (inclusion hXr) := by
    refine .inclusion hXr ?_
    convert (isOpen_lt continuous_norm continuous_const).preimage
      (continuous_subtypeVal (p := (· ∈ X r))) (t := {ξ | ‖ξ‖ < r'}) using 1
    exact ext fun ξ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ξ.property.2⟩⟩
  have hF : IsOpenEmbedding ((fun ξ ↦ (Quotient.mk _ (G ξ) :
      ω.ConnectingModuliSpace H J K x₀ x₁)) ∘ inclusion hXr) := by
    refine (continuous_quotient_mk'.comp hG).isOpenEmbedding_comp_of_isCompact_image_mem_nhds
      (fun ξ ζ h ↦ ?_) hi fun ξ ↦ ⟨Subtype.val ⁻¹' {ξ | ‖ξ‖ ≤ ρ}, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := ConnectingModuliSpace.mk_eq_mk_iff.1 h
      exact Subtype.ext (hinj ξ ζ ξ.property.1.le ζ.property.1.le ζ.property.2.1 ξ.property.2.2
        ζ.property.2.2 c hc)
    · refine IsInducing.subtypeVal.isCompact_iff.2 ?_
      convert hρc using 1
      rw [Subtype.image_preimage_coe]
      exact ext fun ξ ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans_lt hρr, h.2⟩, h.1⟩⟩
    · have hξ (z : ℝ × ℝ) : ‖(G (inclusion hXr ξ)).val z - w.val z‖ ≤ η / 2 := by
        exact (congrArg norm (add_sub_cancel_left _ _)).trans_le
          ((norm_continuousValue_apply_le_of_norm_le ξ.property.1.le z).trans hr'η)
      filter_upwards [eventually_nhds_mk_exists_slice w _ hη hξ hnear (hunif _)]
      rintro _ ⟨ζ, hζ, hlζ, v, hv, rfl⟩
      exact ⟨⟨ζ, hζ.trans_lt hρr, funext hv ▸ isConnectingTrajectory_val v, hlζ⟩, hζ,
        congrArg _ (Subtype.ext (ContinuousMap.ext fun z ↦ (hv z).symm))⟩
  have h0 : (0 : CylinderSobolev.W1p V q) ∈ X r' := by
    simpa [X, hr'] using isConnectingTrajectory_val w
  have : Nonempty (X r') := ⟨⟨0, h0⟩⟩
  have : Nonempty E := this.map e
  exact ⟨(he.toOpenPartialHomeomorph e).liftOpenEmbedding hF, ⟨0, h0⟩,
    (he.toOpenPartialHomeomorph_source e).ge (mem_univ _),
    congrArg _ (Subtype.ext (ContinuousMap.ext fun z ↦ by simp [G]))⟩

/-- **The moduli space of connecting trajectories is locally Euclidean at a regular trajectory.**
Let `H` and `J` be smooth of period one in `t`, with a globally Lipschitz suspended Hamiltonian
vector field, let `K` be a compact set on which `ω` tames `J` and in which all one-periodic orbits
are nondegenerate, and let `x₀ ≠ x₁` be orbits. Let `w` be a connecting trajectory in `K` from `x₀`
to `x₁`, with values in a compact set `K₀` of which `K` is a neighbourhood, and suppose that, for
some `2 < q < ∞`, its linearized operator on `W^{1,q}(ℝ × S¹, V)` is onto with a kernel of dimension
`d + 1`. Then a neighbourhood of the class of `w` in the moduli space
`TauCeti.SymplecticForm.ConnectingModuliSpace` is homeomorphic to an open subset of `ℝ^d`. -/
theorem exists_openPartialHomeomorph_connectingModuliSpace (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (w : ω.connectingTrajectorySpace H J K x₀ x₁) (hw : ∀ z, w.val z ∈ K₀)
    (hs : Surjective (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w.val))
    {d : ℕ} (hd : Module.finrank ℝ (ω.floerSobolevOperator q
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) w.val).ker = d + 1) :
    ∃ φ : OpenPartialHomeomorph (ω.ConnectingModuliSpace H J K x₀ x₁) (EuclideanSpace ℝ (Fin d)),
      Quotient.mk _ w ∈ φ.source := by
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := mod_cast le_top
  have hwK := isConnectingTrajectory_val w
  have hnd₀ := hnd x₀ hwK.left_periodic hx₀ (hwK.left_mem hK.isClosed)
  have hnd₁ := hnd x₁ hwK.right_periodic hx₁ (hwK.right_mem hK.isClosed)
  obtain ⟨z₀, hz₀⟩ := hwK.exists_fderiv_apply_one_zero_ne_zero (hwK.exists_apply_ne_apply_zero hne)
  have hl : innerSL ℝ (fderiv ℝ w.val z₀ (1, 0)) (fderiv ℝ w.val z₀ (1, 0)) ≠ 0 := by
    simpa using hz₀
  have := t2Space_connectingModuliSpace (hH.of_le (hle 3)) hHper (hJ.of_le (hle 2)) hJper hK hJt hL
    hnd hx₀ hx₁ hne
  have := finiteDimensional_ker_of_finrank_eq_succ hd
  exact exists_openPartialHomeomorph_of_slice w
    (IsConnectingTrajectory.eventually_isCompact_and_exists_isOpenEmbedding_slice hq hqt hH hHper hJ
      hJper hK hJt hL hK₀ hK₀K hx₀ hnd₀ hx₁ hnd₁ { hwK with mem := hw } hs hd hl)
    (hwK.exists_pos_forall_eq_of_comp_add_eq hq hqt (hH.of_le (hle 2)) hHper (hJ.of_le (hle 2))
      hJper hK hJt hx₀ hx₁ hne hl)
    (fun ρ hρ ↦ hwK.exists_pos_forall_exists_comp_add_eq_add_continuousValue hq hqt
      (hH.of_le (hle 3)) hHper (hJ.of_le (hle 2)) hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁
      ((LinearMap.range_eq_top.2 hs).symm ▸ isClosed_univ) hl hρ)
    fun u ε hε ↦ eventually_nhds_connectingTrajectorySpace_forall_norm_sub_le (hH.of_le (hle 3))
      hHper (hJ.of_le (hle 2)) hJper hK hJt hL hnd hx₀ hx₁ u hε

/-- **A regular moduli space of connecting trajectories is a manifold.** Let `H` and `J` be smooth
of period one in `t`, with a globally Lipschitz suspended Hamiltonian vector field, let `K` be a
compact set on which `ω` tames `J` and in which all one-periodic orbits are nondegenerate, and let
`x₀ ≠ x₁` be orbits. Suppose that the connecting trajectories in `K` from `x₀` to `x₁` take values
in a compact set `K₀` of which `K` is a neighbourhood and that, for some `2 < q < ∞`, their
linearized operators on `W^{1,q}(ℝ × S¹, V)` are onto with kernels of dimension `d + 1`. Then the
moduli space `TauCeti.SymplecticForm.ConnectingModuliSpace`, which is Hausdorff by
`TauCeti.SymplecticForm.t2Space_connectingModuliSpace` and second countable, is a topological
manifold modelled on `ℝ^d`. -/
theorem nonempty_chartedSpace_connectingModuliSpace (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hconf : ∀ w, ω.IsConnectingTrajectory H J K x₀ x₁ w → ∀ z, w z ∈ K₀) {d : ℕ}
    (hreg : ∀ w, ω.IsConnectingTrajectory H J K x₀ x₁ w →
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) w) ∧
      Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) w).ker = d + 1) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) (ω.ConnectingModuliSpace H J K x₀ x₁)) := by
  have h (m : ω.ConnectingModuliSpace H J K x₀ x₁) :
      ∃ φ : OpenPartialHomeomorph (ω.ConnectingModuliSpace H J K x₀ x₁)
        (EuclideanSpace ℝ (Fin d)), m ∈ φ.source := by
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective m
    have hw := isConnectingTrajectory_val w
    exact exists_openPartialHomeomorph_connectingModuliSpace hq hqt hH hHper hJ hJper hK hJt hL hnd
      hK₀ hK₀K hx₀ hx₁ hne w (hconf _ hw) (hreg _ hw).1 (hreg _ hw).2
  choose φ hφ using h
  exact ⟨{ atlas := range φ
           chartAt := φ
           mem_chart_source := hφ
           chart_mem_atlas := mem_range_self }⟩

end TauCeti.SymplecticForm
