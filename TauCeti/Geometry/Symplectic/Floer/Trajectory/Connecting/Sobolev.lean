/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Cylinder.Morrey
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Geometry.Symplectic.Floer.Trajectory

/-!
# Connecting trajectories from Sobolev perturbations

Perturbing an approximate solution of the Floer equation in a symplectic vector space `(V, ω)`, such
as a pre-glued map `w`, by a section in `W^{1,q}(ℝ × S¹, V)` with `q > 2` gives a solution
`u` whose derivative differs from that of `w` by an element of `L^q`. Since `q ≠ 2`, this does not
say that `u` has finite energy. This file shows that it does: a smooth solution `u` with values in a
compact set on which `ω` tames `J`, whose loops converge uniformly to one-periodic orbits as
`s → ± ∞`, is a connecting trajectory as soon as `∂_s u` is the sum of a bounded continuous function
of period one in `t` and of a function in `L^q` for some `2 ≤ q < ∞`
(`TauCeti.SymplecticForm.isConnectingTrajectory_of_memLp_fderiv_sub`). In particular a weak solution
`w + ξ` with values in the compact set is a connecting trajectory, when `w` is smooth with bounded
`∂_s w` and has the right ends and `ξ ∈ W^{1,q}(ℝ × S¹, V)`
(`TauCeti.SymplecticForm.isConnectingTrajectory_add_continuousValue`). Conversely, if `w` is a
connecting trajectory, then `w + ξ` with values in the compact set is a connecting trajectory with
the same ends exactly when it is such a weak solution
(`TauCeti.SymplecticForm.IsConnectingTrajectory.add_continuousValue_iff_ae_floer`).

The energy of `u` over a window `|s - s₀| < 1` is bounded by a multiple of the square of the `L²`
norm of `∂_s u` over the window, which Hölder's inequality bounds independently of `s₀`. As no
sphere bubbles off in a vector space, the derivative of `u` is bounded at all heights about which
such a window of solutions exists
(`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_memLp_fderiv_sub`), here on the whole
plane. The
actions of the loops of `u` then converge to the actions of the orbits at the ends, and their
difference is the energy.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the equivalence of finite energy and convergence at the ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 4, on derivative bounds from energy bounds.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev (continuousValue continuousValue_add_one ae_eq_jet_continuousValue)
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V} {q : ℝ≥0∞}

/-- At the points where a map with values in a compact set, on which `ω` tames `J`, solves the Floer
equation, its energy density is bounded by a multiple of `‖∂_s u‖²`. -/
private theorem exists_forall_ofReal_floerEnergyDensity_le
    (hJ : Continuous (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (huK : ∀ z, u z ∈ K) :
    ∃ c : ℝ≥0, ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V) →
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        c * ‖fderiv ℝ u z (1, 0)‖ₑ ^ 2 := by
  obtain ⟨_, -, C, hC⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuousOn hJper hJt
  set c : ℝ≥0 := ‖ω.toBilinForm.toContinuousBilinearMap‖₊ * C.toNNReal
  refine ⟨c, fun z hufl ↦ ?_⟩
  set v := fderiv ℝ u z (1, 0)
  have hv : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z = ω v (J z.2 (u z) v) := by
    rw [floerEnergyDensity_eq_of_isComplexLinearMap ω hufl,
      perturbedFDeriv_apply_stdComplexLineReal, hamiltonianVectorField_const, Pi.zero_apply,
      sub_zero, stdComplexLineReal_eq]
  have hle : ω v (J z.2 (u z) v) ≤ c * ‖v‖ ^ 2 := by
    have h₁ := (le_abs_self _).trans (ω.abs_apply_le_opNorm_mul_norm_mul_norm v (J z.2 (u z) v))
    have h₂ : ‖J z.2 (u z) v‖ ≤ C.toNNReal * ‖v‖ := ((hC z.2 _ (huK z) v).2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg v))
    calc _ ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * ‖v‖ * (C.toNNReal * ‖v‖) :=
          h₁.trans (by gcongr)
      _ = c * ‖v‖ ^ 2 := by simp only [c, NNReal.coe_mul, coe_nnNorm]; ring
  rw [hv]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

/-- **A bound on the derivative of a Floer solution.** Let `u` be a smooth map of period one in `t`,
with values in a compact set `K` on which `ω` tames `J`, that solves the Floer equation of `(H, J)`
at the points `(s, t)` with `s ∈ S`. If `∂_s u` differs from a bounded continuous map `g` of period
one in `t` by an element of `L^q` on the strip, `2 ≤ q < ∞`, then the derivative of `u` is bounded
at the points `(s, t)` with `(s - 1, s + 1) ⊆ S`. For `S = ℝ` this is a bound on the whole plane;
half-lines `S` serve for maps that solve the equation of `(H, J)` on one end only. -/
theorem exists_forall_norm_fderiv_le_of_memLp_fderiv_sub (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ z, u z ∈ K) {S : Set ℝ}
    (hufl : ∀ z : ℝ × ℝ, z.1 ∈ S →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    {g : ℝ × ℝ → V} (hg : Continuous g) (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {M : ℝ}
    (hgM : ∀ z, ‖g z‖ ≤ M) (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q stripMeasure) :
    ∃ B, ∀ z : ℝ × ℝ, Ioo (z.1 - 1) (z.1 + 1) ⊆ S → ‖fderiv ℝ u z‖ ≤ B := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (mod_cast le_top)
  obtain ⟨c, hdens⟩ := exists_forall_ofReal_floerEnergyDensity_le (H := H) hJ.continuous hJper hK
    hJt huK
  have hdu : Continuous fun z ↦ fderiv ℝ u z (1, 0) :=
    (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨E, hE⟩ := CylinderSobolev.exists_forall_setLIntegral_ball_enorm_add_sq_le hq hqt
    hg.aestronglyMeasurable hgM (g := fun z ↦ fderiv ℝ u z (1, 0) - g z)
    (hdu.sub hg).stronglyMeasurable
    (fun s t ↦ by simp only [fderiv_add_snd_of_periodic_snd (fun s t ↦ huper s t), hgper]) hug
  -- The energy of every translate of `u` over the window about `(0, 1/2)` is bounded.
  obtain ⟨B, hB⟩ :=
    ω.exists_forall_norm_fderiv_le_of_lintegral_ball_floerEnergyDensity_comp_add_le hH hJ hK hJt
      (c * E)
  refine ⟨B, fun ⟨s₀, t⟩ hs₀ ↦ hB hu (fun s t ↦ huper s t) huK s₀ (fun z hz ↦ hufl z (hs₀ hz)) ?_ t⟩
  have hpre : (· + ((s₀, 0) : ℝ × ℝ)) ⁻¹' ball ((s₀, 1 / 2) : ℝ × ℝ) 1 =
      ball ((0 : ℝ), (1 / 2 : ℝ)) 1 := by
    rw [preimage_add_right_ball]
    simp
  have htr := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ H w.2) u (s₀, 0) (ball ((s₀, 1 / 2) : ℝ × ℝ) 1)
  simp only [hpre, floerEnergyDensity_constSmooth, Prod.snd_add, add_zero] at htr
  refine (le_of_eq htr).trans ?_
  calc _ ≤ ∫⁻ y in ball ((s₀, 1 / 2) : ℝ × ℝ) 1, c * ‖fderiv ℝ u y (1, 0)‖ₑ ^ 2 :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ hdens y <| hufl y <| hs₀ <| by
          have hy' := (Prod.dist_eq.trans_lt hy).trans_le' (le_max_left _ _)
          rwa [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm, and_comm] at hy'
    _ ≤ c * E := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr
        simpa using hE (s₀, 1 / 2)
    _ = ENNReal.ofReal (c * E) := by
        rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Floer solutions at finite `W^{1,q}` distance from a map with bounded `s`-derivative are
connecting trajectories.** Let `u` be a smooth solution of the Floer equation of period one in `t`,
with values in a compact set `K` on which `ω` tames `J`, whose loops `u(s, ·)` converge uniformly
to orbits `x₀` as `s → -∞` and `x₁` as `s → ∞`. Let `g` be a bounded continuous map of period one
in `t` such that `∂_s u - g` lies in `L^q` on the strip for some `2 ≤ q < ∞`. Then `u` is a
connecting trajectory from `x₀` to `x₁`; that is, it has finite energy. -/
theorem isConnectingTrajectory_of_memLp_fderiv_sub (hq : 2 ≤ q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (huper : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (huK : ∀ z, u z ∈ K)
    (hufl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hu₀ : TendstoUniformly (fun s t ↦ u (s, t)) x₀ atBot)
    (hu₁ : TendstoUniformly (fun s t ↦ u (s, t)) x₁ atTop)
    {g : ℝ × ℝ → V} (hg : Continuous g) (hgper : ∀ s t, g (s, t + 1) = g (s, t)) {M : ℝ}
    (hgM : ∀ z, ‖g z‖ ≤ M) (hug : MemLp (fun z ↦ fderiv ℝ u z (1, 0) - g z) q stripMeasure) :
    ω.IsConnectingTrajectory H J K x₀ x₁ u where
  contDiff := hu
  periodic := huper
  mem := huK
  isComplexLinearMap := hufl
  lintegral_floerEnergyDensity_ne_top := by
    obtain ⟨B, hB⟩ := exists_forall_norm_fderiv_le_of_memLp_fderiv_sub hq hqt hH hJ hJper hK hJt
      hu huper huK (S := univ) (fun z _ ↦ hufl z) hg hgper hgM hug
    exact (ω.lintegral_floerEnergyDensity_eq_of_tendstoUniformly (J := fun z ↦ J z.2 (u z))
      (hH.of_le one_le_two) (hu.of_le (by simp)) (fun s ↦ by simpa using huper s 0)
      (fun z ↦ hB z (subset_univ _))
      (fun z ↦ hJt _ _ (huK z)) hufl hx₀ hx₁ hu₀ hu₁).trans_ne ENNReal.ofReal_ne_top
  tendstoUniformly_atBot := hu₀
  tendstoUniformly_atTop := hu₁

/-- **Weak solutions near a map with the right ends are connecting trajectories.** Let `w` be a
smooth map of period one in `t` with bounded `∂_s w`, whose loops converge uniformly to orbits `x₀`
as `s → -∞` and `x₁` as `s → ∞`, and let `2 < q < ∞`. If `w + ξ`, with `ξ ∈ W^{1,q}(ℝ × S¹, V)`,
takes values in a compact set `K` on which `ω` tames `J` and solves the Floer equation almost
everywhere, then it is a connecting trajectory in `K` from `x₀` to `x₁`. -/
theorem isConnectingTrajectory_add_continuousValue [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) {w : ℝ × ℝ → V}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwper : ∀ s, Periodic (fun t ↦ w (s, t)) 1)
    (hw₀ : TendstoUniformly (fun s t ↦ w (s, t)) x₀ atBot)
    (hw₁ : TendstoUniformly (fun s t ↦ w (s, t)) x₁ atTop) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ w z (1, 0)‖ ≤ M) {ξ : CylinderSobolev.W1p V q}
    (hmem : ∀ z, w z + continuousValue q ξ z ∈ K)
    (hξ : ∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.1 +
          (J z.2 (w z + continuousValue q ξ z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((ξ : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H z.2) (w z + continuousValue q ξ z)) = 0) :
    ω.IsConnectingTrajectory H J K x₀ x₁ fun z ↦ w z + continuousValue q ξ z := by
  have h2 : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.2 le_top
  obtain ⟨hsm, hfl⟩ :=
    ω.contDiff_add_continuousValue_and_isComplexLinearMap_perturbedFDeriv_of_ae_floer hq hqt
      le_top (H := fun z ↦ H z.2) (J := fun z ↦ J z.2)
      (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hHper)
      (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun _ ↦ hJper) hw hwper hξ
  have hdecay {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :=
    CylinderSobolev.tendstoUniformly_continuousValue hq hqt ξ hl
  refine isConnectingTrajectory_of_memLp_fderiv_sub hq.le hqt (hH.of_le h2) (hJ.of_le h2) hJper hK
    hJt hx₀ hx₁ hsm (fun s t ↦ ?_) hmem
    hfl (by simpa only [add_zero, Pi.add_def] using hw₀.add (hdecay atBot_le_cocompact))
    (by simpa only [add_zero, Pi.add_def] using hw₁.add (hdecay atTop_le_cocompact))
    (((hw.of_le h1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hwper s t]) hM
    (CylinderSobolev.memLp_fderiv_add_continuousValue_sub hq hqt (hw.of_le h1) (hsm.of_le h1) _)
  simp only [hwper s t, continuousValue_add_one hq hqt]

namespace IsConnectingTrajectory

/-- **Trajectories near a trajectory are weak solutions.** If `w` is a connecting trajectory in `K`
between orbits and `w + ξ` takes values in `K`, for `ξ ∈ W^{1,q}(ℝ × S¹, V)`, then `w + ξ` is a
connecting trajectory with the same ends exactly when it solves the Floer equation almost
everywhere. -/
theorem add_continuousValue_iff_ae_floer [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {w : ℝ × ℝ → V} (hw : ω.IsConnectingTrajectory H J K x₀ x₁ w) {ξ : CylinderSobolev.W1p V q}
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

end IsConnectingTrajectory

end TauCeti.SymplecticForm
