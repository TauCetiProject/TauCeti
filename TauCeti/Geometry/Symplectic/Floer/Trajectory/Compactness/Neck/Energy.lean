/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Narrow
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Heights
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Topology.MetricSpace.Infsep

/-!
# No energy is lost on the necks of breaking Floer cylinders

Let `ω` be a closed nondegenerate two-form on a closed manifold `M`, such as the symplectic form of
a closed symplectic manifold, `H` a Hamiltonian of period one in time with finitely many
one-periodic orbits, each isolated at `t = 0`, and `J_t` almost complex structures of period one
tamed by `ω`. When Floer cylinders `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` of bounded energy
break, the levels of the limit are read at finitely many heights `σ i`, and no window
`(s, s + ℓ) × [0, 1]` of a fixed length `ℓ` at distance more than some `D` from all of them carries
energy `δ` (`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Heights`). There are
arbitrarily many such windows on a long neck, so this does not bound the energy of the neck by
itself. This file shows that the neck carries arbitrarily little energy far from the heights: for
small `δ` and large `ℓ`, and every `ε > 0`, there is a distance `S` such that the energy at distance
at least `S` from all the heights, and from the ends of the domain, is at most `ε`. Besides `ε`, the
distance `S` depends on `δ`, `ℓ`, `D`, the bound for the energy and the number of heights, but
neither on the cylinder nor on its length. So the energy of the cylinders is carried, up to `ε`, by
the windows of radius `S` about the heights, where they converge to the levels.

The form `ω` need not be weakly exact, so there need not be an action functional on the loops of `M`
whose drop is the energy, as in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount`. Nor is a chart about the
orbits used, as in the exponential decay on necks
(`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck.Manifold`).

**The proof.** Embed `M` in a Euclidean space by `e`, as a retract of a neighbourhood.

* The energy over `[s₁, s₂] × [0, 1]` is the area `∫ u^* ω` plus the difference of the Hamiltonian
  terms `∫₀¹ H(t, u(s, t)) dt` at `s₂` and `s₁`. If all loops between `s₁` and `s₂` are close to
  each other, the area is at most `A η`, where `η` is the distance of the two end loops and `A`
  depends only on a bound for their derivatives
  (`TauCeti.exists_pos_forall_exists_forall_norm_rectangleIntegral_le`). Hence the energy is small
  when the two end loops are close to each other.
* A neck without concentrated energy stays near one orbit `x`
  (`exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window`), so all its
  loops are close to each other.
* The total energy is bounded, so among many consecutive windows at either end of the neck there is
  one of very small energy. At its middle the loop is very close to an orbit, with bounded
  derivative, and this orbit is `x`, since distinct orbits are apart. So the two loops found in this
  way are very close to each other, and little energy lies between them.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo`: the estimate for Floer
  cylinders on bands `(a, b) × ℝ`, uniform in the length of the band.
* `exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioi`: the estimate on
  half-cylinders `(a, ∞) × ℝ`, such as the ends of punctured Floer domains.
* `exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer`: the estimate on the whole
  cylinder.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 4.7 (long thin cylinders).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Interval Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-! ### The energy between two loops -/

/-- **The energy of a Floer cylinder between two loops.** For a `C¹` solution `u` of the Floer
equation on a band `(a, b) × ℝ`, of period one in `t`, for structures tamed by `ω`, the energy over
`[s₁, s₂] × [0, 1]` is the area `∫ u^* ω` plus the Hamiltonian term of the loop at `s₂` minus that
of the loop at `s₁`. -/
private theorem setLIntegral_Icc_prod_floerEnergyDensity_eq (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {u : ℝ × ℝ → M} {a b s₁ s₂ : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hs₁ : a < s₁) (hs₂ : s₂ < b) (hs : s₁ ≤ s₂) :
    ∫⁻ z in Icc s₁ s₂ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (rectangleIntegral ω.val u (s₁, 0) (s₂, 1) +
        ((∫ t in 0..1, H t (u (s₂, t))) - ∫ t in 0..1, H t (u (s₁, t)))) := by
  -- Extend `u` to the whole cylinder from a slightly larger band.
  obtain ⟨m, ham, hm⟩ := exists_between hs₁
  obtain ⟨m', hm', hmb⟩ := exists_between hs₂
  obtain ⟨u', hu', -, heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod (n := 1) ham hmb
    hu hper
  have hdens : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u' z := fun z hz ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show z ∈ Ioo m m' ×ˢ univ from
        ⟨⟨hm.trans_le hz.1.1, hz.1.2.trans_lt hm'⟩, mem_univ _⟩)] with w hw
      exact (heq w (Ioo_subset_Icc_self hw.1)).symm)
  have hnonneg : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u' z := fun z hz ↦ by
    rw [← hdens z hz]
    exact floerEnergyDensity_nonneg hω (hJt _ _)
      (hfl z ⟨⟨hs₁.trans_le hz.1.1, hz.1.2.trans_lt hs₂⟩, mem_univ _⟩)
  have hmeas : MeasurableSet (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hloop {s : ℝ} (h : s ∈ Icc s₁ s₂) (t : ℝ) : u' (s, t) = u (s, t) :=
    heq (s, t) ⟨hm.le.trans h.1, h.2.trans hm'.le⟩
  rw [setLIntegral_congr_fun hmeas fun z hz ↦ congrArg ENNReal.ofReal (hdens z hz),
    ← ofReal_integral_eq_lintegral_ofReal
      ((hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
        hu').continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (ae_restrict_of_forall_mem hmeas hnonneg),
    hω.integral_floerEnergyDensity_cylindrical hH hu' hs,
    rectangleIntegral_congr (v := u) fun z hz ↦ hloop (uIcc_of_le hs ▸ hz.1) z.2]
  simp only [hloop (left_mem_Icc.2 hs), hloop (right_mem_Icc.2 hs), add_sub_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [NormedSpace ℝ F] in
/-- **The Hamiltonian terms of nearby loops are close.** On a compact manifold, for every `ε > 0`
there is `η > 0` such that the Hamiltonian terms `∫₀¹ H(t, γ(t)) dt` of two continuous loops which
are `η`-close after the injective continuous map `e` differ by at most `ε`. -/
private theorem exists_pos_forall_abs_integral_hamiltonian_sub_le [CompactSpace M]
    (hH : Continuous (uncurry H)) (he : Continuous e) (he_inj : Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ⦃γ γ' : ℝ → M⦄, Continuous γ → Continuous γ' →
      (∀ t, dist (e (γ t)) (e (γ' t)) < η) →
        |(∫ t in 0..1, H t (γ t)) - ∫ t in 0..1, H t (γ' t)| ≤ ε := by
  -- Where the values of `H` at two points differ by `ε`, the points are uniformly apart.
  obtain ⟨η, hη, hK⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M × M))).inter_right (isClosed_le continuous_const
      (((hH.comp (continuous_fst.prodMk continuous_snd.fst)).sub
        (hH.comp (continuous_fst.prodMk continuous_snd.snd))).abs)) |>.exists_forall_le'
    (f := fun p : ℝ × M × M ↦ dist (e p.2.1) (e p.2.2)) (a := 0)
    ((he.comp continuous_snd.fst).dist (he.comp continuous_snd.snd)).continuousOn
    fun p hp ↦ dist_pos.2 fun h ↦ hε.not_ge (by simpa [he_inj h] using hp.2)
  refine ⟨η, hη, fun γ γ' hγ hγ' hclose ↦ ?_⟩
  have hint {γ : ℝ → M} (hγ : Continuous γ) : IntervalIntegrable (fun t ↦ H t (γ t)) volume 0 1 :=
    (hH.comp (continuous_id.prodMk hγ)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub (hint hγ) (hint hγ'), ← Real.norm_eq_abs]
  have h1 : ε * |(1 : ℝ) - 0| = ε := by simp
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq h1
  by_contra! h
  rw [uIoc_of_le zero_le_one] at ht
  exact (hclose t).not_ge (hK (t, γ t, γ' t) ⟨⟨Ioc_subset_Icc_self ht, mem_univ _⟩, h.le⟩)

variable [CompactSpace M] [I.Boundaryless] [FiniteDimensional ℝ F]

omit [I.Boundaryless] in
/-- **A narrow Floer cylinder with close end loops carries little energy.** Let `M` be a retract of
the open subset `V` of `F` through `e` and `R`, and let `ω` be closed. There is a width `ε₁ > 0`
such that for every bound `C` and every `ε > 0` there is `η > 0` with the following property. If the
loops of a Floer cylinder `u` between the heights `s₁ ≤ s₂` are `ε₁`-close to that at `s₁`, the
loops at `s₁` and `s₂` are `η`-close, and the derivative of `e ∘ u` is at most `C` along these two,
then the energy of `u` over `[s₁, s₂] × [0, 1]` is at most `ε`. -/
private theorem exists_pos_forall_setLIntegral_floerEnergyDensity_le_of_dist_lt
    (hω : ω.IsNondegenerate) (hdω : mextDeriv ω.val = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {R : F → M} {V : Set F}
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, F) I 2 R V) (hRe : LeftInverse R e)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) :
    ∃ ε₁ > 0, ∀ (C : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ η > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b s₁ s₂ : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      a < s₁ → s₁ ≤ s₂ → s₂ < b →
      (∀ s ∈ Icc s₁ s₂, ∀ t, dist (e (u (s₁, t))) (e (u (s, t))) ≤ ε₁) →
      (∀ t, dist (e (u (s₁, t))) (e (u (s₂, t))) < η) →
      (∀ t, ‖fderiv ℝ (e ∘ u) (s₁, t)‖ ≤ C) → (∀ t, ‖fderiv ℝ (e ∘ u) (s₂, t)‖ ≤ C) →
      ∫⁻ z in Icc s₁ s₂ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal ε := by
  have : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨ε₁, hε₁, hnarrow⟩ := exists_pos_forall_exists_forall_norm_rectangleIntegral_le
    (ω.isSmoothForm.of_le (by simp)) hdω he hV heV hR hRe
  refine ⟨ε₁, hε₁, fun C ε hε ↦ ?_⟩
  obtain ⟨A, hA₀, hA⟩ := hnarrow C
  obtain ⟨η₀, hη₀, hHη⟩ := exists_pos_forall_abs_integral_hamiltonian_sub_le hH.continuous
    he.continuous hRe.injective (half_pos hε)
  refine ⟨min η₀ (ε / 2 / (A + 1)), by positivity,
    fun u a b s₁ s₂ hu hper hfl hs₁ hs hs₂ hclose hends hd₁ hd₂ ↦ ?_⟩
  have hs₁' : s₁ ∈ Ioo a b := ⟨hs₁, hs.trans_lt hs₂⟩
  have hs₂' : s₂ ∈ Ioo a b := ⟨hs₁.trans_le hs, hs₂⟩
  have hcont {s : ℝ} (h : s ∈ Ioo a b) : Continuous fun t ↦ u (s, t) :=
    hu.continuousOn.comp_continuous (by fun_prop) fun t ↦ ⟨h, mem_univ t⟩
  -- The area and the difference of the Hamiltonian terms are at most `ε / 2`.
  have harea : ‖rectangleIntegral ω.val u (s₁, 0) (s₂, 1)‖ ≤ ε / 2 := by
    refine (hA hs₁' hs₂' hu hper (uIcc_of_le hs ▸ hclose) (fun t ↦ (hends t).le) hd₁ hd₂).trans ?_
    calc A * min η₀ (ε / 2 / (A + 1)) ≤ (A + 1) * (ε / 2 / (A + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  have hham := hHη (hcont hs₂') (hcont hs₁') fun t ↦ by
    rw [dist_comm]
    exact (hends t).trans_le (min_le_left _ _)
  rw [hω.setLIntegral_Icc_prod_floerEnergyDensity_eq hH hJt (hu.of_le one_le_two) hper hfl hs₁ hs₂
    hs]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [(Real.le_norm_self _).trans harea, (le_abs_self _).trans hham])

/-! ### Necks without concentrated energy -/

/-- **Every long band has a loop close to an orbit, with bounded velocity.** There is a constant `C`
such that for every bound `B` for the energy and every `ε > 0` there is a length `R > 0` such that
every Floer cylinder of energy at most `B` on a band `(a, b) × ℝ` has, in every interval
`(a', a' + R)` inside `(a, b)`, a height at which the loop is `ε`-close to a periodic orbit and the
derivative is at most `C`. -/
private theorem exists_forall_exists_loop_near_orbit (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) :
    ∃ C, ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ R > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      ∀ ⦃a' : ℝ⦄, a ≤ a' → a' + R ≤ b → ∃ s ∈ Ioo a' (a' + R),
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          ∀ t, dist (e (u (s, t))) (e (x t)) < ε) ∧ ∀ t, ‖fderiv ℝ (e ∘ u) (s, t)‖ ≤ C := by
  obtain ⟨X, hXb⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
    (hH.of_le one_le_two) hHper he
  obtain ⟨δ₁, hδ₁, A, hA⟩ := hω.exists_pos_forall_floerEnergyDensity_le_of_setLIntegral_le hHper
    hJ hX (fun _ ↦ he.mdifferentiableAt one_ne_zero) he_inj hde hc hJc hXb
  refine ⟨2 * (√(A / c) + max X 0), fun B hB ε hε ↦ ?_⟩
  obtain ⟨δ₂, hδ₂, η, -, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer hH hHper hJ hX he
      he_inj hde hc hJc hiso hε
  -- One of `N` consecutive windows of length `L = 2 max(η, 1)` carries energy less than `δ₁`, `δ₂`.
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (ENNReal.ofReal_pos.2 hδ).ne' hB
  set L := 2 * max η 1
  have hL : 0 < L := by positivity
  have hN₀ : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN
  refine ⟨N * L, by positivity, fun u a b hu hper hfl hE a' ha' hb ↦ ?_⟩
  obtain ⟨s, hs, hsL, hsδ⟩ := exists_setLIntegral_Ioo_add_prod_lt_of_lt_mul measurableSet_Icc hL.le
    (((lintegral_mono_set (prod_mono (Ioo_subset_Ioo ha' hb) subset_rfl)).trans hE).trans_lt hN)
  have hsub : Ioo s (s + L) ⊆ Ioo a b := Ioo_subset_Ioo (ha'.trans hs) (hsL.trans hb)
  have hu' := hu.mono (prod_mono hsub (subset_refl (univ : Set ℝ)))
  have hper' : ∀ s' ∈ Ioo s (s + L), Periodic (fun t ↦ u (s', t)) 1 := fun s' h ↦ hper s' (hsub h)
  have hfl' : ∀ z ∈ Ioo s (s + L) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap :=
    fun z hz ↦ hfl z ⟨hsub hz.1, hz.2⟩
  obtain ⟨hη, h1⟩ : η ≤ L / 2 ∧ 1 ≤ L / 2 := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨x, hx, hxu⟩ := hneck (by linarith) hu' hper' hfl'
    (hsδ.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  refine ⟨s + L / 2, ⟨by linarith, by linarith⟩,
    ⟨x, hx, hxu _ ⟨by linarith, by linarith⟩⟩, fun t ↦ ?_⟩
  have hmem : ((s + L / 2, t) : ℝ × ℝ) ∈ Ioo s (s + L) ×ˢ univ :=
    ⟨⟨by linarith, by linarith⟩, mem_univ t⟩
  exact hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he.mdifferentiableAt one_ne_zero)
    ((hu'.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)).mdifferentiableAt (by simp))
    (hJc t _) ((norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _).trans (le_max_right X 0))
    ((hXb t _).trans (le_max_left X 0)) (hfl' _ hmem)
    (hA hu' hper' hfl' (hsδ.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) _
      ⟨by linarith, by linarith⟩)

/-- **A neck without concentrated energy is narrow, with close end loops.** For every width `ε₁`
there are `C`, `δ > 0` and `ℓ > 0` such that for every bound `B` for the energy and every `η > 0`
there is a length `S > 0` with the following property. Let `u` be a Floer cylinder of energy at most
`B` on a band `(a, b) × ℝ` with `a + S ≤ b - S`, on which every window of length `ℓ` carries energy
less than `δ`. Then there are heights `s₁ ≤ a + S` and `s₂ ≥ b - S` in `(a, b)` such that the loops
between `s₁` and `s₂` are `ε₁`-close to that at `s₁`, the loops at `s₁` and `s₂` are `η`-close, and
the derivative is at most `C` along these two. -/
private theorem exists_pos_forall_exists_narrow_of_window (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) :
    ∃ C, ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ → ∀ ⦃η : ℝ⦄, 0 < η → ∃ S > 0,
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, a + S ≤ b - S →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∃ s₁ s₂, a < s₁ ∧ s₁ ≤ a + S ∧ b - S ≤ s₂ ∧ s₂ < b ∧
        (∀ s ∈ Icc s₁ s₂, ∀ t, dist (e (u (s₁, t))) (e (u (s, t))) ≤ ε₁) ∧
        (∀ t, dist (e (u (s₁, t))) (e (u (s₂, t))) < η) ∧
        (∀ t, ‖fderiv ℝ (e ∘ u) (s₁, t)‖ ≤ C) ∧ ∀ t, ‖fderiv ℝ (e ∘ u) (s₂, t)‖ ≤ C := by
  -- The separation `ρ` of the orbits, and windows whose lightness keeps a neck within
  -- `min (ε₁ / 2) (ρ / 2)` of one orbit.
  obtain ⟨ρ, hρ, hsep⟩ := hfin.exists_pos_forall_eq_of_dist_lt (f := fun x ↦ e (x 0))
    fun x hx x' hx' h ↦ (hiso x' hx').self_of_nhds x hx (he_inj h)
  obtain ⟨δ, hδ, ℓ, hℓ, hwin⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_forall_dist_lt_of_floer_of_window hH hHper hJ
      hX he he_inj hde hc hJc hiso hfin (ε := min (ε₁ / 2) (ρ / 2)) (by positivity)
  obtain ⟨C, hC⟩ := hω.exists_forall_exists_loop_near_orbit hH hHper hJ hX he he_inj hde hc hJc hiso
  refine ⟨C, δ, hδ, ℓ, hℓ, fun B hB η hη ↦ ?_⟩
  obtain ⟨R₁, hR₁, hloop⟩ := hC hB (ε := min (η / 2) (ρ / 2)) (by positivity)
  refine ⟨ℓ + R₁, by positivity, fun u a b hab hu hper hfl hE hlight ↦ ?_⟩
  -- The neck stays near one orbit `x`, and `s₁`, `s₂` are good heights near its two ends.
  obtain ⟨x, hx, hxu⟩ := hwin (by linarith) hu hper hfl hlight
  obtain ⟨s₁, hs₁, ⟨x₁, hx₁, hxu₁⟩, hd₁⟩ := hloop hu hper hfl hE (a' := a + ℓ) (by linarith)
    (by linarith)
  obtain ⟨s₂, hs₂, ⟨x₂, hx₂, hxu₂⟩, hd₂⟩ := hloop hu hper hfl hE (a' := b - ℓ - R₁) (by linarith)
    (by linarith)
  have hs : s₁ ≤ s₂ := by linarith [hs₁.2, hs₂.1]
  have hsI {s : ℝ} (h : s ∈ Icc s₁ s₂) : s ∈ Icc (a + ℓ) (b - ℓ) :=
    ⟨by linarith [hs₁.1, h.1], by linarith [hs₂.2, h.2]⟩
  -- The orbits of the good heights are `x`, since orbits are apart.
  have horb {s : ℝ} (h : s ∈ Icc s₁ s₂) {y : ℝ → M}
      (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (hyu : ∀ t, dist (e (u (s, t))) (e (y t)) < min (η / 2) (ρ / 2)) (t : ℝ) :
      dist (e (u (s, t))) (e (x t)) < η / 2 := by
    obtain rfl : y = x := hsep y hy x hx <| by
      linarith [dist_triangle_left (e (y 0)) (e (x 0)) (e (u (s, 0))), hxu s (hsI h) 0, hyu 0,
        min_le_right (η / 2) (ρ / 2), min_le_right (ε₁ / 2) (ρ / 2)]
    exact (hyu t).trans_le (min_le_left _ _)
  refine ⟨s₁, s₂, by linarith [hs₁.1], by linarith [hs₁.2], by linarith [hs₂.1],
    by linarith [hs₂.2], fun s h t ↦ ?_, fun t ↦ ?_, hd₁, hd₂⟩
  · linarith [dist_triangle_right (e (u (s₁, t))) (e (u (s, t))) (e (x t)), hxu s (hsI h) t,
      hxu s₁ (hsI (left_mem_Icc.2 hs)) t, min_le_left (ε₁ / 2) (ρ / 2)]
  · linarith [dist_triangle_right (e (u (s₁, t))) (e (u (s₂, t))) (e (x t)),
      horb (left_mem_Icc.2 hs) hx₁ hxu₁ t, horb (right_mem_Icc.2 hs) hx₂ hxu₂ t]

/-- **A neck without concentrated energy carries little energy, for a fixed window.** The estimate
of `exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo` without heights, for one
energy `δ` and one length `ℓ` and with sizes in `M` measured through a retract `e`, `R` of an open
subset `V` of a normed space. -/
private theorem exists_pos_forall_lintegral_floerEnergyDensity_Icc_le_of_retraction
    (hω : ω.IsNondegenerate) (hdω : mextDeriv ω.val = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target)) {R : F → M} {V : Set F}
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hV : IsOpen V) (heV : ∀ x, e x ∈ V)
    (hR : ContMDiffOn 𝓘(ℝ, F) I 2 R V) (hRe : LeftInverse R e) {c : ℝ} (hc : 0 < c)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ > 0, ∃ ℓ > 0, ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ S > 0,
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      (∀ s, a ≤ s → s + ℓ ≤ b → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∫⁻ z in Icc (a + S) (b - S) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal ε := by
  have : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have he₁ := he.of_le one_le_two
  have hde (p : M) : Injective (mvfderiv I e p) := fun _ _ h ↦ mfderiv_injective_of_leftInverse
    ((hR.contMDiffAt (hV.mem_nhds (heV p))).mdifferentiableAt two_ne_zero)
    (he₁.mdifferentiableAt one_ne_zero) hRe h
  obtain ⟨ε₁, hε₁, hnarrow⟩ := hω.exists_pos_forall_setLIntegral_floerEnergyDensity_le_of_dist_lt
    hdω (hH.of_le one_le_two) he hV heV hR hRe hJt
  obtain ⟨C, δ, hδ, ℓ, hℓ, hneck⟩ := hω.exists_pos_forall_exists_narrow_of_window hH hHper hJ hX he₁
    hRe.injective hde hc hJc hiso hfin hε₁
  refine ⟨δ, hδ, ℓ, hℓ, fun B hB ε hε ↦ ?_⟩
  obtain ⟨η, hη, hsmall⟩ := hnarrow C hε
  obtain ⟨S, hS, h⟩ := hneck hB hη
  refine ⟨S, hS, fun u a b hu hper hfl hE hlight ↦ ?_⟩
  rcases lt_or_ge (b - S) (a + S) with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  obtain ⟨s₁, s₂, has₁, hs₁, hs₂, hs₂b, hclose, hends, hd₁, hd₂⟩ := h hab hu hper hfl hE hlight
  exact (lintegral_mono_set (prod_mono (Icc_subset_Icc hs₁ hs₂) subset_rfl)).trans
    (hsmall (hu.of_le (by norm_num)) hper hfl has₁ (by linarith) hs₂b hclose hends hd₁ hd₂)

variable [T2Space M]

omit [FiniteDimensional ℝ F] in
/-- **No energy is lost on the necks of Floer cylinders on bands.** Let `ω` be a closed
nondegenerate two-form on a closed manifold `M`, `H` a `C³` Hamiltonian of period one in time with
finitely many one-periodic orbits, each isolated at `t = 0`, and `J_t` almost complex structures of
period one, `C²` in charts and tamed by `ω`. There are `δ₀ > 0` and `ℓ₀ > 0` such that for all
`δ ≤ δ₀`, `ℓ ≥ ℓ₀`, every energy bound `B < ∞`, number `m` of heights, distance `D` and `ε > 0`
there is `S > 0` with the following property.

Let `u` be a `C³` Floer cylinder on a band `(a, b) × ℝ`, of period one in `t` and of energy at most
`B` over `(a, b) × [0, 1]`, and let `σ i`, `i < m`, be heights such that every window `(s, s + ℓ)`
with `s` at distance at least `D` from both ends and more than `D` from every height carries energy
less than `δ`. Then the energy of `u` over the part of the band at distance at least `S` from both
ends and from every height is at most `ε`.

The light windows are those provided at the heights of the levels of breaking Floer cylinders
(`exists_pos_forall_exists_strictMono_heights_of_floer_Ioo`). The length of the band does not
enter, and `ω` need not be exact or weakly exact. -/
theorem exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo
    (hω : ω.IsNondegenerate) (hdω : mextDeriv ω.val = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJper : Periodic J 1)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, δ ≤ δ₀ → ℓ₀ ≤ ℓ → ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      ∀ (m : ℕ) (D : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ S > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄ ⦃σ : Fin m → ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      (∀ s, a + D ≤ s → s + D ≤ b → (∀ i, D < |s - σ i|) → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∫⁻ z in {s | s ∈ Icc (a + S) (b - S) ∧ ∀ i, S ≤ |s - σ i|} ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal ε := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ ↦
      ⟨1, one_pos, fun u ↦ (hM.false (u 0)).elim⟩⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  -- Measure sizes in `M` through a Euclidean retraction.
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, R, hR, -, hRe⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic_of_snd one_pos
    hJper isCompact_univ (fun α _ ↦ (hJ α).continuousOn) (fun t _ x _ ↦ hJt t x)
    (he.of_le (by simp))
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, h⟩ :=
    hω.exists_pos_forall_lintegral_floerEnergyDensity_Icc_le_of_retraction hdω
      (hH.of_le (by norm_num)) hHper hJ
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 2) (hH.of_le (by norm_num)))
      (he.of_le (by simp)) hV (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x))))
      (hR.of_le (by simp)) (fun x ↦ hRe x (hKW (mem_univ x))) hc hJt
      (fun t x ↦ hJc t x (mem_univ x)) hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hℓ B hB m D ε hε ↦ ?_⟩
  obtain ⟨S₀, hS₀, hS⟩ := h hB (ε := ε / (m + 1)) (by positivity)
  -- Between consecutive heights `p < q` the windows of `(p + D', q - D')` are light.
  set D' := |D| + 1
  have hD' : D < D' := (le_abs_self D).trans_lt (lt_add_one _)
  have hD₀ : 0 < D' := by positivity
  refine ⟨D' + ℓ + S₀, by linarith, fun u a b σ hu hper hfl hE hlight ↦ ?_⟩
  refine (setLIntegral_prod_le_of_forall_consecutive (κ := ENNReal.ofReal (ε / (m + 1)))
    (by linarith) fun p q hap _ hqb hσ ↦ ?_).trans_eq ?_
  · rcases lt_or_ge (q - (D' + ℓ + S₀)) (p + (D' + ℓ + S₀)) with hlt | hge
    · simp [Icc_eq_empty_of_lt hlt]
    have hsub : Ioo (p + D') (q - D') ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) (by linarith)
    refine (lintegral_mono_set (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
      subset_rfl)).trans (hS (hu.mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper s (hsub hs))
        (fun z hz ↦ hfl z ⟨hsub hz.1, hz.2⟩)
        ((lintegral_mono_set (prod_mono hsub subset_rfl)).trans hE) fun s hs hs' ↦
          setLIntegral_Ioo_add_prod_lt_of_le (ENNReal.ofReal_le_ofReal hδ) hℓ (by linarith)
            (fun s hs hs' ↦ hlight s (by linarith) (by linarith) fun i ↦ ?_) hs hs')
    exact lt_abs.2 ((hσ i).imp (fun h ↦ by linarith) fun h ↦ by linarith)
  · rw [← Nat.cast_add_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp

omit [FiniteDimensional ℝ F] in
/-- **No energy is lost on the necks of Floer half-cylinders.** The estimate of
`exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo` for Floer solutions on the
half-cylinders `(a, ∞) × ℝ`, such as the ends of punctured Floer domains read in end coordinates:
if the windows `(s, s + ℓ)` with `s ≥ a + D` at distance more than `D` from `m` heights carry energy
less than `δ`, then the energy over the part of `[a + S, ∞) × [0, 1]` at distance at least `S` from
the heights is at most `ε`. The light windows are those of
`exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`. -/
theorem exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioi
    (hω : ω.IsNondegenerate) (hdω : mextDeriv ω.val = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJper : Periodic J 1)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, δ ≤ δ₀ → ℓ₀ ≤ ℓ → ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      ∀ (m : ℕ) (D : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ S > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a : ℝ⦄ ⦃σ : Fin m → ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ) →
      (∀ s ∈ Ioi a, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in Ioi a ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      (∀ s, a + D ≤ s → (∀ i, D < |s - σ i|) → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∫⁻ z in {s | a + S ≤ s ∧ ∀ i, S ≤ |s - σ i|} ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, h⟩ :=
    hω.exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo hdω hH hHper hJ hJper
      hJt hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hℓ B hB m D ε hε ↦ ?_⟩
  obtain ⟨S, hS₀, hS⟩ := h hδ hℓ hB m D hε
  -- Exhaust the half-cylinder by the bands `(a, n + S) × ℝ`.
  refine ⟨S, hS₀, fun u a σ hu hper hfl hE hlight ↦
    setLIntegral_prod_le_of_forall_inter_Icc_neg fun n ↦ (lintegral_mono_set (prod_mono ?_
      subset_rfl)).trans (hS (a := a) (b := n + S) (σ := σ)
        (hu.mono (prod_mono Ioo_subset_Ioi_self subset_rfl)) (fun s hs ↦ hper s hs.1)
        (fun z hz ↦ hfl z ⟨hz.1.1, hz.2⟩)
        ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans hE)
        fun s hs _ ↦ hlight s hs)⟩
  exact fun s ⟨hs, hsn⟩ ↦ ⟨⟨hs.1, by linarith [hsn.2]⟩, hs.2⟩

omit [FiniteDimensional ℝ F] in
/-- **No energy is lost on the necks of Floer cylinders.** The estimate of
`exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo` for Floer solutions on the
whole cylinder: if the windows `(s, s + ℓ)` at distance more than `D` from `m` heights carry energy
less than `δ`, then the energy over the part of the cylinder at distance at least `S` from the
heights is at most `ε`. The light windows are those of
`exists_pos_forall_exists_strictMono_levels_of_floer`. -/
theorem exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer
    (hω : ω.IsNondegenerate) (hdω : mextDeriv ω.val = 0)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJper : Periodic J 1)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    (hfin : (periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1).Finite) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∀ ⦃δ ℓ : ℝ⦄, δ ≤ δ₀ → ℓ₀ ≤ ℓ → ∀ ⦃B : ℝ≥0∞⦄, B ≠ ∞ →
      ∀ (m : ℕ) (D : ℝ) ⦃ε : ℝ⦄, 0 < ε → ∃ S > 0, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃σ : Fin m → ℝ⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u →
      (∀ s, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤ B →
      (∀ s, (∀ i, D < |s - σ i|) → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) <
          ENNReal.ofReal δ) →
      ∫⁻ z in {s | ∀ i, S ≤ |s - σ i|} ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
          ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, h⟩ :=
    hω.exists_pos_forall_lintegral_floerEnergyDensity_necks_le_of_floer_Ioo hdω hH hHper hJ hJper
      hJt hiso hfin
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, fun δ ℓ hδ hℓ B hB m D ε hε ↦ ?_⟩
  obtain ⟨S, hS₀, hS⟩ := h hδ hℓ hB m D hε
  -- Exhaust the cylinder by the bands `(-n - S, n + S) × ℝ`.
  refine ⟨S, hS₀, fun u σ hu hper hfl hE hlight ↦
    setLIntegral_prod_le_of_forall_inter_Icc_neg fun n ↦ (lintegral_mono_set (prod_mono ?_
      subset_rfl)).trans (hS (a := -n - S) (b := n + S) (σ := σ) hu.contMDiffOn
        (fun s _ ↦ hper s) (fun z _ ↦ hfl z)
        ((lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)).trans hE)
        fun s _ _ ↦ hlight s)⟩
  exact fun s ⟨hs, hsn⟩ ↦ ⟨⟨by linarith [hsn.1], by linarith [hsn.2]⟩, hs⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
