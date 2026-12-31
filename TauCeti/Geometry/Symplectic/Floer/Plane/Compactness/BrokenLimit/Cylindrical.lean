/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Confined
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.TotalEnergy
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Reading
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Structure
import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Closed
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Broken limits of Floer planes for perturbations which are arbitrary on a disc

Let `K` and `J` be Floer data on the plane in a closed manifold `M`, which outside a disc are the
perturbation of the positive PSS plane given by a Hamiltonian `H` and structures `J_∞(t)`. On the
disc they are arbitrary, as is needed to make the moduli spaces of planes regular. This file proves
that a sequence of solutions on the plane of bounded energy, asymptotic to a fixed nondegenerate
orbit `x₁`, converges along a subsequence to a broken configuration
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_levels_and_limit_of_forall_exp_le`):

* a solution `v` on the plane, off a finite set of bubbling points;
* a chain of Floer cylinders of `H` and `J_∞`, seen from heights which escape along the end,
  running from the end orbit of `v` to `x₁`, each off finitely many bubbling points;
* a positive mass at every bubbling point, the energy lost there: the energies of the solutions over
  a small disc about the point converge to the mass plus the energy of the limit over the disc.

The energies of all the pieces and all the masses add up to at most the lower limit of the energies
of the solutions.

For the proof, take first the chain of levels along the end, by the theorem for half-cylinders.
Away from the heights and from the base of the end, windows of the solutions carry little energy,
so the energy densities are bounded there. Every compact part of the end avoids the heights in the
limit, so all bubbling on the plane happens in one disc. Hence the solutions converge on the plane
off finitely many points along a further subsequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6, 4.7 and 12.1.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {H : ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T : ℝ} {e : M → F}

omit [FiniteDimensional ℝ F] in
/-- **Away from the heights where energy concentrates, the bubbling of planes is confined to a
disc.** Let `H` be a Hamiltonian of period one and `J_∞` structures with the hypotheses of the
small-energy bound for the energy density. There is `δ₁ > 0` with the following property. Let `uₙ`
be smooth solutions on the plane for data which are those of `H` and `J_∞` beyond the height `T` of
the end, and let `σ i n → ∞` be finitely many heights such that every window `(s, s + ℓ)` of length
`ℓ ≥ 3` with `s ≥ T + D` and at distance more than `D` from all heights carries energy at most `δ₁`.
Then the energy densities are eventually bounded near every point off some compact set. -/
private theorem exists_isCompact_forall_exists_nhds_eventually_le (hω : ω.IsNondegenerate)
    (hT : 2 ≤ T) (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x)) (hJper : Periodic Jend 1)
    (hJe : ∀ s t x, T ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) :
    ∃ δ₁ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄, (∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n)) →
      (∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap) →
      ∀ ⦃k : ℕ⦄ ⦃σ : Fin k → ℕ → ℝ⦄ ⦃ℓ D : ℝ⦄, 3 ≤ ℓ → (∀ i, Tendsto (σ i) atTop atTop) →
      (∀ n s, T + D ≤ s → (∀ i, D < |s - σ i n|) →
        ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ H w.2) (u n ∘ realChart positive.cylindricalEndLift) z) ≤ ENNReal.ofReal δ₁) →
      ∃ C : Set (ℝ × ℝ), IsCompact C ∧ ∀ z ∉ C, ∃ N ∈ 𝓝 z, ∃ A, ∀ᶠ n in atTop, ∀ y ∈ N,
        ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) y ≤ A := by
  have hHs' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  obtain ⟨hJ', hX', ⟨c, hc, hJc⟩, -⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hHs hJ hJt hJper he
      he_inj hnd
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le hHs' hH he
  obtain ⟨δ₁, hδ₁, A, hA⟩ := hω.exists_pos_forall_floerEnergyDensity_le_of_setLIntegral_le hH hJ'
    hX' (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hde hc hJc hB
  refine ⟨δ₁, hδ₁, fun u hu hfl k σ ℓ D hℓ hσ hlight ↦ ⟨_,
    isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * (T + |D| + 1))),
    fun z hz ↦ ?_⟩⟩
  obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
  rw [endSign_positive, one_mul] at hζ
  have hφ := contDiff_realChart (positive.contDiff_cylindricalEndLift (n := (⊤ : ℕ∞)))
  -- The densities of the readings are bounded over compact parts of the end.
  refine forall_mem_image_exists_mem_nhds_eventually_forall_le_of_isCompact_mul
    (O := {ζ : ℝ × ℝ | T + |D| + 1 < ζ.1}) (isOpen_lt continuous_const continuous_fst)
    positive.isOpenMap_realChart_cylindricalEndLift
    (J := fun ζ ↦ (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det)
    (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv (by simp))).continuousOn
    (fun ζ _ ↦ positive.det_fderiv_realChart_cylindricalEndLift_pos ζ)
    (fun Q hQ hQO ↦ ⟨A, ?_⟩) _ (mem_image_of_mem _ hζ)
  obtain ⟨S, hS⟩ := (hQ.image continuous_fst).bddAbove
  filter_upwards [eventually_all.2 fun i ↦ (hσ i).eventually_gt_atTop (S + |D|)] with n hn ξ hξ
  have hξS : ξ.1 ≤ S := hS (mem_image_of_mem _ hξ)
  have hξT : T + |D| + 1 < ξ.1 := hQO hξ
  have hT' (z : ℝ × ℝ) (hz : z ∈ Ioo (ξ.1 - 1) (ξ.1 - 1 + ℓ) ×ˢ (univ : Set ℝ)) : T ≤ z.1 := by
    linarith [hz.1.1, abs_nonneg D]
  rw [← floerEnergyDensity_comp_realChart_of_forall_exp_le hT hKH hH hHs'
    (by linarith [abs_nonneg D]) ((hu n).mdifferentiable (by simp) _)]
  refine hA (a := ξ.1 - 1) (b := ξ.1 - 1 + ℓ)
    (((hu n).comp hφ.contMDiff).of_le (by norm_num)).contMDiffOn
    (fun s _ t ↦ by simp only [comp_apply, realChart_cylindricalEndLift_add_one])
    (fun z hz ↦ ?_) (hlight n _ (by linarith [le_abs_self D]) fun i ↦ ?_) ξ
    ⟨by linarith, by linarith⟩
  · have h := isComplexLinearMap_comp_realChart_of_forall_exp_le hT hKH hH hHs' (hT' z hz)
      ((hu n).mdifferentiable (by simp) _) (hfl n _)
    rwa [hJe _ _ _ (hT' z hz)] at h
  · rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith [hn i, le_abs_self D]) (le_abs_self _)

/-- **The end orbit of a solution on the plane.** A solution on the plane of finite energy, for data
which are those of `H` and `J_∞` beyond the height `T` of the end, converges along the end to a
one-periodic orbit of `H`. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_comp_realChart
    (hω : ω.IsNondegenerate)
    (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hint : Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t)))) (e ∘ y)
        atTop := by
  set Z : Set (ℝ × ℝ) := {z | ‖equivRealProdCLM.symm z‖ ≤ Real.exp (2 * Real.pi * T)}
  have hZ : IsCompact Z := isCompact_setOf_norm_equivRealProdCLM_symm_le _
  have hK {z : ℝ × ℝ} (hz : z ∈ Zᶜ) (w : ℂ) : (fun x ↦ K (equivRealProdCLM.symm z) x w) =
      fun x ↦ positive.perturbation H (equivRealProdCLM.symm z) x w := by
    rw [hKH _ (not_le.1 hz).le]
  obtain ⟨y, hy, hyu, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_pssPlanePerturbation_of_isBounded
      positive hH hHs hnd hJ hJt hJe he he_inj hde hZ.isBounded hv.contMDiffOn
      (fun z hz ↦ by
        rw [← ω.perturbedMFDeriv_congr_perturbation
          (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          (Ks' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
          (Kt' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
          (hK hz 1) (hK hz Complex.I)]
        exact hfl z)
      (by
        rw [← setLIntegral_congr_fun hZ.isClosed.isOpen_compl.measurableSet fun z hz ↦
          congrArg ENNReal.ofReal <| ω.floerEnergyDensity_congr_perturbation
            (Ks := fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (Kt := fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
            (Ks' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
            (Kt' := fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
            (hK hz 1) (hK hz Complex.I)]
        exact ((setLIntegral_le_lintegral _ _).trans_lt hint.lintegral_lt_top).ne)
  refine ⟨y, hy, ?_⟩
  simpa only [TauCeti.Complex.realChart_mk, endSign_positive, one_mul] using hyu

/-- **Floer planes for perturbations which are arbitrary on a disc converge to a broken
configuration.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Let `K` and `J` be
Floer data on the plane, `C³` in the charts of `M`, with `J` tamed by `ω`. Outside the disc of
radius `exp (2πT)`, `T ≥ 2`, let `K` be the perturbation of the positive plane for a `C⁴`
Hamiltonian `H` of period one with nondegenerate one-periodic orbits, and let `J` be `J_∞(t)` at the
image `ℓ(s, t)`, `s ≥ T`, under the end lift, where the `J_∞(t)` are smooth almost complex
structures. Let `e : M → F` be an injective `C¹` map with injective differential into a
finite-dimensional normed space.

Let `uₖ` be smooth solutions on the plane of integrable energy density and energy at most `A`, whose
loops at `t = 0` converge to a one-periodic orbit `x₁` of `H` along the end. Then along a
subsequence `φ`:

* the solutions converge, locally uniformly after applying `e`, off a finite set `Z`, to a `C³`
  solution `v` of finite energy, and the points of `Z` carry positive masses `m`: for `z ∈ Z` and
  small `ε > 0` the energies of `u_(φ n)` over `B_ε(z)` converge to `m z` plus the energy of `v`
  over the disc;
* there are finitely many heights `σ i n → ∞`, which drift apart, orbits `γ 0, …, γ k = x₁` of `H`,
  and levels `w i`, `C³` Floer cylinders of finite energy from `γ i` to `γ (i + 1)`, to which the
  ends translated by the heights converge off the translates of finite sets `Z' i ⊆ ℝ × [0, 1)`,
  whose points carry positive masses `μ i`, in the same sense for the translated ends and `w i`;
* the loops of `v` converge along the end to `γ 0`;
* the energies of `v` and of the levels and all the masses add up to at most the lower limit of
  the energies of `u_(φ n)`: every smaller number is eventually less than these energies. -/
theorem exists_strictMono_levels_and_limit_of_forall_exp_le (hω : ω.IsNondegenerate) (hT : 2 ≤ T)
    (hKH : ∀ w, Real.exp (2 * Real.pi * T) ≤ ‖w‖ → K w = positive.perturbation H w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ v α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x v) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ s t x, T ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jend t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    {u : ℕ → ℝ × ℝ → M} {A : ℝ} {x₁ : ℝ → M} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hfl : ∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n)))
    (hA : ∀ n, ∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u n) z ≤ A)
    (hx₁ : x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hux₁ : ∀ n, Tendsto (fun s ↦ e (u n (realChart positive.cylindricalEndLift (s, 0)))) atTop
      (𝓝 (e (x₁ 0)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (k : ℕ) (σ : Fin k → ℕ → ℝ)
        (γ : Fin (k + 1) → ℝ → M) (Z' : Fin k → Finset (ℝ × ℝ)) (w : Fin k → ℝ × ℝ → M)
        (μ : Fin k → ℝ × ℝ → ℝ),
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 v ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) ∧
        Integrable (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v) ∧
        (∀ z ∈ Z, 0 < m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        γ (Fin.last k) = x₁ ∧
        (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
        TendstoUniformly (fun s t ↦ e (v (realChart positive.cylindricalEndLift (s, t))))
          (e ∘ γ 0) atTop ∧
        (∀ i, (Z' i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (w i) ∧ (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ fun z ↦ u (φ n) (realChart positive.cylindricalEndLift (z + (σ i n, 0))))
            (e ∘ w i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z' i} ∧
          (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend z.2 (w i z))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i))
            (univ ×ˢ Ico 0 1) ∧
          (∀ z ∈ Z' i, 0 < μ i z) ∧
          (∀ z ∈ Z' i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
                (fun w ↦ u (φ n) (realChart positive.cylindricalEndLift (w + (σ i n, 0)))) y) atTop
            (𝓝 (μ i z + ∫ y in ball z ε,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) y))) ∧
          TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
          TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop) ∧
        ∀ a < (∫ z, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) + ∑ z ∈ Z, m z +
          ∑ i, ((∫ z in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z) + ∑ z ∈ Z' i, μ i z),
          ∀ᶠ n in atTop, a < ∫ z, ω.floerEnergyDensity
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) z := by
  obtain ⟨hJ', hJt', hJp⟩ := hω.contDiffOn_and_tames_and_periodic_endStructure hJ hJt hJe
  -- The chain of levels, for windows of energy below the small-energy threshold.
  obtain ⟨δ₁, hδ₁, hcpt⟩ := hω.exists_isCompact_forall_exists_nhds_eventually_le hT hKH hH
    (hHs.of_le (by norm_num)) (fun α ↦ (hJ' α).of_le (by norm_num)) hJt' hJp hJe he he_inj hde hnd
  obtain ⟨δ₀, hδ₀, ℓ₀, -, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi hHs hH hJ' hJp
      hJ₀ he he_inj hde hJt' hnd
  have hread (n : ℕ) := integrableOn_and_setIntegral_comp_realChart_le_of_forall_exp_le hT hKH hH
    (hHs.of_le (by norm_num)) ((hu n).mdifferentiable (by simp))
    (fun z ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfl n z)) (hint n) (hA n)
  obtain ⟨φ, hφm, k, σ, hσd, hσ, -, -, ⟨D, hlight⟩, γ, Z', w, μ, hγk, hγ, hw, hbase⟩ :=
    hlev (lt_min hδ₀ hδ₁) (min_le_left _ _) (le_max_left ℓ₀ 3) (sub_one_lt T)
      (u := fun n ↦ u n ∘ realChart positive.cylindricalEndLift)
      (fun n ↦ ((hu n).comp (contDiff_realChart
        positive.contDiff_cylindricalEndLift).contMDiff).contMDiffOn)
      (fun n s t ↦ by simp only [comp_apply, realChart_cylindricalEndLift_add_one])
      (fun n z hz ↦ hJe _ _ _ hz ▸ isComplexLinearMap_comp_realChart_of_forall_exp_le hT hKH hH
        (hHs.of_le (by norm_num)) hz ((hu n).mdifferentiable (by simp) _) (hfl n _))
      (fun n ↦ (hread n).1) (fun n ↦ (hread n).2) hx₁ hux₁
  -- The bubbling on the plane is confined to a compact set, so there is a limit on the plane.
  obtain ⟨C, hC, hbd⟩ := hcpt (u := fun n ↦ u (φ n)) (fun n ↦ hu _) (fun n ↦ hfl _)
    (le_max_right ℓ₀ 3) hσ fun n s hs hsσ ↦
      (hlight n s hs hsσ).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨ψ, Z, v, m, hψ, -, hv, hconv, hpt, hvfl, hvint, hm, hball, -⟩ :=
    hω.exists_subseq_contMDiffOn_limit_of_isCompact he he_inj isOpen_univ hJ (hX 1)
      (hX Complex.I) (fun z _ ↦ hJt z) (fun n ↦ (hu (φ n)).contMDiffOn) (fun n z _ ↦ hfl _ z)
      (fun n ↦ (hint _).integrableOn) (fun n ↦ by simpa using hA (φ n)) hC (subset_univ C)
      fun z hz ↦ hbd z hz.2
  simp only [contMDiffOn_univ, integrableOn_univ, ← compl_eq_univ_sdiff, mem_univ, true_implies]
    at hv hvint hconv hpt hvfl
  -- The chain starts at the end orbit of the limit.
  obtain ⟨y, hy, hyv⟩ := hω.exists_mem_periodicSolutions_tendstoUniformly_comp_realChart hKH hH hHs
    hJ hJt hJe he he_inj hde hnd (hv.of_le (by norm_num)) hvfl hvint
  have hept (z) (hz : z ∈ (Z : Set (ℝ × ℝ))ᶜ) := (he.continuous.tendsto _).comp (hpt z hz)
  obtain ⟨N, hN⟩ := exists_forall_le_fst_realChart_positive_cylindricalEndLift_notMem Z
    Z.finite_toSet.isCompact
  have hγ₀ : γ 0 = y := hbase hψ (g := v ∘ realChart positive.cylindricalEndLift)
    ((eventually_ge_atTop N).mono fun s hs ↦ hept _ (hN (s, 0) hs)) hy (hyv.tendsto_at 0)
  choose hZ' _ hw₃ hwper hwconv hwfl hwint hκμ hwball _ _ hbot _ htop _ using hw
  have hψ' := hψ.tendsto_atTop
  have hμ i z hz := (hwball i z hz).mono fun _ h ↦ h.comp hψ'
  refine ⟨φ ∘ ψ, hφm.comp hψ, Z, v, m, k, fun i n ↦ σ i (ψ n), γ, Z', w, μ, hv, hconv, hvfl, hvint,
    hm, hball, fun i ↦ (hσ i).comp hψ', fun i j hij ↦ (hσd i j hij).comp hψ', hγk, hγ, hγ₀ ▸ hyv,
    fun i ↦ ⟨hZ' i, hw₃ i, hwper i, (hwconv i).comp_tendsto hψ', hwfl i, hwint i,
      fun z hz ↦ hκ.trans_le (hκμ i z hz), hμ i, hbot i, htop i⟩, fun a ha ↦ ?_⟩
  exact hω.eventually_lt_integral_floerEnergyDensity_of_levels hT hKH hH (hHs.of_le (by norm_num))
    (fun α ↦ (hJ α).of_le (by norm_num)) (fun v α ↦ (hX v α).of_le (by norm_num)) hJt hJe he he_inj
    (fun n ↦ hu _) (fun n ↦ hfl _) (fun n ↦ hint _) hept hvint (fun z hz ↦ (hball z hz).frequently)
    (fun i ↦ (hσ i).comp hψ') (fun i j hij ↦ (hσd i j hij).comp hψ') hZ' hwper
    (fun i y hy ↦ ((hwconv i).tendsto_at hy).comp hψ') hwint (fun i z h ↦ (hμ i z h).frequently) ha

end TauCeti.SmoothTwoForm.IsNondegenerate
