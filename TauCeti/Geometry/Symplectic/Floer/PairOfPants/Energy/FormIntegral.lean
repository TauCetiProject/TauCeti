/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Closed two-forms over Floer pairs of pants of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J` be Floer data on
the pair of pants `S = ℂ ∖ {0, 1}` which are cylindrical far out on the ends: on the end `q` the
perturbation `K` is `H_q(t) dt` and `J` is a time-dependent structure `J_q(t)`, for Hamiltonians
`H_q` of period one with isolated one-periodic orbits. This file shows that the energy of a solution
`u : S → M` of the Floer equation `(du - X_K)^{0,1} = 0` controls the integral of every closed
two-form `φ` along `u`: for every `E` there is a constant `C` with `‖∫_{S_R} u^* φ‖ ≤ C` for all
solutions of energy at most `E` and all truncations `S_R` of `S`
(`IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`, in the namespace
`TauCeti.SmoothTwoForm`).

The solutions are not assumed to converge along the ends, and the pullback `u^* φ` is not assumed
to be integrable over `S`. On a fixed truncation the integrand is at most `A (ρ + 1)` for the energy
density `ρ` (`IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity`), and
the truncation has finite area. The annuli of the ends beyond it are arbitrarily long; in the
positive end charts they are Floer cylinders of the end data, of energy at most `E`, over which the
integral is bounded independently of the length
(`IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`).

In the pair-of-pants product solutions are counted by the classes they span with caps of the
asymptotic orbits. Applied to the closed forms whose periods determine these classes, the bound
shows that solutions of bounded energy represent only finitely many of them.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`:
  the integral of a closed two-form over the truncations of a Floer pair of pants is bounded in
  terms of the energy.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 (the energy of solutions of the inhomogeneous equation) and 12.4 (the pair-of-pants
  product).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

/-- If `‖f‖ ≤ A (ρ + 1)` on a measurable set `D` of finite measure, and `∫ ρ ≤ E₀` over a larger
set, then `‖∫_D f‖ ≤ A (E₀ + vol D)`. No measurability of `f` or `ρ` is needed. -/
private theorem norm_setIntegral_le_of_forall_norm_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℝ × ℝ → G} {ρ : ℝ × ℝ → ℝ} {D S : Set (ℝ × ℝ)} {A E₀ : ℝ}
    (hD : MeasurableSet D) (hDv : volume D ≠ ∞) (hDS : D ⊆ S) (hA : 0 ≤ A)
    (hρ : ∀ z ∈ D, 0 ≤ ρ z) (hf : ∀ z ∈ D, ‖f z‖ ≤ A * (ρ z + 1))
    (hE : ∫⁻ z in S, ENNReal.ofReal (ρ z) ≤ ENNReal.ofReal E₀) :
    ‖∫ z in D, f z‖ ≤ A * (max E₀ 0 + volume.real D) := by
  have h : ‖∫ z in D, f z‖ₑ ≤ ENNReal.ofReal (A * (max E₀ 0 + volume.real D)) :=
    calc ‖∫ z in D, f z‖ₑ ≤ ∫⁻ z in D, ‖f z‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z in D, ENNReal.ofReal A * (ENNReal.ofReal (ρ z) + 1) := by
          refine setLIntegral_mono' hD fun z hz ↦ ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hρ z hz) zero_le_one,
            ← ENNReal.ofReal_mul hA]
          exact ENNReal.ofReal_le_ofReal (hf z hz)
      _ = ENNReal.ofReal A * ((∫⁻ z in D, ENNReal.ofReal (ρ z)) + volume D) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, setLIntegral_one]
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (max E₀ 0) + ENNReal.ofReal (volume.real D)) := by
          rw [ofReal_measureReal hDv]
          gcongr
          exact (lintegral_mono_set hDS).trans
            (hE.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := by
          rw [← ENNReal.ofReal_add (le_max_right _ _) measureReal_nonneg, ← ENNReal.ofReal_mul hA]
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over a fixed truncation.** For a continuous two-form `φ`, the integrals of `u^* φ`
over the parts `S_R`, `R ≤ T`, of the truncation `S_T` are bounded over all solutions `u` of the
Floer equation of energy at most `E₀`. -/
private theorem IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_le
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (E₀ T : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R ≤ T, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun u ↦ (hM.false (u 0)).elim⟩
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, r, hr, -, hre⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  set D := Complex.equivRealProdCLM.symm ⁻¹' truncation T
  have hD : IsCompact D := isCompact_preimage_truncation T
  have hDS : D ⊆ thricePuncturedSphereReal := preimage_truncation_subset_thricePuncturedSphereReal T
  have hKv (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ D) (x : M) :=
    (contMDiffOn_thricePuncturedSphereReal_prod_univ_of_forall_contMDiffAt hK v).contMDiffAt
      ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
        (mk_mem_prod (hDS hz) (mem_univ x)))
  -- The structures are uniformly tame and the Hamiltonian vector fields bounded over `S_T`.
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD
    (fun α ↦ (hJ α).mono (prod_mono hDS subset_rfl)) (fun z hz ↦ hJt z (hDS hz)) (hKv 1)
    (hKv Complex.I) he₁
  obtain ⟨A, hA₀, hA⟩ := hω.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity hφ he₁ hV
    (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x)))) (hr.of_le (by simp))
    (fun x ↦ hre x (hKW (mem_univ x))) hc B
  refine ⟨A * (max E₀ 0 + volume.real D), fun u hu hfl hE R hR ↦ ?_⟩
  have hRT : Complex.equivRealProdCLM.symm ⁻¹' truncation R ⊆ D := fun _ hz ↦ truncation_mono hR hz
  have hRc := isCompact_preimage_truncation R
  refine (norm_setIntegral_le_of_forall_norm_le hRc.measurableSet hRc.measure_lt_top.ne
    (hRT.trans hDS) hA₀ (fun z hz ↦ hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le
      (hJc z (hRT hz) (u z)) (hfl z (hDS (hRT hz)))) (fun z hz ↦ hA ((hu.contMDiffAt
        (isOpen_thricePuncturedSphereReal.mem_nhds (hDS (hRT hz)))).mdifferentiableAt one_ne_zero)
          (hJc z (hRT hz) (u z)) (hB z (hRT hz) _).1 (hB z (hRT hz) _).2
          (hfl z (hDS (hRT hz)))) hE).trans ?_
  gcongr
  exact hD.measure_lt_top.ne

/-- **The bound over the annuli of an end.** Beyond the height `T = max T₀ 2 + 1` of the end `q`,
the integrals of a closed two-form over the annuli of the solutions of energy at most `E₀` are
bounded independently of their length. -/
private theorem IsNondegenerate.exists_forall_norm_setIntegral_annulus_le
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, max T₀ 2 + 1 ≤ R → ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | max T₀ 2 + 1 < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  set a := max T₀ 2
  have ha₀ : 0 ≤ a := le_max_of_le_right zero_le_two
  have hHs₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)) := hHs.of_le (by norm_num)
  -- The end structures are those of `J` along the circle at the height `a`.
  have hmem (t : ℝ) : positiveEndChart q (a, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right two_pos)
  have hJa (t : ℝ) (x : M) : J (positiveEndChart q (a, t)) x = Jq q t x :=
    hJe a t x (le_max_left _ _)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH)
    (contDiffOn_almostComplexInChartAt_of_contDiff_comp hJ
      ((contDiff_positiveEndChart q 2).comp (contDiff_const.prodMk contDiff_id)) hmem hJa)
    (fun t ↦ funext fun x ↦ by rw [← hJa, ← hJa, positiveEndChart_add_one])
    (fun t x ↦ hJa t x ▸ hJt _ (hmem t) x)
    (fun x hx ↦ (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
      (fun y hy _ ↦ (hiso y hy).mono fun _ h y' hy' _ ↦ h y' hy') x hx fun _ ↦ mem_univ _).mono
        fun _ h x' hx' ↦ h x' hx' fun _ ↦ mem_univ _) E₀
  refine ⟨C, fun u hu hfl hE R hR ↦ ?_⟩
  obtain ⟨hu', hper, hfl'⟩ := contMDiffOn_and_periodic_and_isComplexLinearMap_comp_positiveEndChart
    hKH hH hHs₁ hJe (by norm_num) hu hfl
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  rw [← rectangleIntegral_comp_positiveEndChart (hφ.of_le (by norm_num)) hu₁ q (by linarith) hR]
  -- The end is a Floer cylinder of the end data on the band `(a, R + 1) × ℝ`.
  refine hC (a := a) (b := R + 1)
    (hu'.mono (prod_mono (fun s hs ↦ ha₀.trans_lt hs.1) subset_rfl)) (fun s _ ↦ hper s)
    (fun z hz ↦ hfl' z hz.1.1.le) ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self
      subset_rfl)).trans ((setLIntegral_floerEnergyDensity_comp_positiveEndChart_le q hKH hH
        (fun t ↦ (hHs₁.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero)
        (hu₁.mdifferentiableOn one_ne_zero) ha₀ (le_max_left _ _)).trans hE))
    (a + 1) ⟨by linarith, by linarith⟩ R ⟨by linarith, by linarith⟩ hR

/-- **Closed two-forms over Floer pairs of pants of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`. Let `K` be a perturbation datum on the pair of pants `S` which is
`C¹` on `S × M`, and `J(z, x)` almost complex structures tamed by `ω`, `C²` in the charts of `M`
over `S`. Suppose that beyond the height `T₀` of every end `q` the perturbation is `H_q(t) dt` in
the end chart and the structure is `J_q(t)` in the positive end chart, for `C³` Hamiltonians `H_q`
of period one whose one-periodic orbits are isolated. Then for every closed `C¹` two-form `φ` on `M`
and every `E₀` there is a constant `C` such that `‖∫_{S_R} u^* φ‖ ≤ C` for every solution `u` of the
Floer equation `(du - X_K)^{0,1} = 0` on `S` of energy at most `E₀` and every truncation `S_R`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hK : ∀ (w : ThricePuncturedSphere) x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ K p.1 p.2) ((w : ℂ), x))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  set T := max T₀ 2 + 1
  have hT₀ : 0 ≤ T := by linarith [le_max_right T₀ 2]
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_truncation_le_of_le hφ₀ hK
    (fun α ↦ (hJ α).continuousOn) hJt E₀ T
  choose C' hC' using fun q ↦ hω.exists_forall_norm_setIntegral_annulus_le hφ hdφ hJ hJt q (hKH q)
    (hH q) (hHs q) (hJe q) (hiso q) E₀
  refine ⟨max C (C + ∑ q, C' q), fun u hu hfl hE R ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  rcases le_total R T with hR | hR
  · exact (hC hu₁ hfl hE R hR).trans (le_max_left _ _)
  rw [setIntegral_preimage_truncation_eq_add_sum hT₀ hR
    (((hφ₀.continuousOn_apply_mfderiv isOpen_thricePuncturedSphereReal hu₁ (1, 0) (0, 1)).mono
      (preimage_truncation_subset_thricePuncturedSphereReal R)).integrableOn_compact
        (isCompact_preimage_truncation R))]
  exact ((norm_add_le _ _).trans (add_le_add (hC hu₁ hfl hE T le_rfl)
    (norm_sum_le_of_le _ fun q _ ↦ hC' q hu hfl hE R hR))).trans (le_max_right _ _)

end TauCeti.SmoothTwoForm
