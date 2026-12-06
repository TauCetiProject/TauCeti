/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Bubble

/-!
# The long-neck end of the capped comparison family in a closed weakly exact manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the
structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. As
`R → ∞` the necks of length `R - 1` along the three ends stretch.

In a closed manifold, solutions of bounded symplectic area have a subsequence converging in `C¹`
off finite sets of bubbling points: on a window `Ω` of a truncation of the pair of pants to a Floer
solution of the pair-of-pants data, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
window `Ω'_q` of the cap of each PSS plane to a Floer solution of the data with no neck; every
bubbling point carries a bubble, a plane holomorphic for the frozen capped structure there, whose
area lies between a positive quantum and the mass lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`). When the
two-form is weakly exact (`TauCeti.IsWeaklyExact`), as the symplectic form of a closed
symplectically aspherical manifold is, such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so there are
no bubbling points. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling at the long-neck end**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_cappedComparison_longNeck_of_isWeaklyExact`).
  Along one subsequence the solutions converge in `C¹` on the whole window `Ω` to a Floer solution
  `v` of the pair-of-pants data, and the translated solutions converge in `C¹` on the whole window
  `Ω'_q` of each cap to a Floer solution `v'_q` of the data with no neck; the limits have integrable
  energy densities, and their energies together are at most `A + 2 (B₀ + B₁ + B_∞)`.

The cylindrical ends of the PSS planes below their caps, the Floer cylinders that break off along
the three necks and the pole `∞` are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- **Compactness without bubbling at the long-neck end of the capped comparison family in a closed
weakly exact manifold.** Let `ω` be weakly exact, under the hypotheses of the compactness theorem
with bubbles at this end,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`: a compact window
`D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q` of the plane for the
three PSS planes. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere
into `M` solving the Floer equation of the comparison family at parameters `Rₖ ≥ 2` with
`T < Rₖ + 1`, with integrable symplectic area density and area `∫ uₖ^* ω ≤ A`, and let `Ω ⊆ D₀`
and `Ω'_q ⊆ D_q` be open windows as in that theorem. Then no bubbling occurs: there are a
subsequence `φ` and maps `v`, `v'_q` such that, along `φ`,

* `v` is `C¹` on `Ω`, the solutions converge to `v` on `Ω` locally uniformly after applying `e`,
  pointwise, and in `C¹` in every chart of `M`, and `v` solves the Floer equation of the
  pair-of-pants data for the capped structure of neck length `T` on `Ω`, with integrable energy
  density;
* for each end `q`, the same holds on `Ω'_q` for the translated maps `u_{φ n} ∘ χ_{q, φ n}`, the
  limit `v'_q`, the capped data with no neck and the capped structure with no neck;
* the energies of `v` over `Ω` and of the `v'_q` over the `Ω'_q` are together at most
  `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_cappedComparison_longNeck_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {Ω : Set (ℝ × ℝ)} {Ω' : Puncture → Set (ℝ × ℝ)} {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A : ℝ}
    (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D₀) (hΩ' : ∀ q, IsOpen (Ω' q)) (hΩ'D : ∀ q, Ω' q ⊆ D q)
    (hΩ'q : ∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (hR2 : ∀ k, 2 ≤ R k) (hRT : ∀ k, T < R k + 1)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (harea : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
    (hA : ∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M) (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
      -- The pair of pants.
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop Ω ∧
      (∀ z ∈ Ω, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
          (v y))
        (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v) Ω ∧
      -- The caps of the three PSS planes.
      (∀ q, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
          (Ω' q) ∧
        (∀ z ∈ Ω' q, Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z)
          atTop (𝓝 (v' q z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
          (fderiv ℝ (extChartAt I α ∘ v' q)) atTop (Ω' q ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' q, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
            (v' q y))
          (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) (v' q))
          (Ω' q)) ∧
      -- The energy.
      (∫ y in Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ q, ∫ y in Ω' q, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (v' q) y ≤ A + 2 * ∑ q, B q := by
  have : T2Space M := .of_injective_continuous he_inj
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt)
  obtain ⟨_, -, κ, κ', hκ, hκ', hcomp⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, -, hvC, hv, hvp, hvd, hvfl, hvint, -, -, hcap, hsum,
    hbub, hbub'⟩ := hcomp hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl harea hA
  -- A bubbling point `z` would carry a bubble of area at least a positive quantum and at most the
  -- mass lost at `z`, holomorphic for a smooth structure tamed by `ω`, but a bubble of finite area
  -- has area zero in a weakly exact manifold.
  have hZe : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hωW
      (hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _))
      ⟨_, (h₀.cappedAlmostComplex J hJ 1 T _).almostComplexStructureAt_apply⟩
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hκw
    exact (hκ z).not_ge hκw
  have hZ'e (q : Puncture) : Z' q = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub' q z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hωW
      (hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _))
      ⟨_, (h₀.cappedAlmostComplex J hJ 1 0 _).almostComplexStructureAt_apply⟩
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hκw
    exact (hκ' q z).not_ge hκw
  subst hZe
  simp only [Finset.coe_empty, sdiff_empty] at hvC hv hvp hvd hvfl hvint
  simp only [hZ'e, Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hsum
  refine ⟨φ, v, v', hφ, hvC, hv, hvp, hvd, hvfl, hvint, fun q ↦ ?_, hsum⟩
  obtain ⟨-, -, hvC', hv', hvp', hvd', hvfl', hvint', -, -⟩ := hcap q
  simp only [hZ'e q, Finset.coe_empty, sdiff_empty] at hvC' hv' hvp' hvd' hvfl' hvint'
  exact ⟨hvC', hv', hvp', hvd', hvfl', hvint'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
