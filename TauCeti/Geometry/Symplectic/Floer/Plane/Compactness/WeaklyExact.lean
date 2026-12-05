/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble

/-!
# Compactness of PSS planes in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `K` be the perturbation
`TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end sign `ε`, given by a period-one
Hamiltonian `H` with `|H| ≤ B`, and let `J(z, x)` be structures tamed by `ω`, equal far out on the
end to structures `J_∞(t, x)` in the end coordinates. PSS planes, the solutions of
`(du - X_K)^{0,1} = 0` on the plane `ℂ`, are counted by the Piunikhin–Salamon–Schwarz maps and by
the unit of the pair-of-pants product.

In general, smooth solutions `uₖ` whose capped end actions `aₖ` satisfy `ε aₖ ≤ A` have a
subsequence converging in `C¹` off a finite set `Z` of bubbling points, and every point of `Z`
carries a bubble: a plane holomorphic for the structure frozen at the bubbling point, whose area
lies between a positive quantum and the mass lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation`). In
a weakly exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformly_comp_subseq_pssPlanePerturbation_of_isWeaklyExact`). Along a
  subsequence the solutions converge in `C¹` on compact subsets of the whole plane to a `C¹` PSS
  plane `v` with energy at most `A + B`.

The energy may still escape along the end, where Floer cylinders break off; that breaking is not
treated here. The same statement for Floer cylinders is, in the same namespace,
`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **Compactness of PSS planes in a closed weakly exact manifold.** Let `ω` be a nondegenerate
two-form on a closed manifold `M` that is weakly exact, let `K` be the perturbation of a PSS plane
`p` with end sign `ε` given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`, and let `J(z, x)`
be structures on the tangent spaces of `M`, tamed by `ω` and `C²` read in the chart at every point
of `M`, which far out on the end are structures `J_∞(t, x)` in the end coordinates, and with every
frozen structure `J(z, ·)` a smooth almost complex structure. Let `e : M → F` be an injective `C¹`
map into a normed space, such as the Whitney embedding. Let `uₖ` be smooth solutions of
`(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops along the circles
`‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it bounds, have capped
actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then no bubbling occurs: there are a
subsequence `φ` and a map `v` such that, along `φ`,

* `v` is `C¹`, and the solutions converge to `v` locally uniformly after applying `e`, and
  pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation, with integrable energy density and energy at most `A + B`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_pssPlanePerturbation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a : ℕ → ℝ}
    {A : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (ha : ∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
        (𝓝 (a k)))
    (hA : ∀ k, p.endSign * a k ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
      Integrable (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) ∧
      ∫ y, ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤ A + B := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_pssPlanePerturbation p
      hH hHs hB hJ hJt hJe hJ₀ he he_inj
  obtain ⟨φ, Z, v, m, hφ, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE, hbub⟩ :=
    hcomp hu hfl ha hA
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ z > 0` and at most
  -- the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW (hJt z) (hJ₀ z) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκw
    exact (hκ z).not_ge hκw
  subst hZ
  simp only [Finset.coe_empty, compl_empty, contMDiffOn_univ, tendstoLocallyUniformlyOn_univ,
    mem_univ, forall_const] at hv hconv hpt hvfl
  simp only [Finset.coe_empty, compl_empty, univ_inter] at hdconv
  simp only [Finset.coe_empty, compl_empty, integrableOn_univ] at hint_v
  simp only [Finset.coe_empty, compl_empty, setIntegral_univ, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, v, hφ, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
