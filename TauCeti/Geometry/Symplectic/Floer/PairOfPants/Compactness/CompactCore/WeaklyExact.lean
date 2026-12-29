/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Bubble

/-!
# Compactness of pairs of pants with core perturbations in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Transversality for the pair-of-pants product perturbs the
canonical datum `K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian
one-forms `δ_p = δ_{s,p} ds + δ_{t,p} dt`, depending on a parameter `p` of a finite-dimensional
space `P`, supported in a compact set of the interior of the core, with structures `J_p`. The counts
of the product are counts of solutions of `(du - X_{K + δ_p})^{0,1} = 0` for a regular parameter
`p`.

In general, smooth solutions `uₖ` for parameters in a compact window `A`, of bounded topological
energy, have a subsequence converging in `C¹` off a finite set `Z` of bubbling points, and every
point of `Z` carries a bubble: a plane holomorphic for the structure frozen at the limit parameter
and the bubbling point, whose area lies between a positive quantum and the mass lost there (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`). In
a weakly exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off, not even in the support of the core perturbations. This file draws
the consequence, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_pairOfPantsPerturbation_add_of_isWeaklyExact`).
  There is a constant `c ≥ 0`, depending only on the data, such that along a subsequence the
  parameters converge to some `p₀ ∈ A`, and the solutions converge in `C¹` on compact subsets of
  the whole pair of pants to a `C¹` solution `v` for the limit parameter, whose energy is at most
  the topological energy bound plus `B₀ + B₁ + B_∞ + c`.

The same conclusion for an abstract family cylindrical on the ends,
`exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact`, takes a bound on
the Floer energy, its integrability and bounds on the Hamiltonian vector fields as hypotheses. Here
these come from the family, and only the topological energy, read off the asymptotic loops, is
bounded.

The energy may still escape along the three ends, where Floer cylinders break off; that breaking
is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {e : M → F}

/-- **Compactness of pairs of pants with core perturbations in a closed weakly exact manifold.** Let
`ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, let `K` be the
pair-of-pants perturbation of period-one `C³` Hamiltonians `H_q` with `|H_q| ≤ B_q`, and let
`δ_p = δ_{s,p} ds + δ_{t,p} dt` be a jointly `C³` family of perturbations, supported for `p` in a
compact window `A` in a common compact set `D` of the core, with structures `J_p(z, x)` under the
hypotheses of the bubble theorem
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add`: `C²`
in the charts of `M` on an open set `W ⊇ A × S`, tamed by `ω` and uniformly tame over compact
subsets of `W` lying over `S`, cylindrical on the three ends, with every frozen structure
`J_p(z, ·)`, `p ∈ A`, `z ∈ S`, a smooth almost complex structure; and `e : M → F` is an injective
`C¹` map into a normed space, such as the Whitney embedding. There is a constant `c ≥ 0` with the
following property. Let `uₖ` be smooth solutions of `(du - X_{K + δ_{pₖ}})^{0,1} = 0` on `S` for
`J_{pₖ}(z, u)` and parameters `pₖ ∈ A`, whose end loops converge pointwise to loops `xₖ q`, whose
symplectic area densities are integrable over `S`, and whose topological energy
`∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `E`. Then no bubbling occurs: there are a
subsequence `φ`, a limit `p₀ ∈ A` of the parameters `p_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹` on `S`, and the solutions converge to `v` on `S`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K + δ_{p₀}})^{0,1} = 0` on `S` for `J_{p₀}(z, v)`, with
  integrable energy density and energy at most `E + B₀ + B₁ + B_∞ + c`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_pairOfPantsPerturbation_add_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ W → (∀ q ∈ D', q.2 ∈ thricePuncturedSphereReal) →
      ∃ κ > 0, ∀ q ∈ D', ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt p₀ z x) v y ≤ E + ((∑ q, B q) + c) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, _, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pairOfPantsPerturbation_add
      hH hHs hB hδs hδt hA hD hU hDU hcore hs ht hW hAW hJ hJt hJc hJ₀ hJe he he_inj
  refine ⟨c, hc, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hpA hu hfl hx harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(p₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ p₀ hp₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (p₀, z) (hAW ⟨hp₀, hZS hz⟩) (hZS hz)) (hJ₀ p₀ hp₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, p₀, hp₀, hpφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
