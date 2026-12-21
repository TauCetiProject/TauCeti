/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Bubble
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Compactness of the associativity family in a closed weakly exact manifold

The associativity of the pair-of-pants product on homology compares the two compositions
`(x₁ x₂) x₃` and `x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` on spheres with three input ends at
the moving punctures `c τ i = associativityCenter f τ i`, `f = e^{-2πL} / 4`, and an output end at
`∞`. Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its
integral over every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a
closed symplectically aspherical manifold.

In general, smooth solutions `uₖ` for parameters `τₖ` in a compact window `C`, of bounded
topological energy, have a subsequence converging in `C¹`, off a finite set `Z` of bubbling points
and the punctures of the limit parameter, and every point of `Z` carries a bubble: a plane
holomorphic for the structure frozen at the limit parameter and the bubbling point, whose area lies
between a positive quantum and the mass lost there (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation`). In a weakly exact
manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_associativityPerturbation_of_isWeaklyExact`).
  Along a subsequence the parameters converge to some `τ₀ ∈ C`, and the solutions converge in `C¹`
  on compact subsets of the plane minus the punctures of `τ₀` to a `C¹` solution `v` for the limit
  datum `K_{τ₀}`, `J_{τ₀}`, whose energy is at most the topological energy bound plus the bounds of
  the Hamiltonians of the family.

The energy may still escape along the four ends, where Floer cylinders break off, and the
long-neck ends `L → ∞` of the family are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}
  {L : ℝ} {e : M → F}

/-- **Compactness of the associativity family in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, let `H i`, `Hout`, `G` and
`G'` be period-one `C³` Hamiltonians with `|H i| ≤ B i`, `|Hout| ≤ Bout`, `|G| ≤ BG` and
`|G'| ≤ BG'`, and let `L > 4`. Let `J_τ(z, x)` be structures under the hypotheses of the
compactness theorem with bubbles
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation`): `C²` in the
charts of `M` on an open set `W` containing every pair `(τ, z)` with `τ` in a compact window `C`
and `z` off the input punctures `c τ i`, tamed by `ω` at the points of `W` off the punctures
(uniform tameness over compact subsets follows, `M` being compact), beyond `T₀` independent of `τ`
in the end coordinates of the three moving input ends and of the output end, with every frozen
structure `J_τ(z, ·)`, `τ ∈ C`, `z` off the punctures of `τ`, a smooth almost complex structure; and
`e : M → F` is an injective `C¹` map into a normed space, such as the Whitney embedding. Writing
`Sₖ` for the plane minus the punctures of `τₖ`, let `uₖ` be smooth solutions of
`(du - X_{K_{τₖ}})^{0,1} = 0` on `Sₖ` for `J_{τₖ}(z, u)` and
parameters `τₖ ∈ C`, whose loops along the ends converge pointwise, whose symplectic area densities
are integrable over `Sₖ`, and whose topological energy is at most `A`. Then no bubbling occurs:
writing `S₀` for the plane minus the punctures of the limit parameter, there are a subsequence
`φ`, a limit parameter `τ₀ ∈ C` of the `τ_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹` on `S₀`, and the solutions converge to `v` on `S₀`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₀` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for `K_{τ₀}`, `J_{τ₀}` on `S₀`, with integrable energy density and
  energy at most `A + ∑ i, B i + Bout + 2 (BG + BG')`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_associativityPerturbation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry G')) {B : Fin 3 → ℝ}
    {Bout BG BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) (hBG' : ∀ t x, |G' t x| ≤ BG') (hL : 4 < L) {C : Set ℝ}
    (hC : IsCompact C) {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, (τ, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, (∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) →
      ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ τ ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J τ z x v = J₀ x v)
    {T₀ : ℝ} {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ τ ∈ C, ∀ i s t x, T₀ ≤ s →
      J τ (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin i t x)
    (hJe' : ∀ τ ∈ C, ∀ s t x, T₀ ≤ s → J τ (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {τ : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Fin 3 → ℝ → M} {xout : ℕ → ℝ → M} {A : ℝ}
    (hτC : ∀ k, τ k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ i,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (τ k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    (hx : ∀ k i (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k i t)))
    (hxout : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout k t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i})
    (htop : ∀ k, (∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i},
        (SmoothBundleForm.eval₂ ω (u k z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x k i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout k t)) ≤
      A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ₀ ∈ C, Tendsto (fun n ↦ τ (φ n)) atTop (𝓝 τ₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        (∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∩
            v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J τ₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
                Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v)
          {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i} ∧
        ∫ y in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ₀ i}, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ₀ (equivRealProdCLM.symm z) x
            Complex.I) v y ≤ A + (∑ i, B i + Bout + 2 * (BG + BG')) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Uniform tameness over compact subsets of `W` follows from tameness, `M` being compact.
  have hJc (Q : Set (ℝ × (ℝ × ℝ))) (hQ : IsCompact Q) (hQW : Q ⊆ W)
      (hQS : ∀ q ∈ Q, ∀ i, equivRealProdCLM.symm q.2 ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) q.1 i) : ∃ κ > 0, ∀ q ∈ Q, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v) := by
    obtain ⟨κ, hκ, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := uncurry J) hQ
      isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hQW subset_rfl))
      (fun q hq x _ ↦ hJt q (hQW hq) (hQS q hq) x) he
    exact ⟨κ, hκ, fun q hq x ↦ h q hq x (mem_univ x)⟩
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_associativityPerturbation hH hHs hHout
      hHouts hG hGs hG' hG's hB hBout hBG hBG' hL hC hW hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj
  obtain ⟨φ, hφ, τ₀, hτ₀, hτφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hτC hu hfl hx hxout harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(τ₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ τ₀ hτ₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (τ₀, z) (hCW τ₀ hτ₀ z (hZS hz)) (hZS hz)) (hJ₀ τ₀ hτ₀ z (hZS hz)) (hw.of_le (by simp))
      hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, τ₀, hτ₀, hτφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
