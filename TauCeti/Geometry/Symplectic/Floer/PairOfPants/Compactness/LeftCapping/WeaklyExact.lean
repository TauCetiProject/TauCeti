/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.Bubble

/-!
# Compactness of the input-exchange family capped at `0` in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. The pair-of-pants product is unital on the left because gluing
the negative plane of `H_0` into the input at `0` of the pair of pants gives a cylinder whose
counts compare with continuation maps. The comparison runs along the input-exchange family capped
at `0`: the perturbations `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`, `c ∈ [0, 1]`, at
a fixed neck length `L > 4`, on the capped domain `S₁ = ℂ ∖ {1}`, with structures `J_c`.

In general, smooth solutions `uₖ` for parameters in a compact window `C ⊆ [0, 1]`, of bounded
topological energy, have a subsequence converging in `C¹` off a finite set `Z ⊆ S₁` of bubbling
points, and every point of `Z` carries a bubble: a plane holomorphic for the structure frozen at
the limit parameter and the bubbling point, whose area lies between a positive quantum and the
mass lost there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`). In a
weakly exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off, not even at the point `0` where the plane is inserted. This file
draws the consequence, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_cappedExchange_ne_one_of_isWeaklyExact`). Along a
  subsequence the parameters converge to some `c₀ ∈ C`, and the solutions converge in `C¹` on
  compact subsets of the whole capped domain `S₁` to a `C¹` solution `v` for the limit datum, whose
  energy is at most the topological energy bound plus `B_0 + (B_0 + B_1 + B_∞)`.

The energy may still escape along the two ends, where Floer cylinders break off; that breaking is
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {L : ℝ} {e : M → F}

/-- **Compactness of the input-exchange family capped at `0` in a closed weakly exact manifold.**
Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, let `H_q` be
period-one `C³` Hamiltonians with `|H_q| ≤ B_q`, fix a neck length `L > 4`, and let `K_c` be the
perturbations of the input-exchange family capped at `0`, with structures `J_c(z, x)` under the
hypotheses of the bubble theorem
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one`: `C²` in the
charts of `M` on an open set `W ⊇ C × S₁` for a compact window `C ⊆ [0, 1]` and the capped domain
`S₁ = ℂ ∖ {1}`, tamed by `ω` and uniformly tame over compact subsets of `W` off the puncture `1`,
cylindrical on the input end and on the output end recentred at `c`, with every frozen structure
`J_c(z, ·)`, `c ∈ C`, `z ∈ S₁`, a smooth almost complex structure; and `e : M → F` is an injective
`C¹` map into a normed space, such as the Whitney embedding. Let `uₖ` be smooth solutions of
`(du - X_{K_{cₖ}})^{0,1} = 0` on `S₁` for `J_{cₖ}(z, u)` and parameters `cₖ ∈ C`, whose loops along
the input end at `1` and along the output end recentred at `cₖ` converge pointwise to loops `x₁ₖ`
and `x_∞ₖ`, with integrable area densities over `S = ℂ ∖ {0, 1}` and topological energy at most
`A`. Then no bubbling occurs: there are a subsequence `φ`, a limit `c₀ ∈ C` of the parameters
`c_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹` on `S₁`, and the solutions converge to `v` on `S₁`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₁` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for `K_{c₀}`, `J_{c₀}` on `S₁`, with integrable energy density and
  energy at most `A + (B_0 + (B_0 + B_1 + B_∞))`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_cappedExchange_ne_one_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 1} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, equivRealProdCLM.symm q.2 ≠ 1 → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, equivRealProdCLM.symm q.2 ≠ 1) → ∃ κ > 0,
      ∀ q ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hJ₀ : ∀ c ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 1 →
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ xinf : ℕ → ℝ → M} {A : ℝ} (hcC : ∀ k, c k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx₁ : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (one.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x₁ k t)))
    (hxinf : ∀ k (t : ℝ), Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (↑(c k) + inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xinf k t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        (∫ t in (0 : ℝ)..1, H one t (x₁ k t)) - (∫ t in (0 : ℝ)..1, H inf t (xinf k t)) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | equivRealProdCLM.symm z ≠ 1} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 1},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({z | equivRealProdCLM.symm z ≠ 1} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 1},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 1} ∧
        ∫ y in {z | equivRealProdCLM.symm z ≠ 1}, ω.floerEnergyDensity
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H L c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y ≤ A + (B zero + ∑ q, B q) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedExchange_ne_one hH hHs
      hB hL hW hC hC₀₁ hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hcC hu hfl hx₁ hxinf harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(c₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ c₀ hc₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (c₀, z) (hCW ⟨hc₀, hZS hz⟩) (hZS hz)) (hJ₀ c₀ hc₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, c₀, hc₀, hcφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
