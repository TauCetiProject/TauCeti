/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Bubble
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Compactness of the input-exchange family in a closed weakly exact manifold

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family of Floer data on `S = ℂ ∖ {0, 1}`: the
perturbations `K_c = TauCeti.Floer.exchangePerturbation H c`, `c ∈ [0, 1]`, whose output end is
the end at `∞` recentred at `c`, with structures `J_c`. Let `ω` be a nondegenerate two-form on a
closed manifold `M` that is weakly exact, its integral over every sphere vanishing
(`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed symplectically aspherical
manifold.

In general, smooth solutions `uₖ` for parameters `cₖ` in a compact window `C ⊆ [0, 1]`, of bounded
topological energy, have a subsequence converging in `C¹` off a finite set `Z` of bubbling points,
and every point of `Z` carries a bubble: a plane holomorphic for the structure frozen at the limit
parameter and the bubbling point, whose area lies between a positive quantum and the mass lost
there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_exchange`). In a weakly exact
manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_exchange_of_isWeaklyExact`). Along a subsequence
  the parameters converge to some `c₀ ∈ C`, and the solutions converge in `C¹` on compact subsets
  of the whole pair of pants to a `C¹` solution `v` for the limit datum `K_{c₀}`, `J_{c₀}`, whose
  energy is at most the topological energy bound plus the bounds of the end Hamiltonians.

The energy may still escape along the three ends, where Floer cylinders break off; that breaking
is not treated here. The same statement for the pair-of-pants families with fixed or recentred
ends is `exists_tendstoLocallyUniformlyOn_comp_subseq_of_recentered_of_isWeaklyExact`, in the same
namespace.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Compactness of the input-exchange family in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`, and let `K_c` be the perturbations of the input-exchange family,
with structures `J_c(z, x)` under the hypotheses of the compactness theorem with bubbles
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_exchange`): `C²` in the charts of
`M` on an open set `W ⊇ C × S` for a compact window `C ⊆ [0, 1]`, tamed by `ω` at the points of `W`
lying over `S` (uniform tameness over compact subsets follows, `M` being compact), beyond `T₀`
independent of `c` in the end coordinates of each input end and of the output end recentred at `c`,
with every frozen structure `J_c(z, ·)`, `c ∈ C`, `z ∈ S`, a smooth almost complex structure; and
`e : M → F` is an injective `C¹` map into a normed space, such as the Whitney embedding. Let `uₖ` be
smooth solutions of
`(du - X_{K_{cₖ}})^{0,1} = 0` on `S` for `J_{cₖ}(z, u)` and parameters `cₖ ∈ C`, whose input loops
and recentred output loops converge pointwise to loops `xₖ q`, whose symplectic area densities are
integrable over `S`, and whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at
most `A`. Then no bubbling occurs: there are a subsequence `φ`, a limit parameter `c₀ ∈ C` of the
`c_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹` on `S`, and the solutions converge to `v` on `S`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for `K_{c₀}`, `J_{c₀}` on `S`, with integrable energy density and
  energy at most `A + B₀ + B₁ + B_∞`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_exchange_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₀₁ : C ⊆ Icc 0 1) (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J c z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ c ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J c (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ c ∈ C, ∀ s t x, T₀ ≤ s → J c (endChart .inf (-s, t) + (c, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {c : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ} (hcC : ∀ k, c k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (hxinf : ∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
        (𝓝 (x k Puncture.inf t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c₀ ∈ C, Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I) v)
          thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c₀ (equivRealProdCLM.symm z) x Complex.I)
            v y ≤ A + ∑ q, B q := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Uniform tameness over compact subsets of `W` follows from tameness, `M` being compact.
  have hJc (D : Set (ℝ × (ℝ × ℝ))) (hD : IsCompact D) (hDW : D ⊆ W)
      (hDS : ∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) : ∃ κ > 0, ∀ q ∈ D, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v) := by
    obtain ⟨κ, hκ, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := uncurry J) hD
      isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDW subset_rfl))
      (fun q hq x _ ↦ hJt q (hDW hq) (hDS q hq) x) he
    exact ⟨κ, hκ, fun q hq x ↦ h q hq x (mem_univ x)⟩
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_exchange hH hHs hB hW hC
      hC₀₁ hCW hJ hJt hJc hJ₀ hJe hJe' he he_inj
  obtain ⟨φ, hφ, c₀, hc₀, hcφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hcC hu hfl hx hxinf harea htop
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
