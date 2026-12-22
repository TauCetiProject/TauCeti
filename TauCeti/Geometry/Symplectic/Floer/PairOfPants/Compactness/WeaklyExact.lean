/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble
import TauCeti.Geometry.Symplectic.Floer.Rescaling.WeaklyExact

/-!
# Compactness of families of Floer pairs of pants in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. Let `K_p` and `J_p(z, x)` be Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`, read in real coordinates, depending on a parameter `p` in a compact window `C`,
cylindrical on the three ends, the output end being recentred at a point `a(p)`, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble`. These are the data of the
pair-of-pants product and of the families behind its identities.

In general, smooth solutions `uₖ` of `(du - X_{K_{pₖ}})^{0,1} = 0` with Floer energy at most `E`
have a subsequence converging in `C¹` off a finite set `Z` of bubbling points, and every point of
`Z` carries a bubble: a plane holomorphic for the structure frozen at the limit parameter and the
bubbling point, whose area lies between a positive quantum and the mass lost there (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`). In a
weakly exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_of_recentered_of_isWeaklyExact`, and its case of
  data cylindrical in the fixed end charts,
  `exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact`). Along a
  subsequence the parameters converge to some `p₀ ∈ C`, the energy densities are bounded on
  compact subsets of `S`, and the solutions converge in `C¹` on compact subsets of the whole pair of
  pants to a `C¹` Floer pair of pants `v` of the limit data `K_{p₀}`, `J_{p₀}`, with energy at most
  `E`.

* **No energy concentration** (`eq_empty_of_concentration_of_isWeaklyExact`). Along smooth
  solutions of the Floer equation of the pair-of-pants perturbation on open sets exhausting `S`,
  with bounded energy over them, energy concentrates at no point of `S`: on a small disc about the
  point, eventually inside the open sets, concentration would produce a bubble of positive area,
  which `not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`, in
  `TauCeti.Geometry.Symplectic.Floer.Rescaling.WeaklyExact`, rules out.

The energy may still escape along the three ends, where Floer cylinders break off; that breaking
is not treated here. The same statement for Floer cylinders is, in the same namespace,
`exists_tendstoLocallyUniformly_comp_subseq_cylindrical_of_isWeaklyExact`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Compactness of families of Floer pairs of pants in a closed weakly exact manifold.** Let `ω`
be a nondegenerate two-form on a closed manifold `M` that is weakly exact, and let `K_p`,
`J_p(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real coordinates, under
the hypotheses of the compactness theorem with bubbles
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered`): `C²` in
the charts of `M` on an open set `W ⊇ C × S` for a compact window `C` of parameters, tamed by `ω`
on `W`, uniformly tame and with bounded Hamiltonian vector fields over compact subsets of `W`,
cylindrical on the input ends and, recentred at `a(p)`, on the output end, with every frozen
structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, a smooth almost complex structure; and `e : M → F` is an
injective `C¹` map into a normed space, such as the Whitney embedding. Let `uₖ` be smooth solutions
of `(du - X_{K_{pₖ}})^{0,1} = 0` on `S` for `J_{pₖ}(z, u)` and parameters `pₖ ∈ C`, with integrable
energy density and Floer energy at most `E` over `S`. Then no bubbling occurs: there are a
subsequence `φ`, a limit parameter `p₀ ∈ C` of the `p_{φ n}` and a map `v` such that, along `φ`,

* the energy densities are uniformly bounded on every compact subset of `S`;
* `v` is `C¹` on `S`, and the solutions converge to `v` on `S`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for `K_{p₀}`, `J_{p₀}` on `S`, with integrable energy density and
  energy at most `E`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_of_recentered_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {a : P → ℝ} (ha : ContinuousOn a C)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH' : ∀ p ∈ C, ∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
      K p (w + a p) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q, q ≠ .inf → ∀ s t x, T₀ ≤ s →
      J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t) + (a p, 0)) x = Jq .inf t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {E : ℝ} (hpC : ∀ k, p k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal)
    (hE : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      ∃ v : ℝ × ℝ → M,
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y ≤ E := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_recentered hW hC hCW
      hJ hXs hXt hJt hJ₀ hJc hB ha hKH hKH' hH hHs hJe hJe' he he_inj
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZS, -, -, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -,
    hvE, hbub⟩ := hcomp hpC hu hfl hint hE
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(p₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ p₀ hp₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (p₀, z) (hCW ⟨hp₀, hZS hz⟩)) (hJ₀ p₀ hp₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hbd hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, p₀, hp₀, hpφ, v, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

/-- **Compactness of families of Floer pairs of pants cylindrical in the fixed end charts, in a
closed weakly exact manifold.** The case of an output end that is not recentred (`a = 0`) of
`exists_tendstoLocallyUniformlyOn_comp_subseq_of_recentered_of_isWeaklyExact`: for families
cylindrical on all three ends in the fixed end charts, with end data independent of the parameter,
such as the continuation family with bounded neck positions or data that do not depend on the
parameter at all, smooth solutions for parameters in the compact window `C` with Floer energy at
most `E` converge, along a subsequence with converging parameters `p_{φ n} → p₀ ∈ C`, in `C¹` on
compact subsets of the whole pair of pants to a Floer pair of pants of the limit datum, with energy
at most `E`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {E : ℝ} (hpC : ∀ k, p k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal)
    (hE : ∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      ∃ v : ℝ × ℝ → M,
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y ≤ E :=
  hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_recentered_of_isWeaklyExact hωW hW hC hCW hJ
    hXs hXt hJt hJ₀ hJc hB (a := fun _ ↦ 0) continuousOn_const (fun p hp q _ ↦ hKH p hp q)
    (fun p hp ↦ Puncture.eq_smul_endAngularForm_inf_add_zero (hKH p hp .inf)) hH hHs
    (fun p hp q _ ↦ hJe p hp q) (fun p hp ↦ Puncture.eq_of_endChart_inf_add_zero (hJe p hp .inf)) he
    he_inj hpC hu hfl hint hE

/-! ### No energy concentration -/

/-- A set `Z` of points of the pair of pants `S` at each of which energy concentrates, along smooth
Floer solutions `wₙ` of the pair-of-pants perturbation of `H` on open sets `Uₙ ⊆ S` exhausting
`S`, with energy at most `E₀` over `Uₙ`, is empty in a closed weakly exact manifold: on a small disc
about a point of `Z`, which lies in `Uₙ` for all large `n`, energy concentration is ruled out by
`not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact`. -/
theorem eq_empty_of_concentration_of_isWeaklyExact (hω : ω.IsNondegenerate)
    (hωW : IsWeaklyExact ω.val) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {U : ℕ → Set (ℝ × ℝ)} {w : ℕ → ℝ × ℝ → M} {E₀ : ℝ≥0}
    (hU : ∀ n, IsOpen (U n)) (hUS : ∀ n, U n ⊆ thricePuncturedSphereReal)
    (hUC : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ n in atTop, C ⊆ U n)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (U n))
    (hfl : ∀ n, ∀ y ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n)) (U n))
    (hE : ∀ n, ∫ y in U n, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y ≤ E₀)
    {Z : Set (ℝ × ℝ)} (hZS : Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U n,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) :
    Z = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨δ, hδ, hzconc⟩ := hconc z hz
  -- A closed disc about `z` lies in `S`, and in `Uₙ` for all `n ≥ N`.
  obtain ⟨ρ, hρ, hρS⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_thricePuncturedSphereReal.mem_nhds (hZS hz))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hUC _ (isCompact_closedBall z ρ) hρS)
  have hballS : ball z ρ ⊆ thricePuncturedSphereReal := ball_subset_closedBall.trans hρS
  have hballU (n : ℕ) : ball z ρ ⊆ U (n + N) :=
    ball_subset_closedBall.trans (hN _ (Nat.le_add_left N n))
  have hsub (α : M) : ball z ρ ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target :=
    prod_mono hballS subset_rfl
  have hX (r : ℂ) (α : M) := ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation
    hH hHs r α).of_le one_le_two).mono (hsub α)
  -- The energy of `wₙ` over `Uₙ` is at most `E₀`.
  have hEn (n : ℕ) : ∫⁻ y in U n, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) ≤
        E₀ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) ((ae_restrict_iff' (hU n).measurableSet).2
      (Eventually.of_forall fun y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hUS n hy) _)
        (hfl n y hy))), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hE n)
  -- On that disc the solutions `w_{n + N}` see energy concentrating at `z`.
  refine hω.not_forall_eventually_le_setIntegral_ball_inter_of_isWeaklyExact hωW isOpen_ball
    (fun α ↦ ((hJ α).of_le one_le_two).mono (hsub α)) (hX 1) (hX Complex.I)
    (fun y hy ↦ hJt y (hballS hy)) (fun y hy ↦ hJ₀ y (hballS hy))
    (fun D hD hDb ↦ hJc D hD (hDb.trans hballS)) (fun D hD hDb ↦ hB D hD (hDb.trans hballS)) he
    he_inj (u := fun n ↦ w (n + N)) (E₀ := E₀) (fun n ↦ (hw _).mono (hballU n))
    (fun n y hy ↦ hfl _ y (hballU n hy)) (fun n ↦ (lintegral_mono_set (hballU n)).trans (hEn _))
    (mem_ball_self hρ) hδ
    fun r hr ↦ ?_
  have hball (n : ℕ) : ball z (min r ρ) ∩ U (n + N) = ball z r ∩ ball z ρ :=
    (inter_eq_left.2 ((ball_subset_ball (min_le_right r ρ)).trans (hballU n))).trans
      (ext fun _ ↦ mem_ball.trans lt_min_iff)
  filter_upwards [(tendsto_add_atTop_nat N).eventually (hzconc _ (lt_min hr hρ))] with n hn
  rwa [hball n] at hn

end TauCeti.SmoothTwoForm.IsNondegenerate
