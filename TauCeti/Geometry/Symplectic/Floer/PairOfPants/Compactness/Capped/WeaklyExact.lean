/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Bubble
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Pole
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of the capped comparison family in a closed weakly exact manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`.
Let `σ` be a two-form on a closed manifold `M`, compatible with a smooth almost complex structure
`J₀`, which is weakly exact: its integral over every sphere vanishes (`TauCeti.IsWeaklyExact`), as
for the symplectic form of a closed symplectically aspherical manifold.

In a general closed manifold, solutions `uₖ` of the family for parameters in a compact window
`C ⊆ [0, ∞)`, of bounded symplectic area, converge along a subsequence off finitely many bubbling
points, and every bubbling point carries a bubble: a plane holomorphic for a frozen smooth
structure tamed by `σ`, whose area lies between a positive quantum and the mass lost there. This is
so on the plane chart `ℝ × ℝ ≅ ℂ` (in the namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_univ`) and in the
chart `y ↦ y⁻¹` at the pole `∞`, where the data are standard and the bubbles are `J₀`-holomorphic
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv`). In
a weakly exact manifold a holomorphic plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so neither
chart has a bubbling point. This file draws the consequences, in the namespace
`TauCeti.SmoothTwoForm.Compatible`.

* **The plane chart**
  (`exists_tendstoLocallyUniformly_comp_subseq_cappedComparison_of_isWeaklyExact`). Along a
  subsequence the parameters converge to some `R₀ ∈ C`, and the solutions converge in `C¹` on
  compact subsets of the whole plane chart to a `C¹` solution `v` for `R₀`, with integrable energy
  density and energy at most `A + 2 (B₀ + B₁ + B_∞)`.
* **The pole `∞`**
  (`exists_pos_forall_tendstoLocallyUniformlyOn_cappedComparison_update_inv_of_isWeaklyExact`).
  There is a disc `‖y‖ < ρ` of the chart at `∞` on which the expressions `wₖ(y) = uₖ(y⁻¹)`,
  filled at `0` with the limits of the `uₖ` at `∞`, are `J₀`-holomorphic, and on every open subset
  `Ω` of that disc they converge along a subsequence in `C¹` to a `J₀`-holomorphic map, with area
  over `Ω` at most `A + 2 (B₀ + B₁ + B_∞)`. The pole `∞` itself is not a bubbling point.
* **The whole three-pole sphere**
  (`exists_pos_forall_tendstoLocallyUniformly_cappedComparison_sphere_of_isWeaklyExact`).
  One subsequence does both: the solutions converge in `C¹` on the plane chart to `v`, and their
  expressions in the chart at `∞` converge in `C¹` on the disc `‖y‖ < ρ` to a `J₀`-holomorphic
  map `v'` that is `v` read in that chart off the pole. So `v` has the limit `v'(0)` at `∞`, the
  values of the solutions at `∞` converge to it, and the limit is a solution on the whole sphere.

At every parameter `R` the domain of the family is a closed sphere, with no cylindrical ends, so
over a compact window of parameters no Floer cylinder breaks off, and in a weakly exact manifold no
sphere bubbles off: every sequence of solutions over a compact window, of bounded area, has a
subsequence converging in `C¹` on the whole sphere to a solution. The long-neck end `R → ∞`, where
Floer cylinders break off along the three necks, is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.5
  (removal of singularities) and Section 4.6 (bubbling off at the points where energy
  concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_inv_involutive tendsto_realChart_inv_cocompact)

namespace TauCeti.SmoothTwoForm.Compatible

open _root_.Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Compactness of the capped comparison family on the plane chart, in a closed weakly exact
manifold.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀` and weakly exact, let the end structures `J q t` be tamed by `σ`, of period one in
`t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`.
Take the data `K_R` and the structures `J_R` of the capped comparison family, an injective `C¹`
map `e : M → F` into a normed space, such as the Whitney embedding, and a compact window
`C ⊆ [0, ∞)` of parameters. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the
three-pole sphere into `M` solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the
structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable symplectic area density and area
`∫ uₖ^* σ ≤ A`. Then no bubbling occurs: there are a subsequence `φ`, a limit `R₀ ∈ C` of the
parameters `R_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹`, and the solutions converge to `v` on the whole plane chart, locally uniformly after
  applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{R₀}})^{0,1} = 0` for `J_{R₀}(z, v)`, with integrable
  energy density and energy at most `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem exists_tendstoLocallyUniformly_comp_subseq_cappedComparison_of_isWeaklyExact
    (h₀ : σ.Compatible J₀) (hW : IsWeaklyExact σ.val)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A : ℝ} (hRC : ∀ k, R k ∈ C)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (σ.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
    (harea : ∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        Integrable (σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) v) ∧
        ∫ y, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
          v y ≤ A + 2 * ∑ q, B q := by
  have hω := h₀.isNondegenerate
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_univ h₀ J hJ
      hJp hJs hH hHs hB he he_inj hC hC₀
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, m, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hRC hu hfl hA harea
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(R₀, z) > 0` and at
  -- most the mass lost at `z`, holomorphic for the smooth structure `J_{R₀}(z, ·)` tamed by `σ`;
  -- but a bubble of finite area has area zero in a weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW
      (fun x ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ x)
      ⟨_, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩
      (hw.of_le (by simp)) hwhol (hwm.trans_lt ENNReal.ofReal_lt_top).ne,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκw
    exact (hκ (R₀, z)).not_ge hκw
  subst hZ
  simp only [Finset.coe_empty, compl_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
    univ_inter, contMDiffOn_univ, tendstoLocallyUniformlyOn_univ, integrableOn_univ,
    Measure.restrict_univ, Finset.sum_empty, add_zero] at hv hconv hpt hdconv hvfl hint_v hvE
  exact ⟨φ, hφ, R₀, hR₀, hRφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

/-- **Compactness of the capped comparison family at the pole `∞`, in a closed weakly exact
manifold.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost complex
structure `J₀` and weakly exact, let the end structures `J q t` be tamed by `σ`, and let `H_q` be
period-one `C¹` Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of
the capped comparison family, an injective `C¹` map `e : M → F` into a normed space, and a compact
window `C ⊆ [0, ∞)` of parameters. There is a radius `ρ > 0` with the following property. Let `uₖ`
be `C¹` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer
equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable
symplectic area density and area `∫ uₖ^* σ ≤ A`. Then each `uₖ` has a limit `qₖ` at the pole `∞`,
and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`, filled with `qₖ` at `0`, is smooth and
`J₀`-holomorphic on the disc `‖y‖ < ρ`. For every open set `Ω` of that disc no bubbling occurs:
there are a subsequence `φ` and a map `v` such that, along `φ`, the `wₖ` converge to `v` on `Ω`,
locally uniformly after applying `e`, pointwise in `M`, and in `C¹` in every chart of `M`, and `v`
is `C¹` and `J₀`-holomorphic on `Ω`, with integrable area density there and area over `Ω` at most
`A + 2 (B₀ + B₁ + B_∞)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_cappedComparison_update_inv_of_isWeaklyExact
    (h₀ : σ.Compatible J₀) (hW : IsWeaklyExact σ.val)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
        ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v Ω ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop Ω ∧
          (∀ y ∈ Ω, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) Ω ∧
          ∫ y in Ω, (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ) ≤ A + 2 * ∑ q, B q := by
  have hω := h₀.isNondegenerate
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨ρ, hρ, _, -, κ, hκ, hpole⟩ :=
    exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv h₀ J
      hJ hH hHs hB he he_inj hC hC₀
  refine ⟨ρ, hρ, fun Ω R u A hΩ hΩρ hRC hu hfl hA harea ↦ ?_⟩
  obtain ⟨q, w, hq, hw, hws, hwhol, φ, Z, v, m, hφ, -, -, hv, hconv, hpt, hdconv, hvhol, hint_v,
    -, -, hvE, hbub⟩ := hpole hΩ hΩρ hRC hu hfl hA harea
  -- A bubbling point `z` would carry a `J₀`-holomorphic bubble of area at least the quantum
  -- `κ z > 0` and at most the mass lost at `z`; but a bubble of finite area has area zero in a
  -- weakly exact manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, b, -, -, -, -, -, hb, hbhol, hκb, hbm⟩ := hbub z hz
    rw [hω.lintegral_eval₂_eq_zero_of_isWeaklyExact hW (fun x ↦ (h₀.compatibleAt x).tames)
      ⟨J₀, fun x v ↦ J₀.almostComplexStructureAt_apply x v⟩ (hb.of_le (by simp)) hbhol
      (hbm.trans_lt ENNReal.ofReal_lt_top).ne, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hκb
    exact (hκ z).not_ge hκb
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty,
    add_zero] at hv hconv hpt hdconv hvhol hint_v hvE
  exact ⟨q, w, hq, hw, hws, hwhol, φ, v, hφ, hv, hconv, hpt, hdconv, hvhol, hint_v, hvE⟩

/-- **Compactness of the capped comparison family on the whole three-pole sphere, in a closed
weakly exact manifold.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth
almost complex structure `J₀` and weakly exact, let the end structures `J q t` be tamed by `σ`, of
period one in `t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³` Hamiltonians with
`|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped comparison family, an
injective `C¹` map `e : M → F` into a normed space, such as the Whitney embedding, and a compact
window `C ⊆ [0, ∞)` of parameters. There is a radius `ρ > 0`, bounding a disc `D` about the pole
`∞` in the chart `y ↦ y⁻¹`, with the following property. Let `uₖ` be smooth maps of the plane chart
`ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable
symplectic area density and area `∫ uₖ^* σ ≤ A`. Then there are a subsequence `φ`, a limit
`R₀ ∈ C` of the parameters `R_{φ n}` and maps `v` and `v'` such that, along `φ`,

* on the plane chart, the conclusions of
  `exists_tendstoLocallyUniformly_comp_subseq_cappedComparison_of_isWeaklyExact` hold for `v`: it
  is a `C¹` solution for `R₀` with energy at most `A + 2 (B₀ + B₁ + B_∞)`, and the solutions
  converge to it in `C¹` on compact subsets;
* each `u_{φ n}` has a limit `qₙ` at `∞`, and the `qₙ` converge to `v'(0)`;
* `v' : D → M` is `v` read in the chart at `∞` off the pole, `v'(y) = v(y⁻¹)` for `y ≠ 0`, and `v`
  has the limit `v'(0)` at `∞`;
* `v'` is `C¹` and `J₀`-holomorphic on `D`, and the expressions `y ↦ u_{φ n}(y⁻¹)` of the solutions
  in the chart at `∞`, filled with `qₙ` at `0`, converge to `v'` on `D`, locally uniformly after
  applying `e` and in `C¹` in every chart of `M`.

So the limit is a solution on the whole sphere, the solutions converge to it in `C¹` in both
charts of the sphere, and the pole `∞` is not a bubbling point. -/
theorem exists_pos_forall_tendstoLocallyUniformly_cappedComparison_sphere_of_isWeaklyExact
    (h₀ : σ.Compatible J₀) (hW : IsWeaklyExact σ.val)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ v : ℝ × ℝ → M,
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v ∧
          TendstoLocallyUniformly (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop ∧
          (∀ z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedComparisonAlmostComplex J hJ R₀
              (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv
              (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
          Integrable (σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v) ∧
          ∫ y, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y ≤ A + 2 * ∑ q, B q ∧
          ∃ (q : ℕ → M) (v' : ℝ × ℝ → M),
            (∀ n, Tendsto (u (φ n)) (cocompact (ℝ × ℝ)) (𝓝 (q n))) ∧
            Tendsto q atTop (𝓝 (v' 0)) ∧
            Tendsto v (cocompact (ℝ × ℝ)) (𝓝 (v' 0)) ∧
            (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ, y ≠ 0 →
              v' y = v (realChart (fun ζ ↦ ζ⁻¹) y)) ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (equivRealProdCLM.symm ⁻¹' ball 0 ρ) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ update (fun y ↦ u (φ n) (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q n))
              (e ∘ v') atTop (equivRealProdCLM.symm ⁻¹' ball 0 ρ) ∧
            (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
                update (fun y ↦ u (φ n) (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q n)))
              (fderiv ℝ (extChartAt I α ∘ v')) atTop
              (equivRealProdCLM.symm ⁻¹' ball 0 ρ ∩ v' ⁻¹' (extChartAt I α).source)) ∧
            (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                (J₀.almostComplexStructureAt (v' y))
                (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y).toLinearMap) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨ρ, hρ, hpole⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_cappedComparison_update_inv_of_isWeaklyExact
      h₀ hW J hJ hH (fun q ↦ (hHs q).of_le (by norm_num)) hB he he_inj hC hC₀
  refine ⟨ρ, hρ, fun R u A hRC hu hfl hA harea ↦ ?_⟩
  -- The plane chart: a first subsequence `φ` converging to `v` on the whole plane chart.
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩ :=
    exists_tendstoLocallyUniformly_comp_subseq_cappedComparison_of_isWeaklyExact h₀ hW J hJ hJp
      hJs hH hHs hB he he_inj hC hC₀ hRC hu hfl hA harea
  -- The pole: a further subsequence `ψ` along which the expressions at `∞` converge on the disc.
  set D : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' ball 0 ρ
  have hDo : IsOpen D := isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hD0 : (0 : ℝ × ℝ) ∈ D := by simp [D, hρ]
  obtain ⟨q, w, hq, hw, -, -, ψ, v', hψ, hv', hconv', hpt', hdconv', hvhol', -, -⟩ :=
    hpole hDo subset_rfl (fun k ↦ hRC (φ k)) (fun k ↦ (hu (φ k)).of_le (by simp))
      (fun k ↦ hfl (φ k)) (fun k ↦ hA (φ k)) (fun k ↦ harea (φ k))
  obtain rfl : w = _ := funext hw
  -- Off the pole the two limits read the same points: `v' y = v (y⁻¹)`.
  have hvv' (y : ℝ × ℝ) (hy : y ∈ D) (hy0 : y ≠ 0) : v' y = v (realChart (fun ζ ↦ ζ⁻¹) y) :=
    tendsto_nhds_unique (hpt' y hy)
      (((hpt _).comp hψ.tendsto_atTop).congr fun n ↦ by simp [update_of_ne hy0])
  -- So `v` has the limit `v' 0` at `∞`: the inversion carries a neighbourhood of `∞` into the
  -- punctured disc, on which `v` is `v'` read through the inversion.
  have hv'0 : ContinuousAt v' 0 := hv'.continuousOn.continuousAt (hDo.mem_nhds hD0)
  have hev : ∀ᶠ z in cocompact (ℝ × ℝ), v' (realChart (fun ζ ↦ ζ⁻¹) z) = v z := by
    filter_upwards [tendsto_realChart_inv_cocompact (sdiff_mem_nhdsWithin_compl
      (hDo.mem_nhds hD0) {0})] with z hz
    rw [hvv' _ hz.1 (by simpa using hz.2), realChart_inv_involutive z]
  refine ⟨φ ∘ ψ, hφ.comp hψ, R₀, hR₀, hRφ.comp hψ.tendsto_atTop, v, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun z ↦ (hpt z).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hvE, fun n ↦ q (ψ n), v',
    fun n ↦ hq (ψ n), (hpt' 0 hD0).congr fun n ↦ by simp,
    (hv'0.tendsto.comp (tendsto_realChart_inv_cocompact.mono_right nhdsWithin_le_nhds)).congr'
      hev, hvv', hv', hconv', hdconv', hvhol'⟩

end TauCeti.SmoothTwoForm.Compatible
