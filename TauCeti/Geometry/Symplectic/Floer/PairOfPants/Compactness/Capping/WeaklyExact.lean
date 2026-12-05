/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Bubble

/-!
# Compactness of the capping family in a closed weakly exact manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its integral over
every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a closed
symplectically aspherical manifold. The pair-of-pants product is unital on the right because
gluing the negative plane of `H_1` into the input at `1` of the pair of pants `S = ℂ ∖ {0, 1}` gives
a cylinder whose counts compare with continuation maps. The comparison runs along the capping
family: the perturbations `K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_1) H 1 L`, for
neck lengths `L > 4`, on the capped plane `S₀ = ℂ ∖ {0}`, with structures `J_L`.

In general, smooth solutions `uₖ` for neck lengths in a compact window `C ⊆ (4, ∞)`, of bounded
change of capped action, have a subsequence converging in `C¹` on `S₀` off a finite set `Z` of
bubbling points, and every point of `Z` carries a bubble: a plane holomorphic for the structure
frozen at the limit neck length and the bubbling point, whose area lies between a positive quantum
and the mass lost there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`). In a weakly
exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off, not even at the point `1` where the plane is inserted. This file
draws the consequence, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_capping_ne_zero_of_isWeaklyExact`). Along a
  subsequence the neck lengths converge to some `L₀ ∈ C`, and the solutions converge in `C¹` on
  compact subsets of the whole capped plane `S₀` to a `C¹` solution `v` for `L₀`, whose energy is
  at most the bound on the change of capped action plus `Bb 1 + ∑ r, Bb r`.

The energy may still escape along the two ends, where Floer cylinders break off, and the neck
length may go to infinity; neither the breaking nor the long-neck limit is treated here.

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
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Compactness of the capping family in a closed weakly exact manifold.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` that is weakly exact, let `Hb` be period-one `C³`
Hamiltonians with `|Hb r| ≤ Bb r`, and let `K_L` be the datum obtained by plumbing the negative
plane with Hamiltonian `Hb 1` into the input end at `1` of the pair of pants with Hamiltonians
`Hb`, along a neck of length `L`. Let `J_L(z, x)` be structures under the hypotheses of the bubble
theorem `exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero`: `C²` in
the charts of `M` on an open set `W ⊇ C × S₀` for a compact window `C ⊆ (4, ∞)` of neck lengths and
the capped plane `S₀ = ℂ ∖ {0}`, on `W` smooth almost complex structures tamed by `ω` and uniformly
tame over compact subsets, and beyond `T₀` structures `J_q(t, x)` independent of `L ∈ C` in the end
coordinates of each end `q` of `S = ℂ ∖ {0, 1}`; and `e : M → F` is an injective `C¹` map into a
normed space, such as the Whitney embedding. Let `uₖ` be smooth solutions of
`(du - X_{K_{Lₖ}})^{0,1} = 0` on `S₀` for `J_{Lₖ}(z, u)` and neck lengths `Lₖ ∈ C`, whose loops in
the coordinates `(s, t)` of the end at `0` converge pointwise to `x₀ₖ` as `s → ∞` and to `x_infₖ`
as `s → -∞`, with area density in these coordinates integrable over the strip `ℝ × [0, 1]` and
change of capped action `∫ (uₖ ∘ φ_0)^*ω + ∫₀¹ Hb 0 (t, x₀ₖ(t)) dt - ∫₀¹ Hb ∞ (t, x_infₖ(t)) dt` at
most `A`. Then no bubbling occurs: there are a subsequence `φ`, a limit `L₀ ∈ C` of the neck
lengths `L_{φ n}` and a map `v` such that, along `φ`,

* `v` is `C¹` on `S₀`, and the solutions converge to `v` on `S₀`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S₀` at which `v` lies in the source of the chart at `α`;
* `v` solves `(dv - X_{K_{L₀}})^{0,1} = 0` on `S₀` for `J_{L₀}(z, v)`, with integrable energy
  density and energy at most `A + Bb 1 + ∑ r, Bb r`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_capping_ne_zero_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × (ℝ × ℝ))} {C : Set ℝ} (hW : IsOpen W) (hC : IsCompact C)
    (hC₄ : C ⊆ Ioi 4) (hCW : C ×ˢ {z | equivRealProdCLM.symm z ≠ 0} ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ κ > 0, ∀ q ∈ D, ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ L ∈ C, ∀ q s t x, T₀ ≤ s → J L (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {x₀ x_inf : ℕ → ℝ → M} {A : ℝ} (hLC : ∀ k, L k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t)))
    (hx_inf : ∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t)))
    (hAr : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
      (univ ×ˢ Icc 0 1))
    (hA : ∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
      (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L₀ ∈ C, Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧
      ∃ v : ℝ × ℝ → M,
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {z | equivRealProdCLM.symm z ≠ 0} ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        (∀ z ∈ {z | equivRealProdCLM.symm z ≠ 0},
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({z | equivRealProdCLM.symm z ≠ 0} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {z | equivRealProdCLM.symm z ≠ 0},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J L₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
                (equivRealProdCLM.symm z) x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v)
          {z | equivRealProdCLM.symm z ≠ 0} ∧
        ∫ y in {z | equivRealProdCLM.symm z ≠ 0}, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L₀
            (equivRealProdCLM.symm z) x Complex.I) v y ≤ A + Bb one + ∑ r, Bb r := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_ne_zero hHb hHbs hBb
      hW hC hC₄ hCW hJ hJt hJ₀ hJc hJe he he_inj
  obtain ⟨φ, hφ, L₀, hL₀, hLφ, Z, v, m, hZS, -, hv, hconv, hpt, hdconv, hvfl, hint_v, -, -, hvE,
    hbub⟩ := hcomp hLC hu hfl hx₀ hx_inf hAr hA
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(L₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ L₀ hL₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (L₀, z) (hCW ⟨hL₀, hZS hz⟩)) (hJ₀ (L₀, z) (hCW ⟨hL₀, hZS hz⟩)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, L₀, hL₀, hLφ, v, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
