/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Fatou

/-!
# Floer solutions with locally bounded energy densities converge in `C¹`

Let `ω` be a nondegenerate two-form on a boundaryless manifold `M`, let `Q ⊆ M` be compact, and let
`uₙ` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on an open set `U ⊆ ℝ × ℝ`,
with values in `Q`, for one perturbation `K = K_s ds + K_t dt` and one family of almost complex
structures `J(z, x)` tamed by `ω`. If the Floer energy densities of the `uₙ` are uniformly bounded
on every compact subset of `U`, a subsequence converges in `C¹` on compact subsets of `U` to a
solution, and no energy is created in the limit. This is
`exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. The same holds for solutions of the equations of
a family of data along a convergent sequence of parameters, with the limit solving the equation of
the limit parameter (the same name, followed by `_parametric`); the theorem for one datum is its
case of a one-point parameter space.

It combines the convergence through a map `e : M → F` into a normed space
(`TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity`), the `C¹` regularity of the limit
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling`) and Fatou's lemma. The set `U` need not
lie in a compact window, and the constants that compare the data with `e` are found on each compact
subset of `U` separately. The bound on the energy densities is what excludes bubbling. For an exact
form it holds automatically (`exists_tendstoLocallyUniformlyOn_comp_subseq_of_mextDeriv_eq`, in the
same namespace, in `TauCeti.Geometry.Symplectic.Floer.Compactness.Exact`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {U : Set (ℝ × ℝ)}

namespace IsNondegenerate

/-- **Compactness of Floer solutions with locally bounded energy densities, over converging
parameters.** Let `ω` be a nondegenerate two-form on `M` and let `Q ⊆ M` be compact. Let the
perturbations `K_p = K_{s,p} ds + K_{t,p} dt` and the almost complex structures `J_p(z, x)`, tamed
by `ω`, depend on a parameter `p` in a finite-dimensional space, and let their Hamiltonian vector
fields and the structures be `C¹` jointly in `(p, z)` and the chart coordinate, in the charts of
`M` at the points of `Q`, for `(p, z)` in an open set `W`. Let `C` be a compact set of parameters
and `U ⊆ ℝ × ℝ` an open set with `C × U ⊆ W`. Let `e : M → F` be a `C¹` map into a normed space,
injective on `Q`.

Let `pₙ → p₀` be parameters in `C`, and let `uₙ` be smooth solutions on `U`, with values in `Q`, of
the Floer equation for the data of `pₙ`, whose Floer energy densities are uniformly bounded on every
compact subset of `U`. Then there are a subsequence `φ` and a map `v` such that

* `v` is `C¹` on `U` with values in `Q`, and along `φ` the solutions converge to `v` on `U`, locally
  uniformly after applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `x ∈ Q`, the derivatives of the coordinate expressions
  `extChartAt I x ∘ u_{φ n}` converge to the derivative of `extChartAt I x ∘ v` locally uniformly
  on the open set of points of `U` at which `v` lies in the source of the chart at `x`;
* `v` solves the Floer equation on `U` for the data of `p₀`;
* no energy is created: if the `uₙ` have integrable Floer energy density on a measurable set
  `S ⊆ U`, such as a strip, and Floer energy over it at most `E₀`, so does `v`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le_parametric
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {Ksp Ktp : P → ℝ × ℝ → M → ℝ}
    {Jp : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hω : ω.IsNondegenerate) (hQ : IsCompact Q) (hW : IsOpen W)
    (hU : IsOpen U) {C : Set P} (hC : IsCompact C) (hCW : C ×ˢ U ⊆ W)
    (hJ : ∀ x ∈ Q, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry Jp))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ Q, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ksp))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ Q, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ktp))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (Jp q.1 q.2 x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {p : ℕ → P} {p₀ : P} (hp : ∀ n, p n ∈ C)
    (hp₀ : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U) (huQ : ∀ n, MapsTo (u n) U Q)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jp (p n) y (u n y)) (ω.perturbedMFDeriv (Ksp (p n)) (Ktp (p n)) (u n) y).toLinearMap)
    (hbd : ∀ D, IsCompact D → D ⊆ U →
      ∃ A, ∀ n, ∀ z ∈ D, ω.floerEnergyDensity (Ksp (p n)) (Ktp (p n)) (u n) z ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      MapsTo v U Q ∧ TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop U ∧
      (∀ z ∈ U, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ u (φ n)))
        (fderiv ℝ (extChartAt I x ∘ v)) atTop (U ∩ v ⁻¹' (extChartAt I x).source)) ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp p₀ y (v y))
        (ω.perturbedMFDeriv (Ksp p₀) (Ktp p₀) v y).toLinearMap) ∧
      ∀ ⦃S : Set (ℝ × ℝ)⦄ ⦃E₀ : ℝ⦄, MeasurableSet S → S ⊆ U →
        (∀ n, IntegrableOn (ω.floerEnergyDensity (Ksp (p n)) (Ktp (p n)) (u n)) S) →
        (∀ n, ∫ y in S, ω.floerEnergyDensity (Ksp (p n)) (Ktp (p n)) (u n) y ≤ E₀) →
        IntegrableOn (ω.floerEnergyDensity (Ksp p₀) (Ktp p₀) v) S ∧
          ∫ y in S, ω.floerEnergyDensity (Ksp p₀) (Ktp p₀) v y ≤ E₀ := by
  have hp₀C : p₀ ∈ C := hC.isClosed.mem_of_tendsto hp₀ (.of_forall hp)
  have hud (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ U) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u n) z :=
    ((hu n).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  -- On each compact subset of `U` the data satisfy uniform bounds at the points of `Q`.
  obtain ⟨φ, hφ, v, hv, hvQ, hconv, hpt⟩ := hω.exists_strictMono_tendstoLocallyUniformlyOn_comp hQ
    (fun x _ ↦ he.mdifferentiable one_ne_zero x) he_inj hU (Ks := fun n ↦ Ksp (p n))
    (Kt := fun n ↦ Ktp (p n)) (fun n y ↦ Jp (p n) y (u n y)) (fun n z hz ↦ hud n hz) huQ hfl
    fun D hD hDU ↦ by
      have hsub : C ×ˢ D ⊆ W := (prod_mono subset_rfl hDU).trans hCW
      have hmono (x : M) : (C ×ˢ D) ×ˢ (extChartAt I x).target ⊆ W ×ˢ (extChartAt I x).target :=
        prod_mono hsub subset_rfl
      obtain ⟨A, hA⟩ := hbd D hD hDU
      obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
        (hC.prod hD) hQ (fun x hx ↦ (hJ x hx).continuousOn.mono (hmono x))
        (fun x hx ↦ (hXs x hx).continuousOn.mono (hmono x))
        (fun x hx ↦ (hXt x hx).continuousOn.mono (hmono x)) (fun y hy x _ ↦ hJt y (hsub hy) x) he
      exact ⟨c, hc, B, A, fun n z hz ↦
        have hzQ := huQ n (hDU hz)
        have hpz : (p n, z) ∈ C ×ˢ D := ⟨hp n, hz⟩
        ⟨hJc _ hpz _ hzQ, (hB _ hpz _ hzQ).1, (hB _ hpz _ hzQ).2, hA n z hz⟩⟩
  have hpφ := hp₀.comp hφ.tendsto_atTop
  obtain ⟨hv1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_tendstoLocallyUniformlyOn_parametric hW hU hQ hJ hXs
      hXt he.continuous.continuousOn he_inj hpφ (fun z hz ↦ hCW ⟨hp₀C, hz⟩)
      (fun n z hz ↦ hJt (p (φ n), z) (hCW ⟨hp _, hz⟩)) (fun z hz ↦ hJt (p₀, z) (hCW ⟨hp₀C, hz⟩))
      (fun n ↦ hu (φ n)) (fun n ↦ huQ (φ n)) (fun n ↦ hfl (φ n))
      (fun D hD hDU ↦ (hbd D hD hDU).imp fun _ hA n ↦ hA (φ n)) hv hvQ hconv hpt
  refine ⟨φ, v, hφ, hv1, hvQ, hconv, hpt, hdconv, hvfl, fun S E₀ hS hSU hint hE ↦ ?_⟩
  -- The energy densities converge pointwise, so Fatou's lemma bounds the energy of the limit.
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric hQ
    (fun x hx ↦ (hXs x hx).continuousOn) (fun x hx ↦ (hXt x hx).continuousOn)
    he.continuous.continuousOn he_inj hU hpφ (fun z hz ↦ hW.mem_nhds (hCW ⟨hp₀C, hz⟩))
    (fun n z hz ↦ (hud (φ n) hz).mdifferentiableWithinAt) (fun n ↦ huQ (φ n)) hv1 hvQ hconv hdconv
  exact integrableOn_and_setIntegral_le_of_tendsto (l := atTop) (U := fun _ ↦ S)
    (F := fun n ↦ ω.floerEnergyDensity (Ksp (p (φ n))) (Ktp (p (φ n))) (u (φ n)))
    (.of_forall fun _ ↦ hS) (.of_forall fun n ↦ hint (φ n))
    (.of_forall fun n ↦ (ae_restrict_iff' hS).2 <| .of_forall fun y hy ↦
      floerEnergyDensity_nonneg hω (hJt (p (φ n), y) (hCW ⟨hp _, hSU hy⟩) _)
        (hfl (φ n) y (hSU hy)))
    (.of_forall fun n ↦ hE (φ n)) ((ae_restrict_iff' hS).2 <| .of_forall fun y hy ↦
      ⟨.of_forall fun _ ↦ hy, hdens.tendsto_at (hSU hy)⟩)

end IsNondegenerate

/-- **Compactness of Floer solutions with locally bounded energy densities.** Let `ω` be a
nondegenerate two-form on `M` and let `Q ⊆ M` be compact. Let `K = K_s ds + K_t dt` be a
perturbation on an open set `U ⊆ ℝ × ℝ` whose Hamiltonian vector fields are `C¹` in the charts of
`M` at the points of `Q`, and let `J(z, x)` be almost complex structures tamed by `ω` and `C¹` in
these charts. Let `e : M → F` be a `C¹` map into a normed space, injective on `Q`.

Let `uₙ` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on `U` with values in `Q`,
whose Floer energy densities are uniformly bounded on every compact subset of `U`. Then there are a
subsequence `φ` and a map `v` such that

* `v` is `C¹` on `U` with values in `Q`, and along `φ` the solutions converge to `v` on `U`, locally
  uniformly after applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `x ∈ Q`, the derivatives of the coordinate expressions
  `extChartAt I x ∘ u_{φ n}` converge to the derivative of `extChartAt I x ∘ v` locally uniformly
  on the open set of points of `U` at which `v` lies in the source of the chart at `x`;
* `v` solves the Floer equation on `U`;
* no energy is created: if the `uₙ` have integrable Floer energy density on a measurable set
  `S ⊆ U`, such as a strip, and Floer energy over it at most `E₀`, so does `v`.

This is the case of a one-point parameter space of
`IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le_parametric`.
-/
theorem IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le
    (hω : ω.IsNondegenerate) (hQ : IsCompact Q) (hU : IsOpen U)
    (hJ : ∀ x ∈ Q,
      ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ Q,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ Q,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : InjOn e Q) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U) (huQ : ∀ n, MapsTo (u n) U Q)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
      (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap)
    (hbd : ∀ C, IsCompact C → C ⊆ U →
      ∃ A, ∀ n, ∀ z ∈ C, ω.floerEnergyDensity Ks Kt (u n) z ≤ A) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      MapsTo v U Q ∧ TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop U ∧
      (∀ z ∈ U, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
      (∀ x ∈ Q, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I x ∘ u (φ n)))
        (fderiv ℝ (extChartAt I x ∘ v)) atTop (U ∩ v ⁻¹' (extChartAt I x).source)) ∧
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
      ∀ ⦃S : Set (ℝ × ℝ)⦄ ⦃E₀ : ℝ⦄, MeasurableSet S → S ⊆ U →
        (∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (u n)) S) →
        (∀ n, ∫ y in S, ω.floerEnergyDensity Ks Kt (u n) y ≤ E₀) →
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) S ∧
          ∫ y in S, ω.floerEnergyDensity Ks Kt v y ≤ E₀ := by
  -- The constant family over a one-point parameter space, on `W = univ × U`.
  have hπ (x : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I x).target) (U ×ˢ (extChartAt I x).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  exact hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le_parametric
    (Jp := fun _ : Unit ↦ J) (Ksp := fun _ ↦ Ks) (Ktp := fun _ ↦ Kt) hQ (isOpen_univ.prod hU) hU
    isCompact_univ subset_rfl
    (fun x hx ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ x hx) (hπ x))
    (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs x hx) (hπ x))
    (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt x hx) (hπ x))
    (fun q hq ↦ hJt q.2 hq.2) he he_inj (p := fun _ ↦ ()) (fun _ ↦ mem_univ _)
    tendsto_const_nhds hu huQ hfl hbd

end TauCeti.SmoothTwoForm
