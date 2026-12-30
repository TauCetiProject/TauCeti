/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.Rotation

/-!
# The total energy of a broken Floer solution on spheres with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of finitely many input ends, of
nonzero scales `a i`, with an output end at `∞`. Let `uₙ` be Floer solutions in a closed manifold
`M` on such spheres, for centers, scales and Floer data depending on parameters `pₙ → p₀`, the data
being cylindrical on the ends. They converge along a subsequence to a broken configuration: a
solution `v` on the sphere of `p₀`, finitely many Floer cylinders `w i` along ends `q i`, seen from
heights `σ i n → ∞` which drift apart at the same end, and sphere bubbles at finitely many points
`z` of all these pieces, which carry masses, the energies of the `uₙ` lost there. This file shows
that all pieces together carry at most the energy of the `uₙ`:

`∫ ρ(v) + ∑ m z + ∑_i (∫_{ℝ × [0, 1)} ρ(w i) + ∑ μ i z) ≤ liminf ∫ ρ(uₙ)`.

If every mass is at least `ε`, there can therefore be no bubbles unless at least `ε` of the energy
of the `uₙ` is missing from `v` and the levels. The statements assume only pointwise convergence to
the pieces and the limits defining the masses.

For the proof, take a truncation `Σ_R` of the limit sphere
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`), and the windows of heights
`(σ i n - R, σ i n + R)` on the ends.

* The spheres move, but `Σ_R` lies below the height `R + 1` of every end of the sphere of `pₙ` for
  large `n`. So the windows are eventually disjoint from it and from each other, and the energies of
  all these parts of `uₙ` add up to at most the energy of `uₙ`.
* For large `R`, the truncation eventually carries nearly the energy of `v` and its bubbles, and
  every window nearly the energy of its level and the bubbles there, by the lower semicontinuity of
  the Floer energy with the masses of the bubbles.

The pair of pants is the case of two input ends which do not move
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.TotalEnergy`), and the associativity
family of the pair-of-pants product that of three input ends
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.TotalEnergy`). The
opposite inequality, that no energy is lost on the necks between the pieces, is not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `setIntegral_floerEnergyDensity_image_movingEndChart`: the energy over a part of an end, computed
  in its chart.
* `setIntegral_add_sum_setIntegral_floerEnergyDensity_movingEnds_le`: the energies over a truncation
  and over disjoint windows on the ends add up to at most the energy.
* `IsNondegenerate.eventually_eventually_lt_setIntegral_floerEnergyDensity_truncation`: lower
  semicontinuity of the energy on the truncations of the limit sphere.
* `IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels`: the pieces
  carry at most the energy of the solutions, all together.
* `IsNondegenerate.setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_movingEnds`: there
  are no bubbles unless energy is lost.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of solutions on punctured spheres.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold Real

namespace TauCeti.SmoothTwoForm

open Floer

section Windows

variable {E G M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {c a : ι → ℂ} {Ks Kt : ℝ × ℝ → M → ℝ}
  {H : Option ι → ℝ → M → ℝ} {T₀ : ℝ}

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Where the pullback of a datum along an end chart is `h dt`, with `h` differentiable, both
components of the datum are differentiable. -/
private theorem mdifferentiable_of_perturbationPullback_movingEndChart {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) {ζ : ℝ × ℝ} {h : M → ℝ} (hh : MDifferentiable I 𝓘(ℝ) h)
    (hK : ∀ v, perturbationPullback (movingEndChart c a e) Ks Kt v ζ = fun x ↦ v.2 * h x) :
    MDifferentiable I 𝓘(ℝ) (Ks (movingEndChart c a e ζ)) ∧
      MDifferentiable I 𝓘(ℝ) (Kt (movingEndChart c a e ζ)) := by
  have hd : fderiv ℝ (movingEndChart c a e) ζ ≠ 0 := fun h₀ ↦ by
    simpa [h₀, ContinuousLinearMap.det] using det_fderiv_movingEndChart_pos (c := c) ha ζ
  obtain ⟨c₁, c₂, h₁, h₂⟩ := exists_eq_mul_of_perturbationPullback
    (isComplexLinearMap_fderiv_movingEndChart c a e ζ) hd (h := h)
    (by rw [hK]; ext; simp [stdComplexLineReal]) (by rw [hK]; ext; simp [stdComplexLineImag])
  exact ⟨h₁ ▸ hh.const_smul c₁, h₂ ▸ hh.const_smul c₂⟩

/-- **The energy of a map over a part of an end.** Let the perturbation `(K_s, K_t)` be `H_e(t) dt`
in the chart `φ_e` of the end `e`, beyond the height `T₀`. For a set `P` of heights above `T₀` whose
points lie on the sphere, the energy of `u` over the image `φ_e(P × [0, 1))` is the energy of
`u ∘ φ_e` over `P × [0, 1)`, for the datum `H_e(t) dt`. -/
theorem setIntegral_floerEnergyDensity_image_movingEndChart {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H e t))
    (hKH : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ∀ v,
      perturbationPullback (movingEndChart c a e) Ks Kt v ζ = fun x ↦ v.2 * H e ζ.2 x)
    [Finite ι] {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u (movingEndsDomain c))
    {P : Set ℝ} (hP : MeasurableSet P) (hPT : ∀ s ∈ P, T₀ ≤ s)
    (hPc : ∀ ζ ∈ P ×ˢ Ico (0 : ℝ) 1, movingEndChart c a e ζ ∈ movingEndsDomain c) :
    ∫ z in movingEndChart c a e '' (P ×ˢ Ico 0 1), ω.floerEnergyDensity Ks Kt u z =
      ∫ z in P ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H e w.2)
        (u ∘ movingEndChart c a e) z := by
  have hs : MeasurableSet (P ×ˢ Ico (0 : ℝ) 1) := hP.prod measurableSet_Ico
  have hK (w) (hw : w ∈ P ×ˢ Ico (0 : ℝ) 1) :=
    mdifferentiable_of_perturbationPullback_movingEndChart ha (hHd w.2) (hKH w (hPT _ hw.1))
  rw [ω.integral_floerEnergyDensity_image hs (injOn_movingEndChart ha P)
    (fun w _ ↦ (contDiff_movingEndChart c a e (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_movingEndChart_nonneg c a e w)
    (fun w hw ↦ hu.mdifferentiableAt ((isOpen_movingEndsDomain c).mem_nhds (hPc w hw)))
    (fun w hw ↦ (hK w hw).1 _) (fun w hw ↦ (hK w hw).2 _)]
  refine setIntegral_congr_fun hs fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _ ?_ ?_
  · rw [hKH w (hPT _ hw.1)]
    simp [stdComplexLineReal]
  · rw [hKH w (hPT _ hw.1)]
    simp [stdComplexLineImag]

/-- **The energies of a truncation and of disjoint windows on the ends add up to at most the
energy.** On a sphere with input ends of centers `c i` and nonzero scales `a i`, whose discs
`‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, let the
perturbation be `H_e(t) dt` beyond the height `T₀` of every end `e`, and let `u` be a map with
nonnegative integrable energy density. Let `σ i` be finitely many heights of ends `q i`, at least
`T₀ + R` and `1 + R`, those at the same end at distance at least `2 R` from each other, and let `A`
be a part of the sphere below the height `σ i - R` of the end `q i` for all `i`. Then the energy of
`u` over `A` and the energies over `(-R, R) × [0, 1)` of the ends `z ↦ u(φ_{q i}(z + (σ i, 0)))` add
up to at most the energy of `u`. -/
theorem setIntegral_add_sum_setIntegral_floerEnergyDensity_movingEnds_le [Finite ι]
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hHd : ∀ e t, MDifferentiable I 𝓘(ℝ) (H e t))
    (hKH : ∀ e (ζ : ℝ × ℝ), T₀ ≤ ζ.1 → ∀ v,
      perturbationPullback (movingEndChart c a e) Ks Kt v ζ = fun x ↦ v.2 * H e ζ.2 x)
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u (movingEndsDomain c))
    (hnn : ∀ z ∈ movingEndsDomain c, 0 ≤ ω.floerEnergyDensity Ks Kt u z)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (movingEndsDomain c))
    {κ : Type*} [Fintype κ] {q : κ → Option ι} {σ : κ → ℝ} {R : ℝ}
    (hσT : ∀ i, T₀ + R ≤ σ i) (hσ1 : ∀ i, 1 + R ≤ σ i)
    (hσ : ∀ i j, i ≠ j → q i = q j → 2 * R ≤ |σ i - σ j|) {A : Set (ℝ × ℝ)}
    (hAS : A ⊆ movingEndsDomain c)
    (hAσ : ∀ z ∈ A, ∀ i, movingEndCoord c a (q i) z ≤ σ i - R) :
    (∫ z in A, ω.floerEnergyDensity Ks Kt u z) +
      ∑ i, ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H (q i) w.2) (fun w ↦ u (movingEndChart c a (q i) (w + (σ i, 0)))) z ≤
      ∫ z in movingEndsDomain c, ω.floerEnergyDensity Ks Kt u z := by
  have ha' (e : Option ι) (i : ι) (_ : e = some i) : a i ≠ 0 := ha i
  have hS := (isOpen_movingEndsDomain c).measurableSet
  -- The windows, as subsets `B i` of the sphere.
  set B : κ → Set (ℝ × ℝ) := fun i ↦
    movingEndChart c a (q i) '' (Ioo (σ i - R) (σ i + R) ×ˢ Ico 0 1)
  have hBσ (i : κ) (z : ℝ × ℝ) (hz : z ∈ B i) :
      movingEndCoord c a (q i) z ∈ Ioo (σ i - R) (σ i + R) := by
    obtain ⟨ζ, hζ, rfl⟩ := hz
    simpa [movingEndCoord_movingEndChart (ha' (q i))] using hζ.1
  have hmem (i : κ) (ζ : ℝ × ℝ) (hζ : ζ ∈ Ioo (σ i - R) (σ i + R) ×ˢ Ico (0 : ℝ) 1) :
      movingEndChart c a (q i) ζ ∈ movingEndsDomain c :=
    mem_movingEndsDomain.2 (movingEndChart_mem_of_one_lt (ha' (q i)) hsep hout
      (by linarith [hζ.1.1, hσ1 i]))
  have hBS (i : κ) : B i ⊆ movingEndsDomain c := image_subset_iff.2 (hmem i)
  have hBm (i : κ) : MeasurableSet (B i) :=
    (measurableSet_Ioo.prod measurableSet_Ico).image_of_continuousOn_injOn
      (contDiff_movingEndChart c a (q i) (n := 0)).continuous.continuousOn
      (injOn_movingEndChart (ha' (q i)) _)
  have hBB : Pairwise (Disjoint on B) := fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦ by
    have h₁ := hBσ i z hi
    have h₂ := hBσ j z hj
    by_cases hq : q i = q j
    · rw [← hq] at h₂
      have h₃ : |σ i - σ j| < 2 * R := abs_sub_lt_iff.2 ⟨by linarith [h₁.1, h₂.2],
        by linarith [h₁.2, h₂.1]⟩
      exact h₃.not_ge (hσ i j hij hq)
    · linarith [movingEndCoord_le_one_of_ne hsep hout hq (by linarith [h₁.1, hσ1 i]), h₂.1, hσ1 j]
  have hAB : Disjoint A (⋃ i, B i) := Set.disjoint_left.2 fun z hz hzB ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzB
    exact (hAσ z hz i).not_gt (hBσ i z hi).1
  -- The energy of the translated end over the window is the energy of `u` over its image.
  have hwin (i : κ) : ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H (q i) w.2) (fun w ↦ u (movingEndChart c a (q i) (w + (σ i, 0)))) z =
        ∫ z in B i, ω.floerEnergyDensity Ks Kt u z := by
    rw [setIntegral_floerEnergyDensity_image_movingEndChart (ha' (q i)) (hHd (q i)) (hKH (q i)) hu
      measurableSet_Ioo (fun s hs ↦ by linarith [hs.1, hσT i]) (hmem i)]
    exact ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right_Ioo
      (H (q i)) (u ∘ movingEndChart c a (q i)) (σ i) R _
  simp only [hwin]
  rw [← integral_iUnion_fintype hBm hBB fun i ↦ hint.mono_set (hBS i),
    ← setIntegral_union hAB (.iUnion hBm) (hint.mono_set hAS) (hint.mono_set (iUnion_subset hBS))]
  exact setIntegral_mono_set hint (ae_restrict_of_forall_mem hS hnn)
    (union_subset hAS (iUnion_subset hBS)).eventuallySubset

end Windows

namespace IsNondegenerate

variable {E G M F P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Finite ι]
  {ω : SmoothTwoForm I M} {e : M → F}

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Let the centers and scales depend continuously on a parameter in `C`, and let `p n → p₀` in `C`.
Then every truncation of the sphere at `p₀` eventually lies in the sphere at `p n`, minus its
punctures, and an open set `W` which contains the pairs of a parameter of `C` and a point of its
sphere eventually contains `{p n}` times the truncation. -/
private theorem eventually_preimage_puncturedSphereTruncation_subset_and_mem {c a : P → ι → ℂ}
    {C : Set P} (hc : ContinuousOn c C) (ha : ContinuousOn a C) (ha₀ : ∀ q ∈ C, ∀ i, a q i ≠ 0)
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ q ∈ C, ∀ z ∈ movingEndsDomain (c q), (q, z) ∈ W) {p : ℕ → P} {p₀ : P}
    (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp : Tendsto p atTop (𝓝 p₀)) (R : ℝ) :
    ∀ᶠ n in atTop, Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p₀) (a p₀) R ⊆
        movingEndsDomain (c (p n)) ∧
      ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p₀) (a p₀) R,
        (p n, z) ∈ W := by
  have hpC' : Tendsto p atTop (𝓝[C] p₀) := tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall hpC⟩
  refine .and ?_ (hp.eventually
    ((isCompact_preimage_puncturedSphereTruncation _ _ R).eventually_forall_of_forall_eventually
      (P := fun q z ↦ (q, z) ∈ W) fun z hz ↦ hW.mem_nhds (hCW p₀ hp₀ z (mem_movingEndsDomain.2
        (preimage_puncturedSphereTruncation_subset (ha₀ p₀ hp₀) R hz)))))
  filter_upwards [eventually_puncturedSphereTruncation_subset (ha₀ p₀ hp₀)
    ((hc p₀ hp₀).tendsto.comp hpC') ((ha p₀ hp₀).tendsto.comp hpC') (lt_add_one R)] with n hn z hz
  exact mem_movingEndsDomain.2
    (preimage_puncturedSphereTruncation_subset (ha₀ _ (hpC n)) _ (hn hz))

/-- **Lower semicontinuity of the energy on truncations, for spheres with moving input ends.** Let
the centers `c` and the nonzero scales `a` of finitely many input ends depend continuously on a
parameter in `C`, and let `uₙ` be smooth solutions, of integrable energy density, of the Floer
equations of a family of data on the spheres of parameters `pₙ → p₀` in `C`. The data are `C²` in
the charts of the closed manifold `M` over an open set `W` containing all pairs of a parameter of
`C` and a point of its sphere, and tamed by `ω` at these pairs. Suppose that `uₙ → v` pointwise on
the sphere of `p₀` off a finite set `Z`, with `v` of finite energy, and that the points `z ∈ Z`
carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)` converge
to `m z` plus that of `v`. Then for every `b < ∫ ρ(v) + ∑ m z` and all large `R`, the energy of `uₙ`
over the interior of the truncation `Σ_R` of the limit sphere eventually exceeds `b`. -/
theorem eventually_eventually_lt_setIntegral_floerEnergyDensity_truncation
    (hω : ω.IsNondegenerate) {c a : P → ι → ℂ} {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {C : Set P} (hc : ContinuousOn c C) (ha : ContinuousOn a C) (ha₀ : ∀ q ∈ C, ∀ i, a q i ≠ 0)
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hCW : ∀ q ∈ C, ∀ z ∈ movingEndsDomain (c q), (q, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ C, ∀ z ∈ movingEndsDomain (c q), ∀ x, (hω.symplecticFormAt x).Tames (J q z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (movingEndsDomain (c (p n))))
    (hfl : ∀ n, ∀ y ∈ movingEndsDomain (c (p n)),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (movingEndsDomain (c (p n))))
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ movingEndsDomain (c p₀)) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ movingEndsDomain (c p₀) \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) (movingEndsDomain (c p₀)))
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩ movingEndsDomain (c (p n)),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)))
    {b : ℝ} (hb : b < (∫ y in movingEndsDomain (c p₀),
      ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      b < ∫ y in interior (Complex.equivRealProdCLM.symm ⁻¹'
          puncturedSphereTruncation (c p₀) (a p₀) R),
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
  set D : ℝ → Set (ℝ × ℝ) := fun R ↦
    Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p₀) (a p₀) R
  have hDc (R : ℝ) : IsCompact (D R) := isCompact_preimage_puncturedSphereTruncation _ _ R
  have hDmono : Monotone D := fun _ _ h ↦ preimage_mono (puncturedSphereTruncation_mono h)
  have hDS (R : ℝ) : D R ⊆ movingEndsDomain (c p₀) := fun z hz ↦
    mem_movingEndsDomain.2 (preimage_puncturedSphereTruncation_subset (ha₀ p₀ hp₀) R hz)
  -- The interiors of the truncations exhaust the limit sphere.
  have hU : ⋃ R, interior (D R) = movingEndsDomain (c p₀) :=
    iUnion_interior_preimage_puncturedSphereTruncation (ha₀ p₀ hp₀)
  have hmem (z : ℝ × ℝ) (hz : z ∈ movingEndsDomain (c p₀)) : ∀ᶠ R in atTop, z ∈ interior (D R) := by
    obtain ⟨R, hR⟩ := mem_iUnion.1 (hU.symm ▸ hz)
    exact (eventually_ge_atTop R).mono fun R' h ↦ interior_mono (hDmono h) hR
  have hv : Tendsto (fun R ↦ ∫ y in interior (D R), ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) atTop
      (𝓝 (∫ y in movingEndsDomain (c p₀), ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)) := by
    rw [← hU] at hintv ⊢
    exact tendsto_setIntegral_of_monotone (fun R ↦ isOpen_interior.measurableSet)
      (fun _ _ h ↦ interior_mono (hDmono h)) hintv
  filter_upwards [(hv.add_const (∑ z ∈ Z, m z)).eventually (lt_mem_nhds hb),
    (Finset.eventually_all Z).2 fun z hz ↦ hmem z (hZ hz)] with R hbR hZR
  -- For large `n` the truncation lies in the sphere of `p n`, and the data are defined there.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_preimage_puncturedSphereTruncation_subset_and_mem hc ha ha₀ hW hCW hpC hp₀ hp R)
  have hpN : Tendsto (fun n ↦ p (n + N)) atTop (𝓝 p₀) := hp.comp (tendsto_add_atTop_nat N)
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  have hC : ∀ q ∈ insert p₀ (range fun n ↦ p (n + N)), ∀ z ∈ D R, (q, z) ∈ W ∧
      ∀ x, (hω.symplecticFormAt x).Tames (J q z x) := by
    rintro _ (rfl | ⟨n, rfl⟩) z hz
    · exact ⟨hCW _ hp₀ z (hDS R hz), hJt _ hp₀ z (hDS R hz)⟩
    · exact ⟨(hN' n).2 z hz, hJt _ (hpC _) z ((hN' n).1 hz)⟩
  have hIS (n : ℕ) : interior (D R) ⊆ movingEndsDomain (c (p (n + N))) :=
    interior_subset.trans (hN' n).1
  have key := hω.eventually_lt_setIntegral_floerEnergyDensity hW hpN.isCompact_insert_range (hDc R)
    (fun q hq ↦ (hC q.1 hq.1 q.2 hq.2).1) hJ hXs hXt (fun q hq z hz ↦ (hC q hq z hz).2) he he_inj
    isOpen_interior interior_subset (fun n ↦ .inr (mem_range_self n)) hpN
    (fun n ↦ (hu (n + N)).mono (hIS n)) (fun n y hy ↦ hfl _ y (hIS n hy))
    (fun n ↦ (hint _).mono_set (hIS n)) (Z := Z) (fun z hz ↦ hZR z hz) (v := v) (m := m)
    (fun y hy ↦ (hlim y ⟨hDS R (interior_subset hy.1), hy.2⟩).comp (tendsto_add_atTop_nat N))
    (fun z hz ↦ ?_) hbR
  · exact eventually_atTop.2 <| (eventually_atTop.1 key).imp' (· + N) fun k hk n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      simpa only [add_right_comm] using hk (k + j) (Nat.le_add_right _ _)
  · -- Small discs about the points of `Z` lie in the truncation.
    have hball := (eventually_ball_subset (isOpen_interior.mem_nhds (hZR z hz))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    refine ((hm z hz).and_eventually hball).mono fun ε hε ↦ ?_
    refine (hε.1.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    simp only [comp_apply, inter_eq_left.2 (hε.2.trans (hIS n))]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Let `σₙ → ∞`. On every window `(-R, R) × ℝ`, the ends `z ↦ uₙ(φ_q(z + (σₙ, 0)))` of solutions
on spheres with moving input ends, translated by `σₙ`, are eventually smooth solutions of the Floer
equation of the end. -/
private theorem eventually_contMDiffOn_and_isComplexLinearMap_comp_movingEndChart_add
    {c a : ℕ → ι → ℂ} (ha : ∀ n i, a n i ≠ 0)
    (hsep : ∀ n, Pairwise fun i j ↦ ‖a n i‖ / 2 + ‖a n j‖ / 2 ≤ ‖c n i - c n j‖)
    (hout : ∀ n i, ‖c n i‖ + ‖a n i‖ / 2 ≤ 2 * Real.exp (2 * π)) {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H : ℝ → M → ℝ}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Option ι} {T₀ : ℝ}
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H t))
    (hKH : ∀ n (ζ : ℝ × ℝ), T₀ ≤ ζ.1 → ∀ v,
      perturbationPullback (movingEndChart (c n) (a n) q) (Ks n) (Kt n) v ζ =
        fun x ↦ v.2 * H ζ.2 x)
    (hJe : ∀ n s t x, T₀ ≤ s → J n (movingEndChart (c n) (a n) q (s, t)) x = Jq t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (movingEndsDomain (c n)))
    (hfl : ∀ n, ∀ z ∈ movingEndsDomain (c n),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n z (u n z))
        (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) z).toLinearMap)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ u n (movingEndChart (c n) (a n) q (z + (σ n, 0)))) (Ioo (-R) R ×ˢ univ) ∧
      ∀ z ∈ Ioo (-R) R ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (u n (movingEndChart (c n) (a n) q (z + (σ n, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun z ↦ u n (movingEndChart (c n) (a n) q (z + (σ n, 0)))) z).toLinearMap := by
  filter_upwards [hσ.eventually_ge_atTop (T₀ + R), hσ.eventually_ge_atTop (1 + R)] with n hnT hn1
  have hζ (z : ℝ × ℝ) (hz : z ∈ Ioo (-R) R ×ˢ (univ : Set ℝ)) :
      T₀ ≤ (z + (σ n, 0)).1 ∧ 1 < (z + (σ n, 0)).1 := by
    simp only [Prod.fst_add]
    constructor <;> linarith [hz.1.1]
  have hmem (z : ℝ × ℝ) (hz : z ∈ Ioo (-R) R ×ˢ (univ : Set ℝ)) :
      movingEndChart (c n) (a n) q (z + (σ n, 0)) ∈ movingEndsDomain (c n) :=
    mem_movingEndsDomain.2
      (movingEndChart_mem_of_one_lt (fun i _ ↦ ha n i) (hsep n) (hout n) (hζ z hz).2)
  refine ⟨(hu n).comp ((contDiff_movingEndChart (c n) (a n) q).comp
    (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn hmem, fun z hz ↦ ?_⟩
  have hK := mdifferentiable_of_perturbationPullback_movingEndChart (fun i _ ↦ ha n i) (hHd _)
    (hKH n _ (hζ z hz).1)
  have h := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((contDiff_movingEndChart (c n) (a n) q (n := 1)).differentiable one_ne_zero (z + (σ n, 0)))
    (((hu n).mdifferentiableOn (by simp)).mdifferentiableAt
      ((isOpen_movingEndsDomain (c n)).mem_nhds (hmem z hz)))
    (hK.1 _) (hK.2 _)
    (isComplexLinearMap_fderiv_movingEndChart (c n) (a n) q _) (hfl n _ (hmem z hz))
  rw [hJe n _ _ _ (hζ z hz).1, ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ H w.2) _ (by simp [hKH n _ (hζ z hz).1, stdComplexLineReal])
    (by simp [hKH n _ (hζ z hz).1, stdComplexLineImag])] at h
  -- The datum `H(t) dt` is invariant under the translation by `(σ n, 0)`.
  simp only [Prod.snd_add, add_zero] at h
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) h

section TotalEnergy

variable (hω : ω.IsNondegenerate) {c a : P → ι → ℂ} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {H : Option ι → ℝ → M → ℝ}
  {Jq : Option ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
  {C : Set P} (hc : ContinuousOn c C) (ha : ContinuousOn a C) (ha₀ : ∀ q ∈ C, ∀ i, a q i ≠ 0)
  (hsep : ∀ q ∈ C, Pairwise fun i j ↦ ‖a q i‖ / 2 + ‖a q j‖ / 2 ≤ ‖c q i - c q j‖)
  (hout : ∀ q ∈ C, ∀ i, ‖c q i‖ + ‖a q i‖ / 2 ≤ 2 * Real.exp (2 * π))
  {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
  (hCW : ∀ q ∈ C, ∀ z ∈ movingEndsDomain (c q), (q, z) ∈ W)
  (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
    (W ×ˢ (extChartAt I α).target))
  (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
    (W ×ˢ (extChartAt I α).target))
  (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
    (W ×ˢ (extChartAt I α).target))
  (hJt : ∀ q ∈ C, ∀ z ∈ movingEndsDomain (c q), ∀ x, (hω.symplecticFormAt x).Tames (J q z x))
  (hKH : ∀ q ∈ C, ∀ r (ζ : ℝ × ℝ), T₀ ≤ ζ.1 → ∀ v,
    perturbationPullback (movingEndChart (c q) (a q) r) (Ks q) (Kt q) v ζ =
      fun x ↦ v.2 * H r ζ.2 x)
  (hH : ∀ r, Periodic (H r) 1)
  (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
  (hJe : ∀ q ∈ C, ∀ r s t x, T₀ ≤ s → J q (movingEndChart (c q) (a q) r (s, t)) x = Jq r t x)
  (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
  {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
  {u : ℕ → ℝ × ℝ → M}
  (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (movingEndsDomain (c (p n))))
  (hfl : ∀ n, ∀ y ∈ movingEndsDomain (c (p n)),
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
  (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
    (movingEndsDomain (c (p n))))
  {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ movingEndsDomain (c p₀)) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
  (hlim : ∀ y ∈ movingEndsDomain (c p₀) \ ↑Z,
    Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
  (hintv : IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) (movingEndsDomain (c p₀)))
  (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε ∩ movingEndsDomain (c (p n)),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
    (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)))
  {κ : Type*} [Fintype κ] {q : κ → Option ι} {σ : κ → ℕ → ℝ}
  (hσ : ∀ i, Tendsto (σ i) atTop atTop)
  (hσd : ∀ i j, i ≠ j → q i = q j → Tendsto (fun n ↦ |σ i n - σ j n|) atTop atTop)
  {Zq : κ → Finset (ℝ × ℝ)} (hZq : ∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
  {w : κ → ℝ × ℝ → M} {μ : κ → ℝ × ℝ → ℝ} (hwper : ∀ i s t, w i (s, t + 1) = w i (s, t))
  (hwlim : ∀ i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
    Tendsto (fun n ↦ e (u n (movingEndChart (c (p n)) (a (p n)) (q i) (y + (σ i n, 0))))) atTop
      (𝓝 (e (w i y))))
  (hintw : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i))
    (univ ×ˢ Ico 0 1))
  (hμ : ∀ i, ∀ z ∈ Zq i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2)
        (fun z ↦ u n (movingEndChart (c (p n)) (a (p n)) (q i) (z + (σ i n, 0)))) y) atTop
    (𝓝 (μ i z + ∫ y in ball z ε,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y)))

omit [FiniteDimensional ℝ P] [Fintype κ] in
include hω ha₀ hsep hout hCW hJ hJt hKH hH hHs hJe he he_inj hpC hp₀ hu hfl hσ hZq hwper hwlim
  hintw hμ in
/-- **One level carries nearly its energy in the solutions.** Let `b` be less than the energy of the
level `w i` over a period plus the masses of its bubbling points. Then on every large window
`(-R, R) × [0, 1)` the energy of the end `q i` of the solution `uₙ`, translated by the height
`σ i n`, eventually exceeds `b`. -/
private theorem eventually_eventually_lt_setIntegral_floerEnergyDensity_level (i : κ) {b : ℝ}
    (hb : b < (∫ y in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y) + ∑ z ∈ Zq i, μ i z) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, b < ∫ y in Ioo (-R) R ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2)
        (fun z ↦ u n (movingEndChart (c (p n)) (a (p n)) (q i) (z + (σ i n, 0)))) y := by
  -- The end structures are those of `J_{p₀}` along a circle of the limit sphere.
  have hJq := contDiffOn_and_tames_and_periodic_of_comp hω (C := {p₀})
    (D := movingEndsDomain (c p₀)) (by rintro ⟨_, z⟩ ⟨rfl, hz⟩; exact hCW _ hp₀ z hz) hJ
    (by rintro _ rfl; exact hJt _ hp₀) (mem_singleton p₀)
    ((contDiff_movingEndChart (c p₀) (a p₀) (q i) (n := 2)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun t : ℝ ↦ (max T₀ 2, t)))
    (fun t ↦ mem_movingEndsDomain.2 (movingEndChart_mem_of_one_lt (fun i _ ↦ ha₀ _ hp₀ i)
      (hsep _ hp₀) (hout _ hp₀) (one_lt_two.trans_le (le_max_right T₀ 2))))
    (movingEndChart_add_one _ _ (q i) _) fun t x ↦ hJe _ hp₀ (q i) _ t x (le_max_left T₀ 2)
  have hHd t : MDifferentiable I 𝓘(ℝ) (H (q i) t) :=
    ((hHs _).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  exact hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical
    (hHs (q i)) (hH (q i)) hJq.1 hJq.2.1 he he_inj
    (eventually_contMDiffOn_and_isComplexLinearMap_comp_movingEndChart_add
      (fun n ↦ ha₀ _ (hpC n)) (fun n ↦ hsep _ (hpC n)) (fun n ↦ hout _ (hpC n)) hHd
      (fun n ↦ hKH _ (hpC n) (q i)) (fun n ↦ hJe _ (hpC n) (q i)) hu hfl (hσ i))
    (fun n s t ↦ by
      simp only [Prod.mk_add_mk, add_zero]
      exact congrArg (u n) (movingEndChart_add_one _ _ (q i) (s + σ i n) t))
    (hZq i) (hwper i) (hwlim i) (hintw i) (hμ i) hb

include hω hc ha ha₀ hsep hout hW hCW hJ hXs hXt hJt hKH hH hHs hJe he he_inj hpC hp₀ hp hu hfl
  hint hZ hlim hintv hm hσ hσd hZq hwper hwlim hintw hμ

/-- **The pieces of a broken solution on spheres with moving input ends carry at most the energy of
the solutions, all together.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Let the
centers `c` and the nonzero scales `a` of finitely many input ends depend continuously on a
parameter in `C`, with the discs `‖w - c i‖ < ‖a i‖ / 2` pairwise disjoint and in the disc
`‖w‖ ≤ 2 exp (2π)`. Let `(K_s, K_t)`, `J` be a family of Floer data on these spheres, `C²` in the
charts of `M` over an open set `W` containing all pairs of a parameter of `C` and a point of its
sphere, and tamed by `ω` at these pairs, which beyond the height `T₀` of every end `r` is
`H_r(t) dt` and `J_r(t)`, with `H_r` `C³` and of period one. Let `uₙ` be smooth solutions, of
integrable energy density, on the spheres of parameters `pₙ → p₀` in `C`, and let `e : M → F` be an
injective `C¹` map. Suppose that

* `uₙ → v` pointwise on the sphere of `p₀` off a finite set `Z`, with `v` of finite energy, and the
  points `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over
  `B_ε(z)` converge to `m z` plus the energy of `v`;
* there are finitely many heights `σ i n → ∞` of ends `q i`, those at the same end drifting apart,
  and maps `w i` of period one in `t` and finite energy over a period, to which the ends translated
  by the heights, `z ↦ uₙ(φ_{q i}(z + (σ i n, 0)))`, converge pointwise off the translates of a
  finite set `Zq i ⊆ ℝ × [0, 1)`, whose points `z` carry masses `μ i z` in the same sense.

Then the total energy
`∫ ρ(v) + ∑_{z ∈ Z} m z + ∑_i (∫_{ℝ × [0, 1)} ρ(w i) + ∑_{z ∈ Zq i} μ i z)` is at most the lower
limit of the energies of the `uₙ`: every smaller `b` is eventually less than `∫ ρ(uₙ)`. The
inequality can be strict, since energy may be lost on the necks between the pieces. -/
theorem eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels
    {b : ℝ} (hb : b < (∫ y in movingEndsDomain (c p₀),
          ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z +
        ∑ i, ((∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y) +
            ∑ z ∈ Zq i, μ i z)) :
    ∀ᶠ n in atTop, b < ∫ y in movingEndsDomain (c (p n)),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
  have hHd r t : MDifferentiable I 𝓘(ℝ) (H r t) :=
    ((hHs r).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  -- Lower the energy of every piece a little, keeping the sum above `b`.
  set T : ℝ := (∫ y in movingEndsDomain (c p₀), ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) +
    ∑ z ∈ Z, m z
  set Tq : κ → ℝ := fun i ↦ (∫ y in univ ×ˢ Ico 0 1,
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y) + ∑ z ∈ Zq i, μ i z
  have hcont : Continuous fun η : ℝ ↦ (T - η) + ∑ i, (Tq i - η) := by fun_prop
  obtain ⟨η, hbη, hη⟩ : ∃ η : ℝ, b < (T - η) + ∑ i, (Tq i - η) ∧ 0 < η :=
    (((hcont.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds hb)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and (eventually_mem_nhdsWithin)).exists
  -- On large windows, eventually every piece carries nearly its energy.
  have hcore := hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_truncation hc ha ha₀ hW
    hCW hJ hXs hXt hJt he he_inj hpC hp₀ hp hu hfl hint hZ hlim hintv hm (sub_lt_self T hη)
  have hlevel (i : κ) := eventually_eventually_lt_setIntegral_floerEnergyDensity_level hω ha₀ hsep
    hout hCW hJ hJt hKH hH hHs hJe he he_inj hpC hp₀ hu hfl hσ hZq hwper hwlim hintw hμ i
    (sub_lt_self (Tq i) hη)
  obtain ⟨R, ⟨hRc, hRl⟩, hR⟩ :=
    ((hcore.and (eventually_all.2 hlevel)).and (eventually_ge_atTop 0)).exists
  -- The truncation of the limit sphere lies below the height `R + 1` of the ends of the spheres of
  -- `p n`, and eventually the windows are disjoint and lie above it.
  have hpC' : Tendsto p atTop (𝓝[C] p₀) := tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall hpC⟩
  filter_upwards [hRc, eventually_all.2 hRl,
    eventually_puncturedSphereTruncation_subset (ha₀ p₀ hp₀) ((hc p₀ hp₀).tendsto.comp hpC')
      ((ha p₀ hp₀).tendsto.comp hpC') (lt_add_one R),
    eventually_all.2 fun i ↦ (hσ i).eventually_ge_atTop (T₀ + R),
    eventually_all.2 fun i ↦ (hσ i).eventually_ge_atTop (R + 1 + R),
    eventually_all.2 fun ij : κ × κ ↦
      eventually_imp_distrib_left.2 fun hij ↦ eventually_imp_distrib_left.2 fun hq ↦
        (hσd ij.1 ij.2 hij hq).eventually_ge_atTop (2 * R)]
    with n hn hl hsub hT h2 hd
  have hD (z : ℝ × ℝ) (hz : z ∈ interior (Complex.equivRealProdCLM.symm ⁻¹'
      puncturedSphereTruncation (c p₀) (a p₀) R)) :=
    have hz' := interior_subset hz
    (mem_preimage_puncturedSphereTruncation_iff (ha₀ _ (hpC n)) (by linarith : 0 ≤ R + 1)).1
      (hsub hz')
  refine hbη.trans_le ((add_le_add hn.le (Finset.sum_le_sum fun i _ ↦ (hl i).le)).trans ?_)
  exact setIntegral_add_sum_setIntegral_floerEnergyDensity_movingEnds_le (ha₀ _ (hpC n))
    (hsep _ (hpC n)) (hout _ (hpC n)) hHd (hKH _ (hpC n))
    ((hu n).mdifferentiableOn (by simp)) (fun z hz ↦ floerEnergyDensity_nonneg hω
      (hJt _ (hpC n) z hz _) (hfl n z hz)) (hint n) hT (fun i ↦ by linarith [h2 i])
    (fun i j ↦ hd (i, j)) (fun z hz ↦ mem_movingEndsDomain.2 (hD z hz).1)
    fun z hz i ↦ ((hD z hz).2 (q i)).trans (by linarith [h2 i])

/-- **No bubbles without loss of energy, on spheres with moving input ends.** Let the solutions `uₙ`
converge to `v` and to the levels `w i` along the ends as in
`eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels`, let infinitely many of them
have energy at most `A`, and let every bubbling point, of `v` or of a level, carry at least a mass
`ε > 0`. Then the energies of `v` and of the levels and all masses add up to at most `A`. If
moreover the energies of `v` and of the levels alone add up to more than `A - ε`, then there are no
bubbling points: `Z` and all the `Zq i` are empty. -/
theorem setIntegral_floerEnergyDensity_add_sum_levels_le_and_eq_empty_movingEnds
    {ε : ℝ} (hε : 0 < ε) (hεm : ∀ z ∈ Z, ε ≤ m z) (hεμ : ∀ i, ∀ z ∈ Zq i, ε ≤ μ i z) {A : ℝ}
    (hA : ∃ᶠ n in atTop, ∫ y in movingEndsDomain (c (p n)),
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y ≤ A) :
    (∫ y in movingEndsDomain (c p₀), ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z +
        ∑ i, ((∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y) +
            ∑ z ∈ Zq i, μ i z) ≤ A ∧
      (A - ε < (∫ y in movingEndsDomain (c p₀), ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) +
          ∑ i, ∫ y in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H (q i) z.2) (w i) y →
        Z = ∅ ∧ ∀ i, Zq i = ∅) := by
  have hle := le_of_forall_lt fun b hb ↦ by
    obtain ⟨n, hn, hn'⟩ := (hA.and_eventually
      (hω.eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels hc ha ha₀ hsep hout hW
        hCW hJ hXs hXt hJt hKH hH hHs hJe he he_inj hpC hp₀ hp hu hfl hint hZ hlim hintv hm
        hσ hσd hZq hwper hwlim hintw hμ hb)).exists
    exact hn'.trans_le hn
  refine ⟨hle, fun hlt ↦ ?_⟩
  -- All bubbling points, on the sphere and on the levels, are indexed together.
  have h := (Fintype.sum_sum_nonneg_and_eq_empty_of_le (ι := Option κ) (Z := fun o ↦ o.elim Z Zq)
    (μ := fun o ↦ o.elim m μ) hε.le (by rintro (_ | i); exacts [hεm, hεμ i])).2 (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some]
      rw [Finset.sum_add_distrib] at hle
      linarith)
  exact ⟨h none, fun i ↦ h (some i)⟩

end TotalEnergy

end IsNondegenerate

end TauCeti.SmoothTwoForm
