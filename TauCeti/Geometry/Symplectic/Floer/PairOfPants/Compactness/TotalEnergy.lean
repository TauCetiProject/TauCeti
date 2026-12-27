/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The total energy of a broken Floer pair of pants

Floer solutions `uₙ` on the pair of pants `S = ℂ ∖ {0, 1}` in a closed manifold `M`, for data which
are cylindrical on the ends, converge along a subsequence to a broken configuration: a solution
`v` on `S`, a chain of Floer cylinders `w q i` along every end `q`, seen from heights `σ q i n → ∞`
which drift apart, and sphere bubbles at finitely many points `z` of all these pieces, which carry
masses, the energies of the `uₙ` lost there. Each piece with its bubbles carries at most the energy
of the `uₙ`. This file shows that all of them together do:

`∫_S ρ(v) + ∑ m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z) ≤ liminf ∫_S ρ(uₙ)`.

The statement assumes only pointwise convergence to the pieces and the limits defining the masses
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels`).

For the proof, cut `S` at a height `R` of every end, and take the windows of heights
`(σ q i n - R, σ q i n + R)` on the ends.

* For large `n` the windows are disjoint from each other and from the truncation of `S`, and their
  energies in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`) are those of the
  images, so the energies of all these parts of `uₙ` add up to at most the energy of `uₙ`
  (`TauCeti.SmoothTwoForm.setIntegral_add_sum_setIntegral_floerEnergyDensity_le`).
* For large `R`, the truncation eventually carries nearly the energy of `v` and its bubbles
  (`eventually_eventually_lt_setIntegral_floerEnergyDensity_heights_lt`), and every window nearly
  the energy of its level and the bubbles there
  (`eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical`), by the lower
  semicontinuity of the Floer energy with the masses of the bubbles.

The opposite inequality, that no energy is lost on the necks between the pieces, is not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Windows

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

/-- **The energy of a pair of pants over a piece of an end is that of the end.** Let the
perturbation `K` be `H_q(t) dt` in the end chart `φ_q` beyond the height `T₀` of the end `q`, with
`H_q` of period one and differentiable in `M`. For `u` differentiable on `S = ℂ ∖ {0, 1}` and a
measurable set `P` of heights above `max T₀ 0`, the energy of `u` over the image of `P × [0, 1)`
under the positive end chart `φ'_q` is the energy over `P × [0, 1)` of `u ∘ φ'_q`, for the end
Hamiltonian `H'_q(t) dt`. -/
theorem setIntegral_floerEnergyDensity_image_positiveEndChart {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {u : ℝ × ℝ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal) {P : Set ℝ}
    (hP : MeasurableSet P) (hPT : ∀ s ∈ P, max T₀ 0 < s) :
    ∫ z in positiveEndChart q '' (P ×ˢ Ico 0 1), ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ z in P ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z := by
  refine integral_image_eq_integral_of_eq_abs_det_smul (hP.prod measurableSet_Ico)
    ((injOn_positiveEndChart q 0).mono (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun ζ _ ↦ (contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ) fun ζ hζ ↦ ?_
  have hζT := max_lt_iff.1 (hPT ζ.1 hζ.1)
  have hζS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζT.2
  rw [floerEnergyDensity_comp_positiveEndChart hKH hH hHd hζT.1.le
    (hu.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hζS)),
    abs_of_pos (det_fderiv_positiveEndChart_pos q ζ), smul_eq_mul]

/-- **The energies of a truncation and of disjoint windows on the ends add up to at most the
energy.** Let `K` be a perturbation on `S = ℂ ∖ {0, 1}` which is `H_q(t) dt` beyond the height `T₀`
of every end `q`, and let `u` be a map with nonnegative integrable energy density. Let `A ⊆ S`
lie below the height `R` of every end, and let `σ i` be finitely many heights of ends `q i`, at
least `T₀ + R` and `2 R`, those at the same end at distance at least `2 R` from each other. Then
the energy of `u` over `A` and the energies over `(-R, R) × [0, 1)` of the ends
`z ↦ u(φ'_{q i}(z + (σ i, 0)))` add up to at most the energy of `u` over `S`. -/
theorem setIntegral_add_sum_setIntegral_floerEnergyDensity_le
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHd : ∀ q t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (hnn : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    {ι : Type*} [Fintype ι] {q : ι → Puncture} {σ : ι → ℝ} {R : ℝ}
    (hσT : ∀ i, T₀ + R ≤ σ i) (hσR : ∀ i, 2 * R ≤ σ i)
    (hσ : ∀ i j, i ≠ j → q i = q j → 2 * R ≤ |σ i - σ j|) {A : Set (ℝ × ℝ)}
    (hAS : A ⊆ thricePuncturedSphereReal)
    (hAR : ∀ z ∈ A, ∀ r, (positiveEndCoord r z).1 ≤ R) :
    (∫ z in A, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) +
      ∑ i, ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H (q i) w.2)
        (fun w ↦ u (positiveEndChart (q i) (w + (σ i, 0)))) z ≤
      ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z := by
  set ρ := ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
  -- The windows, as subsets `B i` of `S`.
  set B : ι → Set (ℝ × ℝ) := fun i ↦
    positiveEndChart (q i) '' (Ioo (σ i - R) (σ i + R) ×ˢ Ico 0 1)
  have hBσ (i : ι) (z : ℝ × ℝ) (hz : z ∈ B i) :
      (positiveEndCoord (q i) z).1 ∈ Ioo (σ i - R) (σ i + R) := by
    obtain ⟨ζ, hζ, rfl⟩ := hz
    simpa using hζ.1
  have hBS (i : ι) : B i ⊆ thricePuncturedSphereReal := fun z hz ↦
    mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (q := q i)
      (by linarith [(hBσ i z hz).1, (hBσ i z hz).2, hσR i])
  have hBm (i : ι) : MeasurableSet (B i) :=
    (measurableSet_Ioo.prod measurableSet_Ico).image_of_continuousOn_injOn
      (contDiff_positiveEndChart (q i) 0).continuous.continuousOn
      ((injOn_positiveEndChart (q i) 0).mono (prod_mono (subset_univ _) (by rw [zero_add])))
  have hBB : Pairwise (Disjoint on B) := fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦ by
    have h₁ := hBσ i z hi
    have h₂ := hBσ j z hj
    by_cases hq : q i = q j
    · rw [← hq] at h₂
      have h₃ : |σ i - σ j| < 2 * R := abs_sub_lt_iff.2 ⟨by linarith [h₁.1, h₂.2],
        by linarith [h₁.2, h₂.1]⟩
      exact h₃.not_ge (hσ i j hij hq)
    · linarith [fst_positiveEndCoord_nonpos_of_ne hq (by linarith [h₁.1, h₁.2, hσR i] :
        0 < (positiveEndCoord (q i) z).1), h₂.1, h₂.2, hσR j]
  have hAB : Disjoint A (⋃ i, B i) := Set.disjoint_left.2 fun z hz hzB ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzB
    linarith [hAR z hz (q i), (hBσ i z hi).1, hσR i]
  -- The energy of the translated end over the window is the energy of `u` over its image.
  have hwin (i : ι) : ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H (q i) w.2)
      (fun w ↦ u (positiveEndChart (q i) (w + (σ i, 0)))) z = ∫ z in B i, ρ z := by
    have hpre : (· + ((σ i, 0) : ℝ × ℝ)) ⁻¹' (Ioo (σ i - R) (σ i + R) ×ˢ Ico 0 1) =
        Ioo (-R) R ×ˢ Ico 0 1 := by
      ext ⟨s, t⟩
      simp only [mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Ioo]
      exact and_congr_left' ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [setIntegral_floerEnergyDensity_image_positiveEndChart (hKH (q i)) (hH (q i)) (hHd (q i)) hu
      measurableSet_Ioo fun s hs ↦ max_lt_iff.2 ⟨by linarith [hs.1, hσT i],
        by linarith [hs.1, hs.2, hσR i]⟩, ← hpre]
    exact ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right
      (positiveEndHamiltonian H (q i)) (u ∘ positiveEndChart (q i)) (σ i) _
  simp only [hwin]
  rw [← integral_iUnion_fintype hBm hBB fun i ↦ hint.mono_set (hBS i),
    ← setIntegral_union hAB (.iUnion hBm) (hint.mono_set hAS) (hint.mono_set (iUnion_subset hBS))]
  exact setIntegral_mono_set hint
    (ae_restrict_of_forall_mem isOpen_thricePuncturedSphereReal.measurableSet hnn)
    (union_subset hAS (iUnion_subset hBS)).eventuallySubset

end Windows

namespace IsNondegenerate

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- The part of the pair of pants below the height `R` of every end is open. -/
private theorem isOpen_heights_lt (R : ℝ) :
    IsOpen {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R} := by
  have h : {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R} =
      ⋂ q : Puncture, thricePuncturedSphereReal ∩ (fun z : ℝ × ℝ ↦
        q.endSign * (q.endCoord (equivRealProdCLM.symm z)).re) ⁻¹' Iio R := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_Iio,
      fst_positiveEndCoord]
    exact ⟨fun h q ↦ ⟨h.1, h.2 q⟩, fun h ↦ ⟨(h .inf).1, fun q ↦ (h q).2⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun q ↦ isOpen_endSign_mul_re_endCoord_lt q R

/-- **Lower semicontinuity of the energy of pairs of pants, on truncations.** Let `uₙ` be smooth
solutions on `S = ℂ ∖ {0, 1}`, of integrable energy density, of the Floer equations of a family of
data at parameters `pₙ → p₀` in a compact window `C`, where the data are `C²` in the charts of the
closed manifold `M` over an open set `W ⊇ C × S` and tamed by `ω` over `C × S`. Suppose that
`uₙ → v` pointwise off a finite set `Z ⊆ S`, with `v` of finite energy, and that the points
`z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)`
converge to `m z` plus that of `v`. Then for every `a < ∫_S ρ(v) + ∑ m z` and all large `R`, the
energy of `uₙ` over the part of `S` below the height `R` of every end eventually exceeds `a`. -/
theorem eventually_eventually_lt_setIntegral_floerEnergyDensity_heights_lt
    (hω : ω.IsNondegenerate) {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ y ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) thricePuncturedSphereReal)
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)))
    {a : ℝ} (ha : a < (∫ y in thricePuncturedSphereReal,
      ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) + ∑ z ∈ Z, m z) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      a < ∫ y in {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y := by
  set S : ℝ → Set (ℝ × ℝ) := fun R ↦
    {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < R}
  have hmem (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ∀ᶠ R in atTop, z ∈ S R :=
    (eventually_all.2 fun q ↦ eventually_gt_atTop (positiveEndCoord q z).1).mono
      fun R hR ↦ ⟨hz, hR⟩
  have hSS (R : ℝ) : S R ⊆ thricePuncturedSphereReal := fun z hz ↦ hz.1
  have hU : ⋃ R, S R = thricePuncturedSphereReal :=
    (iUnion_subset hSS).antisymm fun z hz ↦ mem_iUnion.2 (hmem z hz).exists
  -- For large `R` the part `S R` contains `Z` and almost all the energy of `v`.
  have hv : Tendsto (fun R ↦ ∫ y in S R, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y) atTop
      (𝓝 (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y)) := by
    rw [← hU] at hintv ⊢
    exact tendsto_setIntegral_of_monotone (fun R ↦ (isOpen_heights_lt R).measurableSet)
      (fun _ _ h z hz ↦ ⟨hz.1, fun q ↦ (hz.2 q).trans_le h⟩) hintv
  filter_upwards [(hv.add_const (∑ z ∈ Z, m z)).eventually (lt_mem_nhds ha),
    (Finset.eventually_all Z).2 fun z hz ↦ hmem z (hZ hz)] with R haR hZR
  have hD := preimage_truncation_subset_thricePuncturedSphereReal R
  exact hω.eventually_lt_setIntegral_floerEnergyDensity hW hC (isCompact_preimage_truncation R)
    ((prod_mono subset_rfl hD).trans hCW) hJ hXs hXt (fun p hp z hz ↦ hJt p hp z (hD hz)) he he_inj
    (isOpen_heights_lt R)
    (fun z hz ↦ mem_preimage_truncation_iff.2 ⟨hz.1, fun q ↦ (hz.2 q).le⟩) hpC hp
    (fun n ↦ (hu n).mono (hSS R)) (fun n y hy ↦ hfl n y (hSS R hy))
    (fun n ↦ (hint n).mono_set (hSS R))
    (fun z hz ↦ hZR z hz) (fun y hy ↦ hlim y ⟨hSS R hy.1, hy.2⟩) hm haR

/-- Two different heights of the chains along the ends, at the same end, drift apart. -/
private theorem tendsto_abs_sub_atTop {k : Puncture → ℕ} {σ : ∀ q, Fin (k q) → ℕ → ℝ}
    (hσ : ∀ q i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop)
    {i j : Σ q, Fin (k q)} (hij : i ≠ j) (hq : i.1 = j.1) :
    Tendsto (fun n ↦ |σ i.1 i.2 n - σ j.1 j.2 n|) atTop atTop := by
  obtain ⟨q, i⟩ := i
  obtain ⟨r, j⟩ := j
  obtain rfl : q = r := hq
  rcases lt_or_gt_of_ne fun h : i = j ↦ hij (h ▸ rfl) with h | h
  · simp only [abs_sub_comm (σ q i _)]
    exact tendsto_abs_atTop_atTop.comp (hσ q i j h)
  · exact tendsto_abs_atTop_atTop.comp (hσ q j i h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Let `σₙ → ∞`. On every window `(-R, R) × ℝ`, the ends `z ↦ uₙ(φ'_q(z + (σₙ, 0)))` of solutions
on `S`, translated by `σₙ`, are eventually smooth solutions of the Floer equation of the end. -/
private theorem eventually_contMDiffOn_and_isComplexLinearMap_comp_positiveEndChart_add
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {H : Puncture → ℝ → M → ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {q : Puncture} {T₀ : ℝ}
    (hKH : ∀ n w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K n w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ n s t x, T₀ ≤ s → J n (positiveEndChart q (s, t)) x = Jq t x)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ u n (positiveEndChart q (z + (σ n, 0)))) (Ioo (-R) R ×ˢ univ) ∧
      ∀ z ∈ Ioo (-R) R ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (u n (positiveEndChart q (z + (σ n, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u n (positiveEndChart q (z + (σ n, 0)))) z).toLinearMap := by
  filter_upwards [hσ.eventually_ge_atTop (max T₀ 0 + R)] with n hn
  have hz (z : ℝ × ℝ) (hz : z ∈ Ioo (-R) R ×ˢ (univ : Set ℝ)) :
      T₀ ≤ z.1 + σ n ∧ positiveEndChart q (z + (σ n, 0)) ∈ thricePuncturedSphereReal :=
    ⟨by linarith [hz.1.1, le_max_left T₀ 0], positiveEndChart_mem_thricePuncturedSphereReal
      (by simp only [Prod.fst_add]; linarith [hz.1.1, le_max_right T₀ 0])⟩
  refine ⟨(hu n).comp ((contDiff_positiveEndChart q _).comp
    (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z h ↦ (hz z h).2, fun z h ↦ ?_⟩
  have hJz : J n (positiveEndChart q (z + (σ n, 0))) = Jq z.2 := by
    rw [show z + (σ n, 0) = (z.1 + σ n, z.2) by ext <;> simp]
    exact funext fun x ↦ hJe n _ z.2 x (hz z h).1
  have hfz := hfl n _ (hz z h).2
  rw [hJz] at hfz
  exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add (hKH n) hH hHd (σ n)
    (hz z h).1 (((hu n).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hz z h).2)).mdifferentiableAt (by simp)) hfz

/-- **The pieces of a broken pair of pants carry at most the energy of the solutions, all
together.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K_p`, `J_p` be a
family of Floer data on `S = ℂ ∖ {0, 1}`, `C²` in the charts of `M` over an open set `W ⊇ C × S` for
a compact window `C` of parameters and tamed by `ω` over `C × S`, which beyond the height `T₀` of
every end `q` is `H_q(t) dt` and `J_q(t)`, with `H_q` `C³` and of period one. Let `uₙ` be smooth
solutions on `S`, of integrable energy density, for the data at parameters `pₙ ∈ C`, `pₙ → p₀`, and
let `e : M → F` be an injective `C¹` map. Suppose that

* `uₙ → v` pointwise on `S` off a finite set `Z`, with `v` of finite energy, and the points
  `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)`
  converge to `m z` plus the energy of `v`;
* along every end `q` there are finitely many heights `σ q i n → ∞`, which drift apart, and maps
  `w q i` of period one in `t` and finite energy over a period, to which the ends translated by the
  heights, `z ↦ uₙ(φ'_q(z + (σ q i n, 0)))`, converge pointwise off the translates of a finite set
  `Zq q i ⊆ ℝ × [0, 1)`, whose points `z` carry masses `μ q i z` in the same sense.

Then the total energy
`∫_S ρ(v) + ∑_{z ∈ Z} m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{z ∈ Zq q i} μ q i z)` is at most
the lower limit of the energies of the `uₙ`: every smaller `a` is eventually less than
`∫_S ρ(uₙ)`. The inequality can be strict, since energy may be lost on the necks between the
pieces. -/
theorem eventually_lt_setIntegral_floerEnergyDensity_of_levels
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {H : Puncture → ℝ → M → ℝ}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n)) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal)
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y)))
    {k : Puncture → ℕ} {σ : ∀ q, Fin (k q) → ℕ → ℝ} (hσ : ∀ q i, Tendsto (σ q i) atTop atTop)
    (hσd : ∀ q i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop)
    {Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)}
    (hZq : ∀ q i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    {w : ∀ q, Fin (k q) → ℝ × ℝ → M} {μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ}
    (hwper : ∀ q i s t, w q i (s, t + 1) = w q i (s, t))
    (hwlim : ∀ q i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i},
      Tendsto (fun n ↦ e (u n (positiveEndChart q (y + (σ q i n, 0))))) atTop
        (𝓝 (e (w q i y))))
    (hintw : ∀ q i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1))
    (hμ : ∀ q i, ∀ z ∈ Zq q i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u n (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
      (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y)))
    {a : ℝ} (ha : a < (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z +
        ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z)) :
    ∀ᶠ n in atTop, a < ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) y := by
  -- The end structures are those of `J_{p 0}` along circles of `S`.
  have hJq r := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJt (hpC 0)
    ((contDiff_positiveEndChart r 2).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right one_pos))
    (positiveEndChart_add_one r _) fun t x ↦ hJe _ (hpC 0) r _ t x (le_max_left T₀ 1)
  have hHd r t : MDifferentiable I 𝓘(ℝ) (H r t) :=
    ((hHs r).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  -- Lower the energy of every piece a little, keeping the sum above `a`.
  set T : ℝ := (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z
  set Tq : (Σ q, Fin (k q)) → ℝ := fun i ↦ (∫ y in univ ×ˢ Ico 0 1,
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H i.1 w.2) (w i.1 i.2) y) +
      ∑ z ∈ Zq i.1 i.2, μ i.1 i.2 z
  have hcont : Continuous fun η : ℝ ↦ (T - η) + ∑ i, (Tq i - η) := by fun_prop
  have ha : a < T + ∑ i, Tq i := ha.trans_eq (congrArg (T + ·) (Fintype.sum_sigma Tq).symm)
  obtain ⟨η, haη, hη⟩ : ∃ η : ℝ, a < (T - η) + ∑ i, (Tq i - η) ∧ 0 < η :=
    (((hcont.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds ha)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and (eventually_mem_nhdsWithin)).exists
  -- On large windows, eventually every piece carries nearly its energy.
  have hcore := hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_heights_lt hW hC hCW hJ
    hXs hXt hJt he he_inj hpC hp hu hfl hint hZ hlim hintv hm (sub_lt_self T hη)
  have hlevel (i : Σ q, Fin (k q)) :=
    hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical
    (contMDiff_uncurry_positiveEndHamiltonian (hHs i.1))
    (periodic_positiveEndHamiltonian (hH i.1)) (hJq i.1).1 (hJq i.1).2.1 he he_inj
    (w := fun n z ↦ u n (positiveEndChart i.1 (z + (σ i.1 i.2 n, 0))))
    (eventually_contMDiffOn_and_isComplexLinearMap_comp_positiveEndChart_add
      (fun n ↦ hKH _ (hpC n) i.1) (fun n ↦ hJe _ (hpC n) i.1) (hH i.1) (hHd i.1) hu hfl
      (hσ i.1 i.2))
    (fun n s t ↦ by
      simp only [Prod.mk_add_mk, add_zero]
      exact congrArg (u n) (positiveEndChart_add_one i.1 (s + σ i.1 i.2 n) t))
    (hZq _ i.2) (hwper _ i.2) (hwlim _ i.2) (hintw _ i.2) (hμ _ i.2) (sub_lt_self (Tq i) hη)
  obtain ⟨R, hRc, hRl⟩ := (hcore.and (eventually_all.2 hlevel)).exists
  -- Eventually the windows are disjoint and lie above the truncation at the height `R`.
  filter_upwards [hRc, eventually_all.2 hRl,
    eventually_all.2 fun i : Σ q, Fin (k q) ↦ (hσ i.1 i.2).eventually_ge_atTop (T₀ + R),
    eventually_all.2 fun i : Σ q, Fin (k q) ↦ (hσ i.1 i.2).eventually_ge_atTop (2 * R),
    eventually_all.2 fun a : (Σ q, Fin (k q)) × (Σ q, Fin (k q)) ↦
      eventually_imp_distrib_left.2 fun hij ↦ eventually_imp_distrib_left.2 fun hq ↦
        (tendsto_abs_sub_atTop hσd (i := a.1) (j := a.2) hij hq).eventually_ge_atTop (2 * R)]
    with n hc hl hT h2 hd
  refine haη.trans_le ((add_le_add hc.le (Finset.sum_le_sum fun i _ ↦ (hl i).le)).trans ?_)
  exact setIntegral_add_sum_setIntegral_floerEnergyDensity_le (hKH _ (hpC n)) hH hHd
    ((hu n).mdifferentiableOn (by simp)) (fun z hz ↦ floerEnergyDensity_nonneg hω
      (hJt _ (hpC n) z hz _) (hfl n z hz)) (hint n) hT h2 (fun i j ↦ hd (i, j)) (fun z hz ↦ hz.1)
    fun z hz r ↦ (hz.2 r).le

end IsNondegenerate

end TauCeti.SmoothTwoForm
