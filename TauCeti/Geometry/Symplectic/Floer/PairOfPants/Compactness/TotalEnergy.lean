/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Offset
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Order.Filter.AtTopBot.Cluster

/-!
# The total energy of a broken Floer pair of pants

Floer solutions `uₙ` on the pair of pants `S = ℂ ∖ {0, 1}` in a closed manifold `M`, for data which
are cylindrical on the ends, converge along a subsequence to a broken configuration: a solution
`v` on `S`, a chain of Floer cylinders `w q i` along every end `q`, seen from heights `σ q i n → ∞`
which drift apart, and sphere bubbles at finitely many points `z` of all these pieces, which carry
masses, the energies of the `uₙ` lost there. The data may depend on a parameter, and so may the
position of the output end: it is read in its end chart recentred at a real number `b_p` with
`|b_p| ≤ 1` (`TauCeti.Floer.endOffset`), as for the input-exchange family, or at `0`.
Each piece with its bubbles carries at most the energy of the `uₙ`. This file shows that all of
them together do:

`∫_S ρ(v) + ∑ m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z) ≤ liminf ∫_S ρ(uₙ)`.

The statement assumes only pointwise convergence to the pieces and the limits defining the masses
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels`).

For the proof, cut `S` at a height `R` of every end, and take the windows of heights
`(σ q i n - R, σ q i n + R)` on the ends.

* For large `n` the windows are disjoint from each other and from the truncation of `S`, since a
  point beyond the height `R + 1` of the recentred output end lies beyond the height `R` of the
  output end. Their energies in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`),
  moved by the offsets of the ends, are those of the images, so the energies of all these parts of
  `uₙ` add up to at most the energy of `uₙ`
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

/-- The energy of a translated end `z ↦ u(φ'_q(z + (σ, 0)) + v)` over the window
`(-R, R) × [0, 1)`, for the end Hamiltonian `H'_q(t) dt`, is the energy of `u` over the image of the
window of heights `(σ - R, σ + R)`, if `K`, read at `w + v`, is `H_q(t) dt` beyond `T₀ ≤ σ - R`. -/
private theorem setIntegral_floerEnergyDensity_window_eq {q : Puncture} {v : ℝ × ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K (w + equivRealProdCLM.symm v) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {u : ℝ × ℝ → M} {σ R : ℝ}
    (hσ : T₀ + R ≤ σ) (hu : ∀ ζ ∈ Ioo (σ - R) (σ + R) ×ˢ Ico (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q ζ + v)) :
    ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun w ↦ u (positiveEndChart q (w + (σ, 0)) + v)) z =
      ∫ z in (fun ζ ↦ positiveEndChart q ζ + v) '' (Ioo (σ - R) (σ + R) ×ˢ Ico 0 1),
        ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z := by
  rw [setIntegral_floerEnergyDensity_image_positiveEndChart_add hKH hH hHd hu
    (measurableSet_Ioo.prod measurableSet_Ico) (t₀ := 0)
    fun ζ hζ ↦ ⟨(by linarith [hζ.1.1] : T₀ ≤ ζ.1), by simpa using hζ.2⟩]
  exact ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right_Ioo
    (positiveEndHamiltonian H q) (fun ζ ↦ u (positiveEndChart q ζ + v)) σ R _

/-- **The energies of a truncation and of disjoint windows on the ends add up to at most the
energy.** Let `K` be a perturbation on `S = ℂ ∖ {0, 1}` which is `H_q(t) dt` beyond the height `T₀`
of every end `q`, the output end being recentred at a real number `b` with `|b| ≤ 1`
(`TauCeti.Floer.endOffset`), and let `u` be a map with nonnegative integrable energy density. Let
`A ⊆ S` lie below the height `R` of every end in its usual position, and let `σ i` be finitely
many heights of the ends `q i` moved by their offsets, at least `T₀ + R` and `2 R + 1`, those at
the same end at distance at least `2 R` from each other. (Since `|b| ≤ 1`, the heights `≥ 2 R + 1`
of the recentred output end lie above the height `R` of the output end in its usual position.) Then
the energy of `u` over `A` and the energies over `(-R, R) × [0, 1)` of the moved ends
`z ↦ u(φ'_{q i}(z + (σ i, 0)) + endOffset b (q i))` add up to at most the energy of `u` over `S`. -/
theorem setIntegral_add_sum_setIntegral_floerEnergyDensity_le
    {b : ℝ} (hb : |b| ≤ 1)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K (w + equivRealProdCLM.symm (endOffset b q)) x =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHd : ∀ q t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℝ × ℝ → M} (hu : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal)
    (hnn : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    {ι : Type*} [Fintype ι] {q : ι → Puncture} {σ : ι → ℝ} {R : ℝ}
    (hσT : ∀ i, T₀ + R ≤ σ i) (hσR : ∀ i, 2 * R + 1 ≤ σ i)
    (hσ : ∀ i j, i ≠ j → q i = q j → 2 * R ≤ |σ i - σ j|) {A : Set (ℝ × ℝ)}
    (hAS : A ⊆ thricePuncturedSphereReal)
    (hAR : ∀ z ∈ A, ∀ r, (positiveEndCoord r z).1 ≤ R) :
    (∫ z in A, ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) +
      ∑ i, ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H (q i) w.2)
        (fun w ↦ u (positiveEndChart (q i) (w + (σ i, 0)) + endOffset b (q i))) z ≤
      ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z := by
  set ρ := ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u
  -- The windows, as subsets `B i` of `S`, and the heights of their points.
  set B : ι → Set (ℝ × ℝ) := fun i ↦
    (fun ζ ↦ positiveEndChart (q i) ζ + endOffset b (q i)) '' (Ioo (σ i - R) (σ i + R) ×ˢ Ico 0 1)
  have hBσ (i : ι) (z : ℝ × ℝ) (hz : z ∈ B i) :
      (positiveEndCoord (q i) (z - endOffset b (q i))).1 ∈ Ioo (σ i - R) (σ i + R) := by
    obtain ⟨ζ, hζ, rfl⟩ := hz
    simpa using hζ.1
  -- In the usual position of the ends, the windows still lie above the height `R`.
  have hBR (i : ι) (z : ℝ × ℝ) (hz : z ∈ B i) : 0 < R ∧ R < (positiveEndCoord (q i) z).1 := by
    have h := hBσ i z hz
    have hR : 0 < R := by linarith [h.1, h.2]
    exact ⟨hR, lt_fst_positiveEndCoord_of_add_one_lt_sub_endOffset hR.le hb
      (by linarith [h.1, hσR i])⟩
  have hBS (i : ι) : B i ⊆ thricePuncturedSphereReal := fun z hz ↦
    mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (q := q i)
      ((hBR i z hz).1.trans (hBR i z hz).2)
  have hBm (i : ι) : MeasurableSet (B i) :=
    (measurableSet_Ioo.prod measurableSet_Ico).image_of_continuousOn_injOn
      ((contDiff_positiveEndChart (q i) 0).continuous.add continuous_const).continuousOn
      ((add_left_injective _).comp_injOn ((injOn_positiveEndChart (q i) 0).mono
        (prod_mono (subset_univ _) (by rw [zero_add]))))
  have hBB : Pairwise (Disjoint on B) := fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦ by
    by_cases hq : q i = q j
    · have h₁ := hBσ i z hi
      have h₂ := hBσ j z hj
      rw [← hq] at h₂
      exact (hσ i j hij hq).not_gt (abs_sub_lt_iff.2 ⟨by linarith [h₁.1, h₂.2],
        by linarith [h₁.2, h₂.1]⟩)
    · have h₁ := hBR i z hi
      linarith [fst_positiveEndCoord_nonpos_of_ne hq (h₁.1.trans h₁.2), hBR j z hj]
  have hAB : Disjoint A (⋃ i, B i) := Set.disjoint_left.2 fun z hz hzB ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzB
    exact (hAR z hz (q i)).not_gt (hBR i z hi).2
  -- The energy of the translated end over the window is the energy of `u` over its image.
  have hwin (i : ι) := setIntegral_floerEnergyDensity_window_eq (ω := ω) (hKH (q i)) (hH (q i))
    (hHd (q i)) (hσT i) fun ζ hζ ↦ hu.mdifferentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hBS i (mem_image_of_mem _ hζ)))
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
    exact tendsto_setIntegral_of_monotone
      (fun R ↦ (isOpen_setOf_forall_fst_positiveEndCoord_lt R).measurableSet)
      (fun _ _ h z hz ↦ ⟨hz.1, fun q ↦ (hz.2 q).trans_le h⟩) hintv
  filter_upwards [(hv.add_const (∑ z ∈ Z, m z)).eventually (lt_mem_nhds ha),
    (Finset.eventually_all Z).2 fun z hz ↦ hmem z (hZ hz)] with R haR hZR
  have hD := preimage_truncation_subset_thricePuncturedSphereReal R
  exact hω.eventually_lt_setIntegral_floerEnergyDensity hW hC (isCompact_preimage_truncation R)
    ((prod_mono subset_rfl hD).trans hCW) hJ hXs hXt (fun p hp z hz ↦ hJt p hp z (hD hz)) he he_inj
    (isOpen_setOf_forall_fst_positiveEndCoord_lt R)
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
  exact tendsto_abs_sub_atTop_of_ne (hσ q) fun h ↦ hij (congrArg (Sigma.mk q) h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Let `σₙ → ∞`. On every window `(-R, R) × ℝ`, the recentred ends
`z ↦ uₙ(φ'_q(z + (σₙ, 0)) + vₙ)` of solutions on `S`, translated by `σₙ`, are eventually smooth
solutions of the Floer equation of the end. -/
private theorem eventually_contMDiffOn_and_isComplexLinearMap_comp_positiveEndChart_add
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {H : Puncture → ℝ → M → ℝ} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {q : Puncture} {T₀ : ℝ} {v : ℕ → ℝ × ℝ}
    (hvS : ∀ n (ζ : ℝ × ℝ), 0 < ζ.1 →
      positiveEndChart q ζ + v n ∈ thricePuncturedSphereReal)
    (hKH : ∀ n w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K n (w + equivRealProdCLM.symm (v n)) x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ n s t x, T₀ ≤ s → J n (positiveEndChart q (s, t) + v n) x = Jq t x)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ K n (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K n (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
        (fun z ↦ u n (positiveEndChart q (z + (σ n, 0)) + v n)) (Ioo (-R) R ×ˢ univ) ∧
      ∀ z ∈ Ioo (-R) R ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (u n (positiveEndChart q (z + (σ n, 0)) + v n)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u n (positiveEndChart q (z + (σ n, 0)) + v n)) z).toLinearMap := by
  filter_upwards [hσ.eventually_ge_atTop (max T₀ 1 + R)] with n hn
  have hz (z : ℝ × ℝ) (hz : z ∈ Ioo (-R) R ×ˢ (univ : Set ℝ)) : max T₀ 1 ≤ z.1 + σ n := by
    linarith [hz.1.1]
  have hzS (z : ℝ × ℝ) (h : z ∈ Ioo (-R) R ×ˢ (univ : Set ℝ)) :
      positiveEndChart q (z + (σ n, 0)) + v n ∈ thricePuncturedSphereReal :=
    hvS n _ (zero_lt_one.trans_le ((le_max_right T₀ 1).trans (hz z h)))
  refine ⟨(hu n).comp (((contDiff_positiveEndChart q _).comp
    (contDiff_id.add contDiff_const)).add contDiff_const).contMDiff.contMDiffOn hzS, fun z h ↦ ?_⟩
  have hT : T₀ ≤ z.1 + σ n := (le_max_left T₀ 1).trans (hz z h)
  -- Read at `w + v n`, the datum and the solution are cylindrical on the end in its usual position.
  have hd := ((hu n).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
    (hzS z h))).mdifferentiableAt (by simp)
  have hf := hfl n _ (hzS z h)
  have hJz : J n (positiveEndChart q (z + (σ n, 0)) + v n) = Jq z.2 := by
    funext x
    rw [← hJe n (z.1 + σ n) z.2 x hT, show (z.1 + σ n, z.2) = z + (σ n, 0) from
      Prod.ext rfl (add_zero _).symm]
  rw [hJz, ← ω.perturbedMFDeriv_comp_add_right] at hf
  simp only [map_add] at hf
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := fun w ↦ K n (w + equivRealProdCLM.symm (v n))) (u := fun z ↦ u n (z + v n)) (hKH n) hH
    hHd (σ n) hT
    (hd.comp (positiveEndChart q (z + (σ n, 0)))
      (differentiableAt_id.add_const (v n)).mdifferentiableAt) hf

/-- **The pieces of a broken pair of pants carry at most the energy of the solutions, all
together.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K_p`, `J_p` be a
family of Floer data on `S = ℂ ∖ {0, 1}`, `C²` in the charts of `M` over an open set `W ⊇ C × S` for
a compact window `C` of parameters and tamed by `ω` over `C × S`, which beyond the height `T₀` of
every end `q` is `H_q(t) dt` and `J_q(t)`, with `H_q` `C³` and of period one; the output end is
recentred at a real number `b_p` with `|b_p| ≤ 1`, which may depend on the parameter
(`TauCeti.Floer.endOffset`). Let `uₙ` be smooth
solutions on `S`, of integrable energy density, for the data at parameters `pₙ ∈ C`, `pₙ → p₀`, and
let `e : M → F` be an injective `C¹` map. Suppose that

* `uₙ → v` pointwise on `S` off a finite set `Z`, with `v` of finite energy, and the points
  `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)`
  converge to `m z` plus the energy of `v`;
* along every end `q` there are finitely many heights `σ q i n → ∞`, which drift apart, and maps
  `w q i` of period one in `t` and finite energy over a period, to which the ends translated by the
  heights, `z ↦ uₙ(φ'_q(z + (σ q i n, 0)) + endOffset b_{pₙ} q)`, converge pointwise off the
  translates of a finite set `Zq q i ⊆ ℝ × [0, 1)`, whose points `z` carry masses
  `μ q i z` in the same sense.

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
    {b : P → ℝ} (hb : ∀ p ∈ C, |b p| ≤ 1)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p (w + equivRealProdCLM.symm (endOffset (b p) q)) x =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s →
      J p (positiveEndChart q (s, t) + endOffset (b p) q) x = Jq q t x)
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
      Tendsto (fun n ↦ e (u n (positiveEndChart q (y + (σ q i n, 0)) + endOffset (b (p n)) q)))
        atTop (𝓝 (e (w q i y))))
    (hintw : ∀ q i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1))
    (hμ : ∀ q i, ∀ z ∈ Zq q i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u n (positiveEndChart q (w + (σ q i n, 0)) + endOffset (b (p n)) q)) y) atTop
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
  have hbS n q (ζ : ℝ × ℝ) := positiveEndChart_add_endOffset_mem le_rfl
    (by simpa using hb _ (hpC n)) q (ζ := ζ)
  -- The end structures are those of `J_{p 0}` along circles of `S`.
  have hJq r := contDiffOn_and_tames_and_periodic_of_comp hω hCW hJ hJt (hpC 0)
    (((contDiff_positiveEndChart r 2).comp (contDiff_const.prodMk contDiff_id)).add contDiff_const)
    (fun t ↦ hbS 0 r _ (lt_max_of_lt_right one_pos)) (fun t ↦ congrArg (· + _)
      (positiveEndChart_add_one r _ t)) fun t x ↦ hJe _ (hpC 0) r _ t x (le_max_left T₀ 1)
  have hHd r t : MDifferentiable I 𝓘(ℝ) (H r t) :=
    ((hHs r).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  -- Lower the energy of every piece a little, keeping the sum above `a`.
  set T : ℝ := (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z
  set Tq : (Σ q, Fin (k q)) → ℝ := fun i ↦ (∫ y in univ ×ˢ Ico 0 1,
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H i.1 w.2) (w i.1 i.2) y) +
      ∑ z ∈ Zq i.1 i.2, μ i.1 i.2 z
  have ha : a < T + ∑ i, Tq i := ha.trans_eq (congrArg (T + ·) (Fintype.sum_sigma Tq).symm)
  obtain ⟨η, haη, hη⟩ : ∃ η : ℝ, a < (T - η) + ∑ i, (Tq i - η) ∧ 0 < η :=
    ((((by fun_prop : Continuous fun η : ℝ ↦ (T - η) + ∑ i, (Tq i - η)).tendsto' 0 _
      (by simp)).eventually (lt_mem_nhds ha)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)) |>.and
        eventually_mem_nhdsWithin).exists
  -- On large windows, eventually every piece carries nearly its energy.
  have hcore := hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_heights_lt hW hC hCW hJ
    hXs hXt hJt he he_inj hpC hp hu hfl hint hZ hlim hintv hm (sub_lt_self T hη)
  have hlevel (i : Σ q, Fin (k q)) :=
    hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical
    (contMDiff_uncurry_positiveEndHamiltonian (hHs i.1))
    (periodic_positiveEndHamiltonian (hH i.1)) (hJq i.1).1 (hJq i.1).2.1 he he_inj
    (w := fun n z ↦ u n (positiveEndChart i.1 (z + (σ i.1 i.2 n, 0)) + endOffset (b (p n)) i.1))
    (eventually_contMDiffOn_and_isComplexLinearMap_comp_positiveEndChart_add
      (fun n ↦ hbS n i.1) (fun n ↦ hKH _ (hpC n) i.1) (fun n ↦ hJe _ (hpC n) i.1) (hH i.1)
      (hHd i.1) hu hfl (hσ i.1 i.2))
    (fun n s t ↦ congrArg (fun z ↦ u n (z + _))
      (by simpa using positiveEndChart_add_one i.1 (s + σ i.1 i.2 n) t))
    (hZq _ i.2) (hwper _ i.2) (hwlim _ i.2) (hintw _ i.2) (hμ _ i.2) (sub_lt_self (Tq i) hη)
  obtain ⟨R, hRc, hRl⟩ := (hcore.and (eventually_all.2 hlevel)).exists
  -- Eventually the windows are disjoint and lie above the truncation at the height `R`.
  filter_upwards [hRc, eventually_all.2 hRl,
    eventually_all.2 fun i : Σ q, Fin (k q) ↦
      (hσ i.1 i.2).eventually_ge_atTop (max (T₀ + R) (2 * R + 1)),
    eventually_all.2 fun a : (Σ q, Fin (k q)) × (Σ q, Fin (k q)) ↦
      eventually_imp_distrib_left.2 fun hij ↦ eventually_imp_distrib_left.2 fun hq ↦
        (tendsto_abs_sub_atTop hσd (i := a.1) (j := a.2) hij hq).eventually_ge_atTop (2 * R)]
    with n hc hl hσR hd
  refine haη.trans_le ((add_le_add hc.le (Finset.sum_le_sum fun i _ ↦ (hl i).le)).trans ?_)
  exact setIntegral_add_sum_setIntegral_floerEnergyDensity_le (hb _ (hpC n)) (hKH _ (hpC n)) hH hHd
    ((hu n).mdifferentiableOn (by simp))
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hJt _ (hpC n) z hz _) (hfl n z hz)) (hint n)
    (fun i ↦ (max_le_iff.1 (hσR i)).1) (fun i ↦ (max_le_iff.1 (hσR i)).2) (fun i j ↦ hd (i, j))
    (fun z hz ↦ hz.1) fun z hz r ↦ (hz.2 r).le

end IsNondegenerate

end TauCeti.SmoothTwoForm
