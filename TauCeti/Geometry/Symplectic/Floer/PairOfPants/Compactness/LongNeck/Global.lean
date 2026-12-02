/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact

/-!
# Compactness at the long-neck end of the capped comparison family on the whole pair of pants

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants and three PSS planes. In a closed manifold `M`, compactness at this end is known on
one compact window of a truncation `S_T` of the pair of pants at a time, for parameters with
`T ≤ Rₖ + 1`
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation`,
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`). Its threshold
depends on the window, so it does not give convergence on all of `S`.

This file proves compactness on the whole pair of pants
(`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): for parameters `Rₖ → ∞` and solutions of
symplectic area at most `A`, there are a threshold `δ > 0` depending only on the data, a
subsequence and a finite set `Z ⊆ S` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` such that the solutions
converge on `S \ Z`, energy at least `δ` concentrates at every point of `Z`, and the energy
densities of the pair of pants are eventually bounded near every other point.

As for the pair of pants itself
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global`), `S` is covered by countably
many windows whose thresholds are bounded below, and the windows are glued by the diagonal
argument (`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`).

* **The core.** The points of `S` whose signed longitudinal coordinate on every end is below `4`
  lie in the truncation `S_4`, where compactness on a window applies once `4 ≤ Rₖ + 1`.
* **The ends.** On each end `q`, the images of the end windows `endWindow 2 b` under
  `y ↦ φ'_q(y + (m, 0))`, for `m ∈ ℕ`. Each lies in some truncation `S_T`. Once `T ≤ Rₖ + 1`, the
  solutions there solve the pair-of-pants equation for the capped structure, which on the end is
  the end structure `J_q(±t)`, so the translated ends `z ↦ uₖ(φ'_q(z + (m, 0)))` solve the
  cylindrical Floer equation of the end on the window. The threshold of compactness for that
  equation on a fixed window
  (`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian`)
  does not depend on `m`.

Each window needs `Rₖ` large, which `Rₖ → ∞` gives along every subsequence after discarding
finitely many terms. The energy measures of the diagonal argument are those of the comparison
family on `S`, whose total is at most `A + 2 (B₀ + B₁ + B_∞)` by the energy identity of the family.
Near every point of `S` the energy densities of the comparison family and of the pair of pants
agree once `Rₖ` is large, so the concentration of energy found on the windows for the pair of
pants is concentration for the comparison family.

The limit on `S` is where the breaking of the comparison family at its long-neck end is found:
the regularity of the limit, the Floer cylinders breaking off along the three necks, the
cylindrical ends of the PSS planes below their caps and the bubbles at the points of `Z` are not
treated here.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants`:
  compactness at the long-neck end of the capped comparison family on the whole pair of pants, in a
  closed manifold, off finitely many bubbling points.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain) and Section 12.1 (the PSS
  isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold ENNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-! ### The windows of the pair of pants -/

/-- The windows covering the pair of pants `S`: the core, the points of `S` whose signed
longitudinal coordinate on every end is below `4`, and on each end `q` the images of the end
windows `endWindow 2 b` under `y ↦ φ'_q(y + (m, 0))`, for `m ∈ ℕ`. -/
private noncomputable def window : Option (Puncture × ℕ × Bool) → Set (ℝ × ℝ)
  | none => {z | z ∈ thricePuncturedSphereReal ∧ ∀ q, (positiveEndCoord q z).1 < 4}
  | some (q, m, b) => (fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' endWindow 2 b

private theorem isOpen_window (i : Option (Puncture × ℕ × Bool)) : IsOpen (window i) := by
  rcases i with _ | ⟨q, m, b⟩
  · refine isOpen_iff_mem_nhds.2 fun z ⟨hzS, hz⟩ ↦ ?_
    exact (isOpen_thricePuncturedSphereReal.eventually_mem hzS).and
      (eventually_all.2 fun q ↦ (continuousAt_fst_positiveEndCoord q (Puncture.ne_endCenter
        (mem_thricePuncturedSphereReal_iff.1 hzS) q)).eventually_lt continuousAt_const (hz q))
  · exact ((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight ((m : ℝ), (0 : ℝ))).isOpenMap)
      _ (isOpen_endWindow 2 b)

/-- The translated end windows lie beyond `2` in a band of angular width one. -/
private theorem endWindow_add_mem (m : ℕ) {b : Bool} {y : ℝ × ℝ} (hy : y ∈ endWindow 2 b) :
    y + ((m : ℝ), 0) ∈ Ioi (max 2 0) ×ˢ
      Ioo ((bif b then 1 / 2 else 0) - 1 / 2) ((bif b then 1 / 2 else 0) - 1 / 2 + 1) :=
  endWindow_add_mem_Ioi_prod_Ioo (max_le le_rfl zero_le_two) (Nat.cast_nonneg m) hy

/-- The windows cover `S`. -/
private theorem iUnion_window : ⋃ i, window i = thricePuncturedSphereReal := by
  refine subset_antisymm (iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_
  · rcases i with _ | ⟨q, m, b⟩
    · exact fun z hz ↦ hz.1
    · rintro _ ⟨y, hy, rfl⟩
      exact positiveEndChart_mem_thricePuncturedSphereReal
        (zero_lt_two.trans_le (le_max_left _ _) |>.trans (endWindow_add_mem m hy).1)
  by_cases hc : ∀ q, (positiveEndCoord q z).1 < 4
  · exact mem_iUnion.2 ⟨none, hz, hc⟩
  push Not at hc
  obtain ⟨q, hq⟩ := hc
  obtain ⟨m, b, hm⟩ := exists_mem_image_positiveEndChart_add (T := 2)
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) (by norm_num [hq])
  exact mem_iUnion.2 ⟨some (q, m, b), hm⟩

/-- Each window lies in a compact part of `S`. -/
private theorem exists_isCompact_window_subset (i : Option (Puncture × ℕ × Bool)) :
    ∃ D, IsCompact D ∧ D ⊆ thricePuncturedSphereReal ∧ window i ⊆ D := by
  rcases i with _ | ⟨q, m, b⟩
  · exact ⟨_, isCompact_preimage_truncation 4,
      preimage_truncation_subset_thricePuncturedSphereReal 4,
      subset_preimage_truncation_of_isOpen (isOpen_window none) fun z hz q ↦ (hz.2 q).le⟩
  · set D' : Set (ℝ × ℝ) := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
      ((bif b then 1 / 2 else 0) + 2 / 5)
    refine ⟨(fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))) '' D',
      (isCompact_Icc.prod isCompact_Icc).image ((contDiff_positiveEndChart q 0).continuous.comp
        (continuous_id.add continuous_const)), ?_, image_mono (endWindow_subset_Icc_prod_Icc 2 b)⟩
    rintro _ ⟨y, hy, rfl⟩
    refine positiveEndChart_mem_thricePuncturedSphereReal ?_
    have h := (endWindow_closed_subset_Ioi_prod_Ioo (T' := 0) zero_le_two b hy).1
    simp only [mem_Ioi] at h
    simp only [Prod.fst_add]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- A compact part of `S` lies in a truncation `S_T`. -/
private theorem exists_subset_preimage_truncation {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal) :
    ∃ T, D ⊆ equivRealProdCLM.symm ⁻¹' truncation T := by
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (hD.image equivRealProdCLM.symm.continuous)
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_thricePuncturedSphereReal_iff.1 (hDS hz))
  exact ⟨T, fun z hz ↦ interior_subset (s := truncation T) (hT ⟨z, hz, rfl⟩)⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- On the part `2 ≤ ±s ≤ T + 2` of the end `q`, read in its positive end chart, the capped
structure with neck length `T` is the end structure `J_q(±t)`. -/
private theorem cappedAlmostComplex_positiveEndChart (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) {q : Puncture} (hJp : Periodic (J q) 1) {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : ζ.1 ∈ Icc 2 (T + 2)) :
    h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm (positiveEndChart q ζ)) =
      J q (q.endSign * ζ.2) := by
  obtain ⟨s, t⟩ := ζ
  rw [positiveEndChart_mk, equivRealProdCLM_symm_endChart]
  refine (h₀.cappedAlmostComplex_cylindricalEndLift_of_mem_Icc J hJ hJp le_rfl ?_).trans ?_
  · simpa [Complex.equivRealProdCLM_symm_apply, ← mul_assoc] using hζ
  · simp [Complex.equivRealProdCLM_symm_apply]

/-- A point of the truncation `S_T` read in the positive end chart of an end lies at most `T` out
along it. -/
private theorem fst_le_of_mem_truncation {q : Puncture} {ζ : ℝ × ℝ} {T : ℝ}
    (h : equivRealProdCLM.symm (positiveEndChart q ζ) ∈ truncation T) : ζ.1 ≤ T := by
  have h' := (mem_truncation.1 h).2.2 q
  rwa [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart] at h'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentration for the pair-of-pants data is concentration for the comparison family.**
Along parameters `Rₖ → ∞`, the energy densities of the comparison family and of the pair of pants
agree near every point of `S` once `Rₖ` is large, so energy concentrating at a point of `S` for
the pair-of-pants data concentrates there for the comparison family. -/
private theorem eventually_le_withDensity_cappedComparison {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hR : Tendsto R atTop atTop) (hR2 : ∀ k, 2 ≤ R k) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) {c : ℝ≥0∞}
    (h : ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y)) N) :
    ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
        (u (φ n)) y)) N := by
  -- `z` is an interior point of a truncation `S_T`, where the two densities agree once
  -- `T ≤ R + 1`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation
    (isCompact_singleton (x := equivRealProdCLM.symm z))
    (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hz))
  have hW : equivRealProdCLM.symm ⁻¹' interior (truncation T) ∈ 𝓝 z :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl)
  intro N hN
  have hB : interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ∈ 𝓝 z :=
    interior_mem_nhds.2 (inter_mem hN hW)
  filter_upwards [h _ hB, (hR.comp hφ).eventually_ge_atTop (T - 1)] with n hn hRn
  refine hn.trans (Eq.trans_le ?_ (measure_mono (interior_subset.trans inter_subset_left :
    interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation T)) ⊆ N)))
  rw [withDensity_apply _ isOpen_interior.measurableSet,
    withDensity_apply _ isOpen_interior.measurableSet]
  refine setLIntegral_congr_fun isOpen_interior.measurableSet fun y hy ↦ ?_
  rw [ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 _)
    (by simp only [comp_apply] at hRn; linarith)
    (interior_subset (interior_subset hy).2) (u (φ n))]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of a member of the comparison family.** A solution of symplectic area at most `A`
has nonnegative energy density and energy at most `A + 2 (B₀ + B₁ + B_∞)` over every part of the
plane. -/
private theorem floerEnergyDensity_nonneg_and_setLIntegral_le (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A : ℝ} (hR : 0 ≤ R)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hint : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u))
    (hcurv : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ∧
      0 ≤ A + 2 * ∑ q, B q ∧ ∀ s, ∫⁻ z in s, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal (A + 2 * ∑ q, B q) := by
  have h0 (z : ℝ × ℝ) := floerEnergyDensity_nonneg hω
    (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl z)
  have hle := hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB hR (hu.of_le (by norm_num))
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) hfl hint
    hcurv harea univ
  rw [Measure.restrict_univ] at hle
  refine ⟨h0, (integral_nonneg h0).trans hle, fun s ↦ (setLIntegral_le_lintegral s _).trans ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ h0)]
  exact ENNReal.ofReal_le_ofReal hle

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends solve the equation of the end.** At a point `φ'_q(z + (m, 0))` of the end
`q` beyond `2` and inside a truncation `S_T` with `T ≤ R + 1`, a solution `u` of the comparison
family at the parameter `R ≥ 2` solves the pair-of-pants equation for the capped structure, which
is the end structure `J_q(±t)` there. So the translated end `z ↦ u(φ'_q(z + (m, 0)))` solves the
cylindrical Floer equation of the end at `z`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) {q : Puncture} (hJp : Periodic (J q) 1)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) {R T m : ℝ} (hR : 2 ≤ R)
    (hRT : T ≤ R + 1) {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + m)
    (hzT : equivRealProdCLM.symm (positiveEndChart q (z + (m, 0))) ∈ truncation T)
    {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (m, 0))))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm
        (positiveEndChart q (z + (m, 0))))).almostComplexStructureAt
          (u (positiveEndChart q (z + (m, 0)))))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q (z + (m, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (m, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (m, 0)))) z).toLinearMap := by
  have hle : z.1 + m ≤ T := by simpa using fst_le_of_mem_truncation hzT
  have h := ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation h₀ hR
    hRT hzT hfl
  rw [cappedAlmostComplex_positiveEndChart h₀ hJ hJp ⟨by simpa using h2,
    by simp only [Prod.fst_add]; linarith⟩, Prod.snd_add, add_zero] at h
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH hHd m h2 hu h

omit [I.Boundaryless] [CompactSpace M] in
/-- **The translated ends of a member of the comparison family.** Let `u` be a solution for the
parameter `R ≥ 2` of symplectic area at most `A`, and let the window `φ'_q(endWindow 2 b + (m, 0))`
of the end `q` lie in a truncation `S_T` with `T ≤ R + 1`. Then the translated end
`z ↦ u(φ'_q(z + (m, 0)))` is a `C³` solution on `endWindow 2 b` of the cylindrical Floer equation
of the end `q` for the structures `J_q(±t)`, with integrable energy density and energy at most
`A + 2 (B₀ + B₁ + B_∞)`. -/
private theorem contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A T : ℝ} (hR : 2 ≤ R) (hRT : T ≤ R + 1)
    {q : Puncture} {m : ℕ} {b : Bool}
    (hT : window (some (q, m, b)) ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hint : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u))
    (hcurv : Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) z (u z))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
        (endWindow 2 b) ∧
      (∀ z ∈ endWindow 2 b, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J q (q.endSign * z.2)).almostComplexStructureAt
          (u (positiveEndChart q (z + ((m : ℝ), 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))) (endWindow 2 b) ∧
      ∫ z in endWindow 2 b, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z ≤ A + 2 * ∑ q, B q := by
  have hg : ContDiff ℝ 3 fun y : ℝ × ℝ ↦ positiveEndChart q (y + ((m : ℝ), 0)) :=
    (contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    ((hHs q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hud : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u := hu.mdifferentiable (by norm_num)
  have hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
      (endWindow 2 b) := (hu.comp hg.contMDiff).contMDiffOn
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :=
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison h₀ hJ (hJp q)
      (hH q) hHd hR hRT (by simpa using (le_max_left (2 : ℝ) 0).trans (endWindow_add_mem m hz).1.le)
      (hT ⟨z, hz, rfl⟩) (hud _) (hfl _)
  -- The energy of the translated end is the energy of the solution over the window.
  have hE := floerEnergyDensity_nonneg_and_setLIntegral_le hω h₀ hJ hH hHs hB (by linarith) hu hfl
    hint hcurv harea
  have hlin : ∫⁻ z in endWindow 2 b, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z) ≤
        ENNReal.ofReal (A + 2 * ∑ q, B q) := by
    rw [SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
      (K := pairOfPantsPerturbation H) (T₀ := 2) q
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q) hHd
      hud.mdifferentiableOn (m : ℝ) (isOpen_endWindow 2 b).measurableSet
      fun z hz ↦ endWindow_add_mem m hz]
    refine (setLIntegral_congr_fun (isOpen_window (some (q, m, b))).measurableSet
      fun y hy ↦ ?_).trans_le (hE.2.2 _)
    rw [ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation hR hRT (hT hy) u]
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M))
        (endWindow 2 b ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun (w : ℝ × ℝ) x ↦ positiveEndHamiltonian H q w.2 x) :=
    ((contMDiff_uncurry_positiveEndHamiltonian (hHs q)).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by norm_num)
  obtain ⟨hint', hE'⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le
    (isOpen_endWindow 2 b) (isOpen_endWindow 2 b).measurableSet subset_rfl
    (hwC.of_le (by norm_num)) (hX contMDiff_const) (hX hH')
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ q _) _) (hfl' z hz)) hE.2.1 hlin
  exact ⟨hwC, hfl', hint', hE'⟩

omit [I.Boundaryless] in
/-- **The data of an end.** The end structures `J_q(t)` are `C²` in the charts of `M` and tame; by
compactness of `M` and periodicity in `t` they are uniformly tame with respect to `e`, and the
pushforwards through `e` of the Hamiltonian vector fields of the end Hamiltonian `H'_q` are
bounded. -/
private theorem exists_pos_endData (hω : ω.IsNondegenerate) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (q : Puncture) :
    (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun t ↦ (J q t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames ((J q t).almostComplexStructureAt x)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v ((J q t).almostComplexStructureAt x v)) ∧
      ∃ L, ∀ t x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L := by
  have hJq (α : M) : ContDiffOn ℝ 2
      (almostComplexInChartAt I α fun t ↦ (J q t).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ (hJs q).contMDiffAt) α
  have hJt (t : ℝ) (x : M) := hω.tames_iff.1 (hJ q t) x
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z : ℝ × ℝ ↦ (J q z.2).almostComplexStructureAt) (K := univ)
    ((isCompact_singleton (x := (0 : ℝ))).prod isCompact_Icc) isCompact_univ
    (fun α _ ↦ (((hJq α).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (s := ({0} ×ˢ Icc 0 1) ×ˢ (extChartAt I α).target) fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr
        fun p _ ↦ almostComplexInChartAt_comp _ p).continuousOn)
    (fun z _ x _ ↦ hJt z.2 x) he
  have hJc (t : ℝ) (x : M) (v : TangentSpace I x) : c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((J q t).almostComplexStructureAt x v) := by
    obtain ⟨t', ht', heq⟩ := (hJp q).exists_mem_Ico₀ one_pos t
    rw [heq]
    exact hc' (0, t') ⟨rfl, Ico_subset_Icc_self ht'⟩ x (mem_univ x) v
  obtain ⟨L, hL⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
    (contMDiff_uncurry_positiveEndHamiltonian ((hHs q).of_le (by norm_num)))
    (periodic_positiveEndHamiltonian (hH q)) he
  exact ⟨hJq, hJt, ⟨c, hc, hJc⟩, L, hL⟩

/-- **The windows of an end, with one threshold.** For each end `q` and each `b`, there is a
threshold `δ > 0` such that, for solutions of the comparison family at parameters `Rₖ → ∞` of
symplectic area at most `A`, every subsequence has, on each window `φ'_q(endWindow 2 b + (m, 0))`
of the end, a further subsequence along which the solutions read through `e` converge off a set at
each point of which the energy measure of every neighbourhood is eventually at least `δ`, with the
energy densities of the pair of pants eventually bounded near every other point of the window. The
threshold does not depend on `m`: the translated ends eventually solve the equation of the end
there. -/
private theorem exists_pos_forall_subseq_window_some (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (q : Puncture) (b : Bool) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∀ (m : ℕ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x
                Complex.I) (u (ψ (φ n))) y)) N) ∧
        (∀ y ∈ window (some (q, m, b)) \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (ψ (φ n))) x ≤ A') ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop
          (window (some (q, m, b)) \ Z) := by
  obtain ⟨hJq, hJt, ⟨c, hc, hJc⟩, L, hL⟩ := exists_pos_endData hω hJ hJp hJs hH hHs he q
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_positiveEndHamiltonian hω
      (hHs q) hJq hJt (he.mdifferentiable one_ne_zero) he_inj hc hJc hL
      (D := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨δ, hδ, fun R u A hR hR2 hu hfl hint hcurv harea m ψ hψ ↦ ?_⟩
  -- The window lies in a truncation `S_T`; once `T ≤ Rₖ + 1`, the translated ends solve the
  -- equation of the end on the window.
  obtain ⟨D', hD', hD'S, hwD'⟩ := exists_isCompact_window_subset (some (q, m, b))
  obtain ⟨T, hT⟩ := exists_subset_preimage_truncation hD' hD'S
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hR.comp hψ.tendsto_atTop).eventually_ge_atTop (T - 1))
  have hk (k : ℕ) := contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some hω h₀ hJ hJp
    hH hHs hB (hR2 (ψ (k + N₀)))
    (by have := hN₀ (k + N₀) (Nat.le_add_left _ _); simp only [comp_apply] at this; linarith)
    (hwD'.trans hT) (hu _) (hfl _) (hint _) (hcurv _) (harea _)
  obtain ⟨φ₀, hφ₀, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv (Ω := endWindow 2 b)
    (v := fun k z ↦ u (ψ (k + N₀)) (positiveEndChart q (z + ((m : ℝ), 0))))
    (isOpen_endWindow 2 b) (endWindow_subset_Icc_prod_Icc 2 b) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2)
  -- Read the conclusions back on `S` through the translated end chart.
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    ((hHs q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hud (k : ℕ) : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u (ψ (k + N₀))) thricePuncturedSphereReal :=
    ((hu _).mdifferentiable (by norm_num)).mdifferentiableOn
  have hUq (k : ℕ) (ζ : ℝ × ℝ) (hζ : max 2 0 < ζ.1) :
      positiveEndChart q ζ ∈ (fun _ : ℕ ↦ thricePuncturedSphereReal) k :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hKH (k : ℕ) (w : ℂ) (x : M) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :=
    (fun (_ : ℕ) ↦ pairOfPantsPerturbation_eq_smul_endAngularForm (H := H) hw x) k
  obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
    (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) hZΩ
    (f := fun n ↦ e ∘ u (ψ (φ₀ n + N₀))) hv
  have hφ : StrictMono fun n ↦ φ₀ n + N₀ := fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀
  refine ⟨fun n ↦ φ₀ n + N₀, hφ, _, fun z hz ↦ ?_,
    SmoothTwoForm.exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH (hH q) hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) (φ := φ₀) hbd, v', hv'⟩
  -- Concentration for the pair-of-pants data is concentration for the comparison family.
  have hzS : z ∈ thricePuncturedSphereReal := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact hD'S (hwD' ⟨y, hZΩ hy, rfl⟩)
  exact eventually_le_withDensity_cappedComparison hR hR2
    (hψ.tendsto_atTop.comp hφ.tendsto_atTop) hzS
    (SmoothTwoForm.eventually_ofReal_le_withDensity_image_positiveEndChart_add
      (K := fun _ ↦ pairOfPantsPerturbation H) (T₀ := 2) hKH (hH q) hHd
      (U := fun _ ↦ thricePuncturedSphereReal) (fun _ ↦ isOpen_thricePuncturedSphereReal) le_rfl
      hUq hud (isOpen_endWindow 2 b) (fun z hz ↦ endWindow_add_mem m hz) (φ := φ₀) hconc z hz)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentration on a window of a truncation, for the comparison family.** Let `u` have
nonnegative integrable energy density for the comparison family at the parameter `R ≥ 2`, and let
`Ω ⊆ S_T` be open with `T ≤ R + 1`. If the energy of `u` for the pair-of-pants data over
`B_ε(z) ∩ Ω` is at least `δ`, then the energy measure of `u` for the comparison family on `S`
carries at least `δ` on every set containing `B_ε(z)`. -/
private theorem ofReal_le_withDensity_cappedComparison_of_le_setIntegral {R T δ ε : ℝ}
    (hR : 2 ≤ R) (hRT : T ≤ R + 1) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation T) {u : ℝ × ℝ → M}
    (h0 : ∀ y, 0 ≤ ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u y)
    (hint : Integrable (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u))
    {z : ℝ × ℝ} {N : Set (ℝ × ℝ)} (hN : ball z ε ⊆ N)
    (h : δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u y) :
    ENNReal.ofReal δ ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u
            y)) N := by
  have hmeas : MeasurableSet (ball z ε ∩ Ω) := measurableSet_ball.inter hΩ.measurableSet
  have hΩS : ball z ε ∩ Ω ⊆ ball z ε ∩ thricePuncturedSphereReal :=
    inter_subset_inter_right _ (hΩT.trans (preimage_truncation_subset_thricePuncturedSphereReal T))
  -- On `Ω ⊆ S_T` the two energy densities agree.
  rw [setIntegral_congr_fun hmeas fun y hy ↦
    (ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation hR hRT (hΩT hy.2) u).symm]
    at h
  calc ENNReal.ofReal δ
      ≤ ∫⁻ y in ball z ε ∩ Ω, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u
            y) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ h0)]
        exact ENNReal.ofReal_le_ofReal h
    _ ≤ ∫⁻ y in ball z ε ∩ thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u y) :=
        lintegral_mono_set hΩS
    _ = (volume.restrict thricePuncturedSphereReal).withDensity
          (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u
              y)) (ball z ε) := by
        rw [withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    _ ≤ _ := measure_mono hN

/-- **The core window, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the comparison family at parameters `Rₖ → ∞` of symplectic area at most `A`, every subsequence
has, on the core window of `S`, a further subsequence along which the solutions read through `e`
converge off a set at each point of which the energy measure of every neighbourhood is eventually
at least `δ`, with the energy densities of the pair of pants eventually bounded near every other
point of the core. -/
private theorem exists_pos_forall_subseq_window_none (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x
                Complex.I) (u (ψ (φ n))) y)) N) ∧
        (∀ y ∈ window none \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (ψ (φ n))) x ≤ A') ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop
          (window none \ Z) := by
  -- On the truncation `S_4` the pair-of-pants structure is uniformly tame and the Hamiltonian
  -- vector fields of the pair-of-pants perturbation are bounded, by compactness.
  have hD₀ := isCompact_preimage_truncation 4
  have hD₀S := preimage_truncation_subset_thricePuncturedSphereReal 4
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le
    (J := fun z ↦ (h₀.cappedAlmostComplex J hJ 1 4
      (equivRealProdCLM.symm z)).almostComplexStructureAt) hD₀ isCompact_univ
    (fun α _ ↦ (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 4
      α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x _ ↦ hω.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 4 _) x) he
  obtain ⟨Ls, hLs⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S 1
  obtain ⟨Lt, hLt⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S Complex.I
  obtain ⟨δ, hδ, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation
      hω h₀ hJ hJp hJs hH hHs hB 4 hD₀ subset_rfl (he.mdifferentiable one_ne_zero) he_inj hc
      (fun z hz x v ↦ hc' z hz x (mem_univ x) v)
      (fun z hz x ↦ (hLs z hz x).trans (le_max_left Ls Lt))
      (fun z hz x ↦ (hLt z hz x).trans (le_max_right Ls Lt))
  refine ⟨δ, hδ, fun R u A hR hR2 hu hfl hint hcurv harea ψ hψ ↦ ?_⟩
  -- Pass to the indices with `4 ≤ Rₖ + 1`, where the solutions solve the pair-of-pants equation on
  -- the core.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hR.comp hψ.tendsto_atTop).eventually_ge_atTop 3)
  have hRk (k : ℕ) : (4 : ℝ) ≤ R (ψ (k + N₀)) + 1 := by
    have := hN₀ (k + N₀) (Nat.le_add_left _ _)
    simp only [comp_apply] at this
    linarith
  have hΩ : window none ⊆ equivRealProdCLM.symm ⁻¹' truncation 4 :=
    subset_preimage_truncation_of_isOpen (isOpen_window none) fun z hz q ↦ (hz.2 q).le
  obtain ⟨φ₀, hφ₀, Z, -, -, hconc, hbd, v, -, hv, -⟩ := hcore (Ω := window none)
    (R := fun k ↦ R (ψ (k + N₀))) (u := fun k ↦ u (ψ (k + N₀))) (A := A) (isOpen_window none) hΩ
    (fun k ↦ hR2 _) hRk (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hint _) (fun k ↦ hcurv _)
    (fun k ↦ harea _)
  refine ⟨fun n ↦ φ₀ n + N₀, fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀, ↑Z,
    fun z hz N hN ↦ ?_, fun y hy ↦ ?_, e ∘ v, hv⟩
  · -- The energy over a small disc about `z` is the energy of the comparison family there.
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    filter_upwards [hconc z hz ε hε] with n hn
    exact ofReal_le_withDensity_cappedComparison_of_le_setIntegral (hR2 _) (hRk _)
      (isOpen_window none) hΩ (floerEnergyDensity_nonneg_and_setLIntegral_le hω h₀ hJ hH hHs hB
        (by linarith [hR2 (ψ (φ₀ n + N₀))]) (hu _) (hfl _) (hint _) (hcurv _) (harea _)).1
      (hint _) hεN hn
  · -- Bounds on compact sets give bounds near every point of the core off `Z`.
    exact forall_exists_mem_nhds_eventually_forall_le_of_isCompact
      ((isOpen_window none).sdiff Z.finite_toSet.isClosed)
      (fun K hK hKO ↦ (hbd K hK hKO).imp fun _ hA ↦ .of_forall hA) y hy

/-- **All the windows, with one threshold.** There is a threshold `δ > 0` such that, for solutions
of the comparison family at parameters `Rₖ → ∞` of symplectic area at most `A`, every subsequence
has, on each window of `S`, a further subsequence along which the solutions read through `e`
converge off a set at each point of which the energy measure of every neighbourhood is eventually
at least `δ`, with the energy densities of the pair of pants eventually bounded near every other
point of the window. -/
private theorem exists_pos_forall_subseq_window (hω : ω.IsNondegenerate)
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e)  :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∀ (i : Option (Puncture × ℕ × Bool)) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict thricePuncturedSphereReal).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedComparisonPerturbation H (R (ψ (φ n))) (equivRealProdCLM.symm z) x
                Complex.I) (u (ψ (φ n))) y)) N) ∧
        (∀ y ∈ window i \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (ψ (φ n))) x ≤ A') ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop
          (window i \ Z) := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_subseq_window_none hω h₀ hJ hJp hJs hH hHs hB he he_inj
  choose δe hδe hend using fun p : Puncture × Bool ↦
    exists_pos_forall_subseq_window_some hω h₀ hJ hJp hJs hH hHs hB he he_inj p.1 p.2
  refine ⟨min δc (Finset.univ.inf' ⟨(.zero, false), Finset.mem_univ _⟩ δe),
    lt_min hδc ((Finset.lt_inf'_iff _).2 fun p _ ↦ hδe p),
    fun R u A hR hR2 hu hfl hint hcurv harea i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨q, m, b⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hcore hR hR2 hu hfl hint hcurv harea hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn, hb, v, hv⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hend (q, b) hR hR2 hu hfl hint hcurv harea m hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦ (ENNReal.ofReal_le_ofReal
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (q, b))))).trans hn, hb, v,
      hv⟩

/-- **Compactness at the long-neck end of the capped comparison family on the whole pair of
pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`, let `J₀` be `ω`-compatible, let `J_q(t)` be period-one `ω`-tame
end structures which are `C²` on `ℝ × M`, and let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation of the comparison family `K_{Rₖ}`, `J_{Rₖ}`, with integrable energy
density and curvature term and symplectic area `∫ uₖ^* ω ≤ A`, at parameters `Rₖ → ∞`. Then
there are a subsequence `φ`, a finite set `Z` of the pair of pants `S = ℂ ∖ {0, 1}` with
`#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v`, continuous on `S \ Z`, such that along `φ`

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities of the pair-of-pants perturbation, which are those of the solutions on
  every truncation `S_T` once `T ≤ R_{φ n} + 1`, are eventually bounded near every point of
  `S \ Z`;
* the solutions converge to `v` on `S \ Z`, locally uniformly after applying `e` and pointwise in
  `M`.

As the necks of length `Rₖ - 1` stretch, the solutions restricted to the pair of pants converge on
the whole of it, not only on one compact window at a time; the energy that escapes along the necks
is not seen by `v`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- One threshold serves the core and the windows of every end.
  obtain ⟨δ, hδ, hwin⟩ := exists_pos_forall_subseq_window hω h₀ hJ hJp hJs hH hHs hB he he_inj
  refine ⟨δ, hδ, fun R u A hR hu hfl hint hcurv harea ↦ ?_⟩
  -- Discard the finitely many solutions with `Rₖ < 2`.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 2)
  set R' : ℕ → ℝ := fun k ↦ R (k + N₁)
  set u' : ℕ → ℝ × ℝ → M := fun k ↦ u (k + N₁)
  have hR' : Tendsto R' atTop atTop := hR.comp (tendsto_add_atTop_nat N₁)
  have hR2 (k : ℕ) : 2 ≤ R' k := hN₁ _ (Nat.le_add_left _ _)
  have hE (k : ℕ) := floerEnergyDensity_nonneg_and_setLIntegral_le hω h₀ hJ hH hHs hB
    (by linarith [hR2 k]) (hu (k + N₁)) (hfl _) (hint _) (hcurv _) (harea _)
  -- Assemble the windows by the diagonal argument, for the energy measures of the comparison
  -- family on `S`.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le isOpen_window
      (F := fun k ↦ e ∘ u' k) (G := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u' k))
      (μ := fun k ↦ (volume.restrict thricePuncturedSphereReal).withDensity fun y ↦
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R' k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R' k) (equivRealProdCLM.symm z) x Complex.I)
          (u' k) y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hE k).2.2 _))
      fun i ψ hψ ↦ hwin (R := R') (u := u') (A := A) hR' hR2 (fun k ↦ hu _) (fun k ↦ hfl _)
        (fun k ↦ hint _) (fun k ↦ hcurv _) (fun k ↦ harea _) i hψ
  rw [iUnion_window] at hZ hbd hconv
  -- The limit is continuous, and it is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he.continuous he_inj
    (.of_forall fun n ↦ (he.continuous.comp_continuousOn (hu _).continuous.continuousOn).mono
      sdiff_subset)
  refine ⟨fun n ↦ φ n + N₁, Z, v, fun _ _ h ↦ Nat.add_lt_add_right (hφ h) N₁, hZ,
    (ENNReal.natCast_mul_ofReal_le_ofReal_iff (hE 0).2.1).1 hcard, fun z hz ε hε ↦ ?_, hbd, hv,
    hev, hpt⟩
  -- The energy measure of a disc is the energy over its part in `S`.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    isOpen_thricePuncturedSphereReal.measurableSet (hint _).integrableOn (fun y _ ↦ (hE _).1 y) hn

end TauCeti.SmoothTwoForm.IsNondegenerate
