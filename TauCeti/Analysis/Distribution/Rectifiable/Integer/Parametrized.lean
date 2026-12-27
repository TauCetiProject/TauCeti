/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Series
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Integer rectifiability of parametrized currents

A current given by integrals over parameter sets `Bᵢ ⊆ ℝᵏ`,

`T ω = ∑ᵢ ∫_{Bᵢ} mᵢ(u) ω_{gᵢ(u)}(Dgᵢ(u) e₁, …, Dgᵢ(u) eₖ) du`,

with measurable integer multiplicities `mᵢ`, is integer-rectifiable when the total Jacobian mass
`∑ᵢ ∫_{Bᵢ} |mᵢ| J gᵢ` is finite (`Distribution.IsIntegerRectifiable.of_hasSum_integral`). No map is
assumed injective or Lipschitz, and the images may overlap: the points where the Jacobian vanishes
contribute nothing, and the others are cut into countably many pieces on which `gᵢ` is bi-Lipschitz
and `mᵢ` constant. Points where `gᵢ` is not differentiable are among the former, since `Dgᵢ` is
zero there by convention.

## Main results

* `Distribution.IsIntegerRectifiable.of_hasSum_integral`: a countable sum of parametrized patches
  of finite total Jacobian mass is integer-rectifiable.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3 (integer multiplicity
  currents).
-/

public section

open Filter Function Metric MeasureTheory Set TauCeti TopologicalSpace TestFunction
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A map with nonzero Jacobian at a point is differentiable there, since otherwise its derivative
is zero by convention. -/
private theorem differentiableAt_of_normDet_fderiv_ne_zero {g : D → V} {u : D}
    (h : (fderiv ℝ g u).normDet ≠ 0) : DifferentiableAt ℝ g u := by
  by_contra hd
  have hinj := ((fderiv ℝ g u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp h
  rw [fderiv_zero_of_not_differentiableAt hd] at hinj
  have : Subsingleton D := ⟨fun x y ↦ hinj (by simp)⟩
  exact hd (differentiable_of_subsingleton u)

/-- The points of `B` at which `g` is differentiable with nonzero Jacobian are cut into countably
many disjoint measurable pieces on which `g` is bi-Lipschitz and the multiplicity `m` constant. -/
private theorem exists_partition_bilipschitz {B : Set D} (hB : MeasurableSet B) {m : D → ℤ}
    (hm : Measurable m) (g : D → V) :
    ∃ P : ℕ × ℤ → Set D, (∀ j, MeasurableSet (P j)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ j, P j) = B ∩ {u | DifferentiableAt ℝ g u ∧ (fderiv ℝ g u).normDet ≠ 0} ∧
      (∀ j, ∀ u ∈ P j, m u = j.2) ∧
      ∀ j, ∃ K L : ℝ≥0, LipschitzOnWith K g (P j) ∧ AntilipschitzWith L ((P j).domRestrict g) := by
  obtain ⟨C, K, L, hC, h⟩ := exists_bilipschitz_cover_of_injective_fderiv (f := g)
    (f' := fderiv ℝ g) (hB.inter (measurableSet_setOf_differentiableAt_normDet_ne_zero g))
    (fun u hu ↦ hu.2.1.hasFDerivAt.hasFDerivWithinAt)
    fun u hu ↦ ((fderiv ℝ g u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp hu.2.2
  let A (l : ℕ) : Set D := C (Nat.pairEquiv.symm l)
  have hA (l : ℕ) : MeasurableSet (disjointed A l) :=
    MeasurableSet.disjointed (fun l ↦ (h _).1) l
  refine ⟨fun j ↦ disjointed A j.1 ∩ m ⁻¹' {j.2},
    fun j ↦ (hA j.1).inter (hm (measurableSet_singleton _)), ?_, ?_, fun j u hu ↦ hu.2,
    fun j ↦ ⟨K (Nat.pairEquiv.symm j.1), L (Nat.pairEquiv.symm j.1), ?_, ?_⟩⟩
  · rintro ⟨a, c⟩ ⟨a', c'⟩ hne
    refine Set.disjoint_left.2 fun u hu hu' ↦ hne ?_
    have hc : c = c' := hu.2.symm.trans hu'.2
    by_contra hne'
    exact Set.disjoint_left.1 (disjoint_disjointed A fun ha ↦ hne' (Prod.ext ha hc)) hu.1 hu'.1
  · rw [← hC, ← Nat.pairEquiv.symm.surjective.iUnion_comp C]
    refine Eq.trans ?_ (iUnion_disjointed (f := A))
    ext u
    simp
  · exact (h _).2.1.mono (inter_subset_left.trans (disjointed_subset A j.1))
  · have hsub : disjointed A j.1 ∩ m ⁻¹' {j.2} ⊆ A j.1 :=
      inter_subset_left.trans (disjointed_subset A j.1)
    exact fun u v ↦ (h _).2.2.1 ⟨u, hsub u.property⟩ ⟨v, hsub v.property⟩

omit [MeasurableSpace V] [BorelSpace V] in
/-- The integrand of a parametrized patch is bounded by the Jacobian mass density. -/
private theorem enorm_mul_apply_fderiv_le (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) (g : D → V) (c : ℤ)
    (u : D) :
    ‖(c : ℝ) * ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ)‖ₑ ≤
      ‖ω.toBoundedContinuousFunction‖ₑ *
        (ENNReal.ofReal (fderiv ℝ g u).normDet * ‖(c : ℝ)‖ₑ) := by
  have h : ‖ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ)‖ ≤
      ‖ω.toBoundedContinuousFunction‖ * (fderiv ℝ g u).normDet :=
    ((ω (g u)).le_opNorm_mul_normDet (fderiv ℝ g u).toLinearMap _).trans
      (mul_le_mul_of_nonneg_right (ω.toBoundedContinuousFunction.norm_coe_le_norm (g u))
        (LinearMap.normDet_nonneg _))
  rw [eNorm_mul, mul_comm, ← mul_assoc]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- A parametrized patch on a measurable set on which the parametrization is bi-Lipschitz with
injective derivative is an integer-rectifiable current, of mass at most the integral of the
Jacobian. -/
private theorem exists_isIntegerRectifiable_mass_le {P : Set D} (hP : MeasurableSet P) {g : D → V}
    {K L : ℝ≥0} (hK : LipschitzOnWith K g P) (hL : AntilipschitzWith L (P.domRestrict g))
    (hinj : ∀ u ∈ P, Injective (fderiv ℝ g u)) :
    ∃ S : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ, IsIntegerRectifiable S ∧
      mass S ≤ ∫⁻ u in P, ENNReal.ofReal (fderiv ℝ g u).normDet ∧
      ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ), S ω =
        ∫ u in P, ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ) := by
  obtain ⟨S, hS, hSM, hSω⟩ :=
    exists_isIntegerRectifiable_massMeasure_of_bilipschitz_of_injective_fderiv (Ω := Ω) hK hP hL
      hinj
  refine ⟨S, hS, ?_, hSω⟩
  have ha := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hP hinj
    (injOn_iff_injective.2 hL.injective)
  rw [finrank_euclideanSpace_fin] at ha
  rw [ha, ← massMeasure_univ hS.hasLocallyFiniteMass, hSM]
  refine (Measure.comap_apply_le _ _ nullMeasurableSet_univ).trans ?_
  exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)

/-- The integral over a parameter set `B` is the sum of the integrals over disjoint measurable
pieces of constant multiplicity which exhaust the points of `B` where the parametrization is
differentiable with nonzero Jacobian. -/
private theorem hasSum_setIntegral_of_iUnion_eq {B : Set D} (hB : MeasurableSet B) {m : D → ℤ}
    (hm : Measurable m) {g : D → V}
    (hfin : ∫⁻ u in B, ENNReal.ofReal (fderiv ℝ g u).normDet * ‖(m u : ℝ)‖ₑ ≠ ∞)
    {ι : Type*} [Countable ι] {P : ι → Set D} {c : ι → ℤ} (hPm : ∀ j, MeasurableSet (P j))
    (hPd : Pairwise (Disjoint on P))
    (hPU : ⋃ j, P j = B ∩ {u | DifferentiableAt ℝ g u ∧ (fderiv ℝ g u).normDet ≠ 0})
    (hPc : ∀ j, ∀ u ∈ P j, m u = c j) (ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ)) :
    HasSum (fun j ↦ (c j : ℝ) *
        ∫ u in P j, ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ))
      (∫ u in B, (m u : ℝ) * ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ)) := by
  let I (u : D) : ℝ := (m u : ℝ) * ω (g u) (fderiv ℝ g u ∘ EuclideanSpace.basisFun (Fin k) ℝ)
  have hUB : (⋃ j, P j) ⊆ B := hPU ▸ inter_subset_left
  have hzero (u : D) (hu : u ∈ B \ ⋃ j, P j) : I u = 0 := by
    have h0 : (fderiv ℝ g u).normDet = 0 := by
      by_contra h0
      exact hu.2 (hPU ▸ ⟨hu.1, differentiableAt_of_normDet_fderiv_ne_zero h0, h0⟩)
    simpa [I, h0] using enorm_mul_apply_fderiv_le ω g (m u) u
  have hcont : ContinuousOn g (⋃ j, P j) := fun u hu ↦
    ((hPU ▸ hu : u ∈ B ∩ _).2.1).continuousAt.continuousWithinAt
  have hIm : AEStronglyMeasurable I (volume.restrict (⋃ j, P j)) := by
    refine (measurable_from_top.comp hm).aestronglyMeasurable.mul ?_
    refine Continuous.comp_aestronglyMeasurable
      (g := fun p : (V [⋀^Fin k]→L[ℝ] ℝ) × (Fin k → V) ↦ p.1 p.2) (by fun_prop)
      (((ω.continuous.comp_continuousOn hcont).aestronglyMeasurable (.iUnion hPm)).prodMk ?_)
    exact Measurable.aestronglyMeasurable (.of_eval fun l ↦ measurable_fderiv_apply_const ℝ g _)
  have hIi : IntegrableOn I (⋃ j, P j) := by
    refine ⟨hIm, (lintegral_mono fun u ↦ enorm_mul_apply_fderiv_le ω g (m u) u).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    exact ENNReal.mul_lt_top eNorm_lt_top ((lintegral_mono_set hUB).trans_lt hfin.lt_top)
  -- Name the integrand, to pass from `B` to the union of the pieces.
  change HasSum _ (∫ u in B, I u)
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.nullMeasurableSet hUB (ae_of_all _ hzero)]
  refine (hasSum_integral_iUnion hPm hPd hIi).congr_fun fun j ↦ ?_
  rw [← integral_const_mul]
  exact setIntegral_congr_fun (hPm j) fun u hu ↦ by simp [I, hPc j u hu]

/-- **A current parametrized by countably many patches is integer-rectifiable.** Let `gᵢ : ℝᵏ → V`
be maps on the measurable sets `Bᵢ`, with integer multiplicities `mᵢ` and finite total Jacobian
mass. If `T ω` is the sum of the integrals over `Bᵢ` of `mᵢ` times the
pullback of `ω` by `gᵢ`, then `T` is integer-rectifiable. The `gᵢ` need not be injective. -/
theorem IsIntegerRectifiable.of_hasSum_integral {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    {ι : Type*} [Countable ι] {B : ι → Set D} {m : ι → D → ℤ} {g : ι → D → V}
    (hB : ∀ i, MeasurableSet (B i)) (hm : ∀ i, Measurable (m i))
    (hfin : ∑' i, ∫⁻ u in B i,
      ENNReal.ofReal (fderiv ℝ (g i) u).normDet * ‖(m i u : ℝ)‖ₑ ≠ ∞)
    (hT : ∀ ω : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ), HasSum (fun i ↦
      ∫ u in B i, (m i u : ℝ) * ω (g i u) (fderiv ℝ (g i) u ∘
        EuclideanSpace.basisFun (Fin k) ℝ)) (T ω)) :
    IsIntegerRectifiable T := by
  choose P hPm hPd hPU hPc hPL using fun i ↦ exists_partition_bilipschitz (hB i) (hm i) (g i)
  have hinj (i : ι) (j : ℕ × ℤ) (u : D) (hu : u ∈ P i j) : Injective (fderiv ℝ (g i) u) :=
    ((fderiv ℝ (g i) u).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
      ((hPU i ▸ subset_iUnion (P i) j) hu).2.2
  choose K L hK hL using hPL
  choose S hS hSM hSω using fun i j ↦
    exists_isIntegerRectifiable_mass_le (Ω := Ω) (hPm i j) (hK i j) (hL i j) (hinj i j)
  let w (i : ι) (u : D) : ℝ≥0∞ := ENNReal.ofReal (fderiv ℝ (g i) u).normDet * ‖(m i u : ℝ)‖ₑ
  let F (q : ι × ℕ × ℤ) : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ := q.2.2 • S q.1 q.2
  -- The masses of the pieces are summable.
  have hFmass (q : ι × ℕ × ℤ) : mass (F q) ≤ ∫⁻ u in P q.1 q.2, w q.1 u := by
    have hF : (F q : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) → ℝ) = (q.2.2 : ℝ) • ⇑(S q.1 q.2) := by
      ext ω
      simp [F]
    rw [hF, mass_smul, mul_comm]
    refine (mul_le_mul_left (hSM q.1 q.2) _).trans_eq ?_
    rw [← lintegral_mul_const' _ _ eNorm_ne_top]
    exact setLIntegral_congr_fun (hPm q.1 q.2) fun u hu ↦ by simp [w, hPc q.1 q.2 u hu]
  have hFfin : ∑' q, mass (F q) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ((tsum_le_tsum hFmass).trans ?_)
    rw [tsum_prod' (f := fun q : ι × ℕ × ℤ ↦ ∫⁻ u in P q.1 q.2, w q.1 u)]
    refine tsum_le_tsum fun i ↦ ?_
    dsimp only
    rw [← lintegral_iUnion (hPm i) (hPd i), hPU i]
    exact lintegral_mono_set inter_subset_left
  refine .of_hasSum_of_tsum_localMass_ne_top (Tn := F) (fun q ↦ (hS q.1 q.2).zsmul q.2.2)
    (fun ω ↦ ?_) fun W _ _ ↦
      ne_top_of_le_ne_top hFfin (tsum_le_tsum fun q ↦ localMass_le_mass)
  -- The values of the pieces are summable, and add up to `T ω` one parameter set at a time.
  have hsum : Summable fun q ↦ F q ω := by
    refine Summable.of_norm ?_
    have : ∑' q, ‖F q ω‖ₑ ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hFfin
        (eNorm_ne_top (x := ω.toBoundedContinuousFunction))) ?_
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun q ↦ enorm_apply_le_mass_mul (F q) ω
    simpa using ENNReal.summable_toReal this
  refine (hsum.hasSum.prod_fiberwise fun i ↦ ?_).unique (hT ω) ▸ hsum.hasSum
  have hfin' := ne_top_of_le_ne_top hfin (le_tsum (fun i ↦ ∫⁻ u in B i, w i u) i)
  refine (hasSum_setIntegral_of_iUnion_eq (hB i) (hm i) hfin' (hPm i) (hPd i) (hPU i)
    (hPc i) ω).congr_fun fun j ↦ ?_
  simp [F, hSω]

end Distribution
