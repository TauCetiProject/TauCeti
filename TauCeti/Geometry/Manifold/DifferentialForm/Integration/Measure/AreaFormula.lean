/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
public import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Parametrization
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.MeasureTheory.Integral.FiberCardinality

/-!
# The area formula with multiplicity for a top form

Let `ψ` be a top form on a `k`-dimensional manifold `N`, with measure `|ψ|`
(`TauCeti.RoughForm.measure`), and let `q : P → N` be a `C¹` map from an open subset `V` of a
`k`-dimensional real vector space `P` with basis `b`. The absolute value of the coefficient

`ψ_(q x)(dq_x b₁, …, dq_x bₖ)`

of the pulled-back form `q^* ψ` is the factor by which `q` changes measure. For injective `q` its
integral over a measurable set `W ⊆ V` is the mass `|ψ|(q(W))`
(`TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_measure_image`). In general, for a
null-measurable set `W ⊆ V`, a point `y` of `N` is counted as many times as it is taken as a value
on `W`:

`∫_W |ψ(dq b₁, …, dq bₖ)| = ∫ #(W ∩ q⁻¹(y)) d|ψ|(y)`

(`TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_lintegral_encard`). The number of
preimages is taken in `ℕ∞`, the critical points of `q` are allowed, and no orientation is involved.
For a holomorphic curve in a surface with an area form this is the statement that its area is the
area of its image counted with multiplicity.

Near a point where its differential is invertible `q` is injective, and there the formula is the
injective case. These local formulas glue over the open set where `q` is locally injective
(`MeasureTheory.tsum_fiber_comparison_of_forall_mem_exists_isOpen`). At the remaining points the
differential is singular, so the coefficient vanishes, and their images are null by Sard's theorem
in equal dimensions. For maps of a Euclidean space to itself that are only differentiable, see
`TauCeti.setLIntegral_abs_det_fderiv_mul_comp_eq_lintegral_encard_mul`.

## Main results

* `TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_lintegral_encard`: the area formula.
* `TauCeti.RoughForm.aemeasurable_encard_inter_preimage_singleton`: the number of preimages is an
  almost everywhere measurable function on `N` for `|ψ|`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, Theorem 3.2.3 (the area formula for maps
  between Euclidean spaces).
-/

public section

open Function Module MeasureTheory Set
open scoped ENNReal Manifold Topology

namespace TauCeti

namespace RoughForm

variable {k : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (finrank ℝ E = k)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I 1 N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [LindelofSpace N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {q : P → N} {V W : Set P}

/-- The area formula on one sheet: where `q` is injective, the number of preimages is the
indicator function of the image. The set `t` need only be null-measurable, since `q` maps null
sets to null sets. -/
private theorem aemeasurable_and_lintegral_eq_of_injOn (ψ : RoughForm I N ℝ k)
    (b : Basis (Fin k) ℝ P) {O t : Set P} (hO : IsOpen O)
    (hq : MDifferentiableOn 𝓘(ℝ, P) I q O) (hinj : InjOn q O) (htO : t ⊆ O)
    (ht : NullMeasurableSet t b.addHaar) :
    AEMeasurable (fun y ↦ ((t ∩ q ⁻¹' {y}).encard : ℝ≥0∞)) ψ.measure ∧
      ∫⁻ y, ((t ∩ q ⁻¹' {y}).encard : ℝ≥0∞) ∂ψ.measure =
        ∫⁻ x in t, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar := by
  borelize E
  have hdim : finrank ℝ P = finrank ℝ E :=
    (finrank_eq_card_basis b).trans ((Fintype.card_fin k).trans (Fact.out : finrank ℝ E = k).symm)
  obtain ⟨t', ht't, ht'm, hae⟩ := ht.exists_measurable_subset_ae_eq
  -- `q` maps null subsets of `O` to null sets.
  have hN : HasLusinN q O b.addHaar ψ.measure := hasLusinN_def.2 fun s hs h0 ↦
    ψ.measure_eq_zero_of_isNullSet <|
      ((isNullSet_modelWithCornersSelf_iff b.addHaar).2 h0).image_of_mdifferentiableOn hdim.le
        (hq.mono hs)
  have hcount : (fun y ↦ ((t ∩ q ⁻¹' {y}).encard : ℝ≥0∞)) =ᵐ[ψ.measure]
      (q '' t').indicator 1 := by
    have h := hN.tsum_fiber_congr_ae_set htO (ht't.trans htO) hae.symm fun _ ↦ (1 : ℝ≥0∞)
    simp only [ENNReal.tsum_set_one] at h
    refine h.trans (.of_forall fun y ↦ ?_)
    simp only [(hinj.mono (ht't.trans htO)).encard_inter_preimage_singleton]
    by_cases hy : y ∈ q '' t' <;> simp [hy]
  have hm : MeasurableSet (q '' t') :=
    ht'm.image_of_continuousOn_injOn (hq.continuousOn.mono (ht't.trans htO))
      (hinj.mono (ht't.trans htO))
  refine ⟨(measurable_one.indicator hm).aemeasurable.congr hcount.symm, ?_⟩
  rw [lintegral_congr_ae hcount, lintegral_indicator_one hm,
    ← ψ.lintegral_ofReal_abs_apply_mfderiv_eq_measure_image b hO hq hinj ht'm (ht't.trans htO),
    setLIntegral_congr hae]

omit [T2Space N] in
/-- A set `C` of critical points of `q` does not contribute to the area formula: the coefficient
vanishes on `C`, and by Sard's theorem almost no value is taken there. -/
private theorem lintegral_eq_zero_and_ae_notMem_image (ψ : RoughForm I N ℝ k)
    (b : Basis (Fin k) ℝ P) {C : Set P} (hC : NullMeasurableSet C b.addHaar)
    (hq : ∀ x ∈ C, MDifferentiableAt 𝓘(ℝ, P) I q x)
    (hcrit : ∀ x ∈ C, ¬ IsRegularPoint 𝓘(ℝ, P) I q x) :
    ∫⁻ x in C, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar = 0 ∧
      ∀ᵐ y ∂ψ.measure, y ∉ q '' C := by
  borelize E
  have hk : finrank ℝ E = k := Fact.out
  have hdim : finrank ℝ P = finrank ℝ E := by simp [finrank_eq_card_basis b, hk]
  refine ⟨setLIntegral_eq_zero₀ hC fun x hx ↦ ?_, measure_eq_zero_iff_ae_notMem.1
    (ψ.measure_eq_zero_of_isNullSet (isNullSet_image_of_not_isRegularPoint hdim hq hcrit))⟩
  -- The coefficient is that of a linearly dependent family.
  have hdep : ¬ LinearIndependent ℝ fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l) := fun hli ↦ by
    refine hcrit x hx (isRegularPoint_iff.2 (LinearMap.range_eq_top.1 (top_unique ?_)))
    rw [← hli.span_eq_top_of_card_eq_finrank' (by simpa using hk.symm)]
    exact Submodule.span_le.2 (range_subset_iff.2 fun l ↦ ⟨b l, rfl⟩)
  simpa using (ψ (q x)).toAlternatingMap.map_linearDependent _ hdep

/-- The area formula, with the measurability of the number of preimages. -/
private theorem aemeasurable_and_lintegral_eq (ψ : RoughForm I N ℝ k) (b : Basis (Fin k) ℝ P)
    (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, P) I 1 q V) (hW : NullMeasurableSet W b.addHaar)
    (hWV : W ⊆ V) :
    AEMeasurable (fun y ↦ ((W ∩ q ⁻¹' {y}).encard : ℝ≥0∞)) ψ.measure ∧
      ∫⁻ y, ((W ∩ q ⁻¹' {y}).encard : ℝ≥0∞) ∂ψ.measure =
        ∫⁻ x in W, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar := by
  borelize E
  have hdim : finrank ℝ P = finrank ℝ E :=
    (finrank_eq_card_basis b).trans ((Fintype.card_fin k).trans (Fact.out : finrank ℝ E = k).symm)
  have hd (x : P) (hx : x ∈ V) : ContMDiffAt 𝓘(ℝ, P) I 1 q x := hq.contMDiffAt (hV.mem_nhds hx)
  -- `G` is the open set of points of `V` near which `q` is injective.
  set G : Set P := ⋃₀ {O | IsOpen O ∧ O ⊆ V ∧ InjOn q O}
  have hG : IsOpen G := isOpen_sUnion fun O hO ↦ hO.1
  -- Off `G` the differential of `q` is singular, so these points do not contribute.
  have hcrit (x : P) (hx : x ∈ W \ G) : ¬ IsRegularPoint 𝓘(ℝ, P) I q x := fun hreg ↦ by
    obtain ⟨t, ht, hinj⟩ := (hd x (hWV hx.1)).exists_mem_nhds_injOn one_ne_zero
      ((isRegularPoint_iff_injective_mfderiv hdim).1 hreg)
    exact hx.2 ⟨interior t ∩ V, ⟨isOpen_interior.inter hV, inter_subset_right,
      hinj.mono (inter_subset_left.trans interior_subset)⟩, mem_interior_iff_mem_nhds.2 ht,
      hWV hx.1⟩
  obtain ⟨hzero, hnull⟩ := lintegral_eq_zero_and_ae_notMem_image ψ b
    (hW.diff hG.measurableSet.nullMeasurableSet)
    (fun x hx ↦ (hd x (hWV hx.1)).mdifferentiableAt one_ne_zero) hcrit
  have hfib : (fun y ↦ ((W ∩ q ⁻¹' {y}).encard : ℝ≥0∞)) =ᵐ[ψ.measure]
      fun y ↦ (((W ∩ G) ∩ q ⁻¹' {y}).encard : ℝ≥0∞) := by
    filter_upwards [hnull] with y hy
    congr 2
    exact Subset.antisymm
      (fun x hx ↦ ⟨⟨hx.1, by_contra fun hxG ↦ hy ⟨x, ⟨hx.1, hxG⟩, hx.2⟩⟩, hx.2⟩)
      (inter_subset_inter_left _ inter_subset_left)
  -- On `W ∩ G` the formulas on the sheets glue.
  obtain ⟨hm, h₁, h₂⟩ := tsum_fiber_comparison_of_forall_mem_exists_isOpen (μ := b.addHaar)
    (ν := ψ.measure) (s := W ∩ G) (f := q) (w := fun _ ↦ 1) (k := 1)
    (J := fun x ↦ ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)|)
    (hW.inter hG.measurableSet.nullMeasurableSet) (HereditarilyLindelofSpace.isLindelof _)
    fun x hx ↦ by
      obtain ⟨O, ⟨hO, hOV, hinj⟩, hxO⟩ := hx.2
      refine ⟨O, hO, hxO, fun D hD hDm ↦ ?_⟩
      obtain ⟨hm, h⟩ := aemeasurable_and_lintegral_eq_of_injOn ψ b hO
        ((hq.mono hOV).mdifferentiableOn one_ne_zero) hinj (inter_subset_right.trans hD)
        ((hW.inter hG.measurableSet.nullMeasurableSet).inter hDm.nullMeasurableSet)
      simp only [ENNReal.tsum_set_one, one_mul, h, le_refl, and_self, hm]
  simp only [ENNReal.tsum_set_one, one_mul] at hm h₁ h₂
  refine ⟨hm.congr hfib.symm, ?_⟩
  rw [lintegral_congr_ae hfib, le_antisymm h₁ h₂,
    ← lintegral_inter_add_sdiff _ W hG.measurableSet, hzero, add_zero]

/-- **The area formula with multiplicity for a top form.** Let `ψ` be a top form on `N`, and let
`q : P → N` be `C¹` on an open set `V`. The integral over a null-measurable set `W ⊆ V`, for the
Haar measure of a basis `b` of `P`, of the absolute value of the coefficient
`ψ_(q x)(dq_x b₁, …, dq_x bₖ)` is the integral over `N`, for the measure `|ψ|`, of the number of
points of `W` that `q` maps to `y`. Critical points of `q` are allowed. -/
theorem lintegral_ofReal_abs_apply_mfderiv_eq_lintegral_encard (ψ : RoughForm I N ℝ k)
    (b : Basis (Fin k) ℝ P) (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, P) I 1 q V)
    (hW : NullMeasurableSet W b.addHaar) (hWV : W ⊆ V) :
    ∫⁻ x in W, ENNReal.ofReal |ψ (q x) fun l ↦ mfderiv 𝓘(ℝ, P) I q x (b l)| ∂b.addHaar =
      ∫⁻ y, ((W ∩ q ⁻¹' {y}).encard : ℝ≥0∞) ∂ψ.measure :=
  (aemeasurable_and_lintegral_eq ψ b hV hq hW hWV).2.symm

/-- Let `q : P → N` be `C¹` on an open set `V` of a real vector space of the dimension of `N`. The
number of points of a null-measurable set `W ⊆ V` that `q` maps to `y` is an almost everywhere
measurable function of `y`, for the measure of any top form on `N`. -/
theorem aemeasurable_encard_inter_preimage_singleton (ψ : RoughForm I N ℝ k) {μ : Measure P}
    [μ.IsAddHaarMeasure] (hP : finrank ℝ P = k) (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, P) I 1 q V) (hW : NullMeasurableSet W μ) (hWV : W ⊆ V) :
    AEMeasurable (fun y ↦ ((W ∩ q ⁻¹' {y}).encard : ℝ≥0∞)) ψ.measure :=
  (aemeasurable_and_lintegral_eq ψ (finBasisOfFinrankEq ℝ P hP) hV hq
    (hW.mono_ac (Measure.absolutelyContinuous_isAddHaarMeasure _ μ)) hWV).1

end RoughForm

end TauCeti
