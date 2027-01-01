/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `L²` class of a function, as a total operation

`TauCeti.toL2 P f` is the class in `Lp E 2 P` of a function `f : Ω → E` when `f` is square
integrable for `P`, and `0` otherwise. It lets a definition name the class of a function before
its square integrability is proved, as in the closed span of a family of random variables.

## Main definitions

* `TauCeti.toL2 P f`: the class of `f` in `Lp E 2 P`, with value `0` when `¬ MemLp f 2 P`.

## Main results

* `MeasureTheory.MemLp.toL2_eq_toLp`, `TauCeti.toL2_of_not_memLp`: the two cases of the
  definition.
* `MeasureTheory.MemLp.coeFn_toL2`: for a square-integrable `f`, the class `toL2 P f` is `f` almost
  everywhere.
* `TauCeti.toL2_congr_ae`: almost everywhere equal functions have the same class.
* `MeasureTheory.Lp.toL2_coeFn`: `toL2 P` of a representative of a class is that class.
* `ContinuousLinearMap.toL2_comp`: applying a continuous semilinear map pointwise on `L²`.
* `MeasureTheory.Lp.toL2_inner_const_eq`: taking an inner product with a fixed vector on `L²`.
* `TauCeti.toL2_zero`, `TauCeti.toL2_neg`, `TauCeti.toL2_smul`: compatibility with zero,
  negation and scalar multiplication, including outside `L²`.
* `MeasureTheory.MemLp.toL2_add`, `MeasureTheory.MemLp.toL2_sub`, `TauCeti.toL2_finsetSum`: sums,
  differences and finite sums of square-integrable functions.
* `TauCeti.toL2_mem_span_image`: taking classes maps the span of square-integrable functions
  into the span of their classes.
* `TauCeti.toL2_const`: on a finite measure space the class of a constant function is
  `MeasureTheory.Lp.const`.
* `MeasureTheory.MemLp.inner_toL2`: the inner product of two classes is the integral of the
  pointwise inner product.
* `MeasureTheory.AEStronglyMeasurable.compMeasurePreserving_toL2`: the pullback of a class along a
  measure-preserving map is the class of the composition.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  {f g : Ω → E}

open Classical in
/-- The `L²` class of a function, and `0` when the function is not square integrable. -/
noncomputable def toL2 (P : Measure Ω) (f : Ω → E) : Lp E 2 P :=
  if h : MemLp f 2 P then h.toLp f else 0

open Classical in
theorem toL2_def (P : Measure Ω) (f : Ω → E) :
    toL2 P f = if h : MemLp f 2 P then h.toLp f else 0 :=
  (rfl)

/-- The class of a function that is not square integrable is `0`. -/
theorem toL2_of_not_memLp (h : ¬ MemLp f 2 P) : toL2 P f = 0 := by
  rw [toL2_def, dite_eq_right h]

end TauCeti

namespace MeasureTheory.MemLp

open TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  {f g : Ω → E}

/-- The class of a square-integrable function is its `MeasureTheory.MemLp.toLp`. -/
theorem toL2_eq_toLp (h : MemLp f 2 P) : toL2 P f = h.toLp f := by
  rw [toL2_def, dite_eq_left h]

/-- For a square-integrable `f`, the class `toL2 P f` is `f` almost everywhere. -/
theorem coeFn_toL2 (h : MemLp f 2 P) : toL2 P f =ᵐ[P] f := by
  rw [h.toL2_eq_toLp]
  exact h.coeFn_toLp

/-- Taking the `L²` class preserves sums of square-integrable functions. -/
theorem toL2_add (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    toL2 P (f + g) = toL2 P f + toL2 P g := by
  rw [(hf.add hg).toL2_eq_toLp, hf.toL2_eq_toLp, hg.toL2_eq_toLp, MemLp.toLp_add]

/-- Taking the `L²` class preserves differences of square-integrable functions. -/
theorem toL2_sub (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    toL2 P (f - g) = toL2 P f - toL2 P g := by
  rw [(hf.sub hg).toL2_eq_toLp, hf.toL2_eq_toLp, hg.toL2_eq_toLp, MemLp.toLp_sub]

/-- The inner product of the classes of two square-integrable functions is the integral of their
pointwise inner product. -/
theorem inner_toL2 {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) : ⟪toL2 P f, toL2 P g⟫_𝕜 = ∫ ω, ⟪f ω, g ω⟫_𝕜 ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL2, hg.coeFn_toL2] with ω h₁ h₂
  rw [h₁, h₂]

/-- Pulling back the class of an a.e. strongly measurable `f` along a measure-preserving `T`
gives the class of `f ∘ T`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.compMeasurePreserving_toL2
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}
    {T : Ω' → Ω} (hf : AEStronglyMeasurable f P) (hT : MeasurePreserving T Q P) :
    Lp.compMeasurePreserving T hT (toL2 P f) = toL2 Q (f ∘ T) := by
  by_cases h : MemLp f 2 P
  · rw [h.toL2_eq_toLp, (h.comp_measurePreserving hT).toL2_eq_toLp, Lp.toLp_compMeasurePreserving]
  have hn : ¬ MemLp (f ∘ T) 2 Q := by
    rw [← hT.map_eq] at h hf
    exact h ∘ (memLp_map_measure_iff hf hT.measurable.aemeasurable).2
  rw [toL2_of_not_memLp h, toL2_of_not_memLp hn, map_zero]

end MeasureTheory.MemLp

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  {f g : Ω → E}

/-- Functions that are equal almost everywhere have the same `L²` class, whether or not they are
square integrable. -/
theorem toL2_congr_ae (hfg : f =ᵐ[P] g) : toL2 P f = toL2 P g := by
  by_cases h : MemLp f 2 P
  · rw [h.toL2_eq_toLp, (h.ae_eq hfg).toL2_eq_toLp]
    exact MemLp.toLp_congr _ _ hfg
  · rw [toL2_of_not_memLp h, toL2_of_not_memLp fun h' ↦ h (h'.ae_eq hfg.symm)]

/-- The `L²` class of the zero function is zero. -/
@[simp]
theorem toL2_zero (P : Measure Ω) : toL2 P (0 : Ω → E) = 0 := by
  rw [MemLp.zero.toL2_eq_toLp, MemLp.toLp_zero]

/-- Taking the `L²` class commutes with negation, including outside `L²`. -/
@[simp]
theorem toL2_neg (f : Ω → E) : toL2 P (-f) = -toL2 P f := by
  by_cases hf : MemLp f 2 P
  · rw [hf.neg.toL2_eq_toLp, hf.toL2_eq_toLp, MemLp.toLp_neg]
  · rw [toL2_of_not_memLp (mt memLp_neg_iff.mp hf), toL2_of_not_memLp hf, neg_zero]

/-- Taking the `L²` class commutes with scalar multiplication, including outside `L²`. -/
@[simp]
theorem toL2_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (c : 𝕜) (f : Ω → E) : toL2 P (c • f) = c • toL2 P f := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hf : MemLp f 2 P
  · rw [(hf.const_smul c).toL2_eq_toLp, hf.toL2_eq_toLp, MemLp.toLp_const_smul]
  · have hcf : ¬ MemLp (c • f) 2 P := by
      intro h
      exact hf (by simpa [hc] using h.const_smul c⁻¹)
    rw [toL2_of_not_memLp hcf, toL2_of_not_memLp hf, smul_zero]

/-- Taking the `L²` class maps the span of square-integrable functions into the span of
their classes. -/
theorem toL2_mem_span_image {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {α : Type*} {g : α → Ω → E} {A : Set α} (hg : ∀ a ∈ A, MemLp (g a) 2 P)
    (hf : f ∈ Submodule.span 𝕜 (g '' A)) :
    toL2 P f ∈ Submodule.span 𝕜 ((toL2 P ∘ g) '' A) := by
  refine (Submodule.span_induction (p := fun f _ ↦ MemLp f 2 P ∧
    toL2 P f ∈ Submodule.span 𝕜 ((toL2 P ∘ g) '' A))
    ?_ ?_ ?_ ?_ hf).2
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hg a ha, Submodule.subset_span ⟨a, ha, rfl⟩⟩
  · exact ⟨MemLp.zero, by simp⟩
  · rintro f g _ _ ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, hf.toL2_add hg ▸ add_mem hf' hg'⟩
  · rintro c f _ ⟨hf, hf'⟩
    exact ⟨hf.const_smul c, toL2_smul c f ▸ Submodule.smul_mem _ c hf'⟩

/-- On a finite measure space the class of a constant function is `MeasureTheory.Lp.const`. -/
@[simp]
theorem toL2_const [IsFiniteMeasure P] (c : E) : toL2 P (fun _ ↦ c) = Lp.const 2 P c := by
  rw [(memLp_const c).toL2_eq_toLp, MemLp.toLp_const]

/-- Taking the `L²` class preserves finite sums of square-integrable functions. -/
theorem toL2_finsetSum {ι : Type*} {s : Finset ι} {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : toL2 P (∑ i ∈ s, f i) = ∑ i ∈ s, toL2 P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hf.1.toL2_add (memLp_finsetSum' s hf.2), ih hf.2]

end TauCeti

namespace MeasureTheory.Lp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]

/-- The class of a representative of `F : Lp E 2 P` is `F`. -/
@[simp]
theorem toL2_coeFn (F : Lp E 2 P) : TauCeti.toL2 P (F : Ω → E) = F := by
  rw [(Lp.memLp F).toL2_eq_toLp, Lp.toLp_coeFn]

end MeasureTheory.Lp

/-- The `L²` class of a continuous semilinear map applied pointwise to a representative
is the image of the original class under `ContinuousLinearMap.compLpL`. -/
theorem ContinuousLinearMap.toL2_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
    {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] (L : E →SL[σ] F) (Y : Lp E 2 P) :
    TauCeti.toL2 P (fun ω ↦ L (Y ω)) = L.compLpL 2 P Y := by
  rw [← Lp.toL2_coeFn (L.compLpL 2 P Y)]
  exact TauCeti.toL2_congr_ae (L.coeFn_compLpL Y).symm

namespace MeasureTheory.Lp

open scoped InnerProductSpace

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup H]

/-- The class of `⟪Y, h⟫` is the image of `Y` under the continuous conjugate-linear map of
`L²` spaces induced by `⟪·, h⟫`. -/
theorem toL2_inner_const_eq {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    (Y : Lp H 2 P) (h : H) :
    TauCeti.toL2 P (fun ω ↦ ⟪Y ω, h⟫_𝕜) = (innerSLFlip 𝕜 h).compLpL 2 P Y := by
  simpa only [innerSLFlip_apply_apply] using (innerSLFlip 𝕜 h).toL2_comp Y

end MeasureTheory.Lp
