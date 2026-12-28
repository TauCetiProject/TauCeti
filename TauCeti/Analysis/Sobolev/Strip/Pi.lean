/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.Analysis.Sobolev.Strip.Frame

/-!
# Sobolev spaces of the strip with values in a finite product

For a finite family of normed spaces `V i` with subspaces `F₀ i` and `F₁ i`, a section of the strip
`ℝ × [0, 1]` with values in `∀ i, V i` and boundary values in the products of the `F₀ i` and of the
`F₁ i` is a family of sections with values in the `V i` and boundary values in `F₀ i` and `F₁ i`.
This file proves the corresponding statement for the closures `TauCeti.StripSobolev.jetClosure` of
the `Lᵖ` jets of the test sections, for every exponent `p ≥ 1`: they are identified by
`TauCeti.StripSobolev.jetClosurePiEquiv`, which acts on each component of the jet by taking
coordinates.

## Main definitions

* `TauCeti.StripSobolev.jetClosurePiEquiv`: the Sobolev space of the product is the product of the
  Sobolev spaces.

## Main results

* `TauCeti.StripSobolev.coeFn_jetClosurePiEquiv`: the jet of the section with given coordinates.
* `TauCeti.StripSobolev.coeFn_jetClosurePiEquiv_symm`: the jets of the coordinates of a section.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℝ (V i)] {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ∀ i, Submodule ℝ (V i)}

/-- A linear map which carries `F₀` into `G₀` and `F₁` into `G₁` carries test sections with boundary
values in `F₀` and `F₁` to test sections with boundary values in `G₀` and `G₁`. -/
private theorem clm_mem_testSection {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F₀ F₁ : Submodule ℝ X} {G₀ G₁ : Submodule ℝ Y}
    {A : X →L[ℝ] Y} (h₀ : MapsTo A F₀ G₀) (h₁ : MapsTo A F₁ G₁) :
    ∀ ξ ∈ testSection F₀ F₁, (fun z ↦ A (ξ z)) ∈ testSection G₀ G₁ := fun _ ↦
  frame_mem_testSection_of_mapsTo (Φ := fun _ ↦ A) contDiff_const (fun _ ↦ h₀) fun _ ↦ h₁

omit [Fintype ι] in
/-- The inclusion of a factor carries `F i` into the product of the `F j`. -/
private theorem mapsTo_single [DecidableEq ι] (F : ∀ i, Submodule ℝ (V i)) (i : ι) :
    MapsTo (ContinuousLinearMap.single ℝ V i) (F i) (Submodule.pi univ F) := fun x hx j _ ↦ by
  rcases eq_or_ne j i with rfl | h
  · simpa using hx
  · simp [h]

omit [Fintype ι] in
/-- A coordinate carries the product of the `F j` into `F i`. -/
private theorem mapsTo_proj (F : ∀ i, Submodule ℝ (V i)) (i : ι) :
    MapsTo (ContinuousLinearMap.proj (R := ℝ) (φ := V) i) (Submodule.pi univ F) (F i) :=
  fun _ hx ↦ hx i (mem_univ i)

variable (p F₀ F₁) in
/-- The coordinates of a section with values in the product. -/
private def coordL : jetClosure p (testSection (Submodule.pi univ F₀) (Submodule.pi univ F₁)) →L[ℝ]
    ∀ i, jetClosure p (testSection (F₀ i) (F₁ i)) :=
  .pi fun i ↦ constFrameL (.proj i) (clm_mem_testSection (mapsTo_proj F₀ i) (mapsTo_proj F₁ i))

private theorem coeFn_coordL
    (y : jetClosure p (testSection (Submodule.pi univ F₀) (Submodule.pi univ F₁))) (i : ι) :
    (coordL p F₀ F₁ y i : Lp (V i × V i × V i) p stripMeasure) =ᵐ[stripMeasure] fun z ↦
      (((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).1 i,
        ((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).2.1 i,
        ((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).2.2 i) := by
  rw [coordL, ContinuousLinearMap.pi_apply]
  exact coeFn_constFrameL _ (clm_mem_testSection (mapsTo_proj F₀ i) (mapsTo_proj F₁ i)) y

variable (p F₀ F₁) in
/-- The section with values in the product with the given coordinates. -/
private def sumL [DecidableEq ι] : (∀ i, jetClosure p (testSection (F₀ i) (F₁ i))) →L[ℝ]
    jetClosure p (testSection (Submodule.pi univ F₀) (Submodule.pi univ F₁)) :=
  ∑ i, (constFrameL (.single ℝ V i)
    (clm_mem_testSection (mapsTo_single F₀ i) (mapsTo_single F₁ i))).comp (.proj i)

private theorem coeFn_sumL [DecidableEq ι] (x : ∀ i, jetClosure p (testSection (F₀ i) (F₁ i))) :
    (sumL p F₀ F₁ x : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).1,
        fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).2.1,
        fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).2.2) := by
  have hA (i : ι) := clm_mem_testSection (mapsTo_single F₀ i) (mapsTo_single F₁ i)
  have h : (sumL p F₀ F₁ x : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) =
      ∑ i, (constFrameL (.single ℝ V i) (hA i) (x i) :
        Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) := by
    simp only [sumL, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Submodule.coe_sum]
  rw [h]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (constFrameL (.single ℝ V i) (hA i) (x i) :
      Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure),
    ae_all_iff.2 fun i ↦ coeFn_constFrameL (.single ℝ V i) (hA i) (x i)] with z h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ h₂ i]
  simp only [ContinuousLinearMap.single_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sum, Prod.snd_sum] <;>
    exact Finset.univ_sum_single _

open scoped Classical in
variable (p F₀ F₁) in
/-- **Sobolev sections with values in a product.** Families of Sobolev sections of the strip with
values in the `V i` and boundary values in `F₀ i` and `F₁ i` are Sobolev sections with values in
`∀ i, V i` and boundary values in the products of the `F₀ i` and of the `F₁ i`. -/
def jetClosurePiEquiv : (∀ i, jetClosure p (testSection (F₀ i) (F₁ i))) ≃L[ℝ]
    jetClosure p (testSection (Submodule.pi univ F₀) (Submodule.pi univ F₁)) :=
  .ofContinuousLinearMap (sumL p F₀ F₁) (coordL p F₀ F₁)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| Lp.ext <| by
      filter_upwards [coeFn_sumL (coordL p F₀ F₁ y), ae_all_iff.2 (coeFn_coordL y)] with z h₁ h₂
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h₁]
      simp only [h₂, Prod.mk.eta])
    (ContinuousLinearMap.ext fun x ↦ funext fun i ↦ Subtype.ext <| Lp.ext <| by
      filter_upwards [coeFn_coordL (sumL p F₀ F₁ x) i, coeFn_sumL x] with z h₁ h₂
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h₁]
      simp only [h₂, Prod.mk.eta])

/-- The jet of the section with coordinates `x` consists of the jets of the `x i`. -/
theorem coeFn_jetClosurePiEquiv (x : ∀ i, jetClosure p (testSection (F₀ i) (F₁ i))) :
    (jetClosurePiEquiv p F₀ F₁ x : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure)
      =ᵐ[stripMeasure]
      fun z ↦ (fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).1,
        fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).2.1,
        fun i ↦ ((x i : Lp (V i × V i × V i) p stripMeasure) z).2.2) := by
  classical
  rw [jetClosurePiEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact coeFn_sumL x

/-- The jets of the coordinates of a section are the coordinates of its jet. -/
theorem coeFn_jetClosurePiEquiv_symm
    (y : jetClosure p (testSection (Submodule.pi univ F₀) (Submodule.pi univ F₁))) (i : ι) :
    ((jetClosurePiEquiv p F₀ F₁).symm y i : Lp (V i × V i × V i) p stripMeasure)
      =ᵐ[stripMeasure] fun z ↦
      (((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).1 i,
        ((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).2.1 i,
        ((y : Lp ((∀ i, V i) × (∀ i, V i) × (∀ i, V i)) p stripMeasure) z).2.2 i) := by
  rw [jetClosurePiEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]
  exact coeFn_coordL y i

end TauCeti.StripSobolev
