/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Embedding
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection

/-!
# Hölder products of `Lᵖ` sections of vector bundles

Let `M` be a manifold modelled on a finite-dimensional real inner product space `E`, given by a
finite bundle atlas `A` of a real vector bundle `V₁`, and let `V₂` be a second real vector bundle
such that the closures of the chart domains of `A` lie in the base sets of the preferred
trivializations of `V₂`. At order zero the Sobolev space `W^{0,p}(V)` of
`TauCeti.SobolevSection` is the space `Lᵖ(V)` of sections whose readings in the charts lie in
`Lᵖ` (`TauCeti.SobolevSection.exists_represents_iff_forall_memLp_repr_coord`). This file places
pointwise products of such sections in `Lʳ`, for Hölder exponents:

* for exponents with `1/p + 1/q = 1/r`, applying `Lᵖ` sections of the hom bundle
  `x ↦ V₁ x →L[ℝ] V₂ x` to `L^q` sections of `V₁` pointwise is a continuous bilinear map into the
  `Lʳ` sections of `V₂`, which is a Hölder-type bound with a chart-dependent constant
  (`TauCeti.SobolevSection.homMulHolderL`; its counterpart for bordered surfaces is
  `TauCeti.BorderedSobolevSection.boundedHomMulL`);
* for a finite index type `ι`, a section `φ` of the bundle
  `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` in `L^{p₀}` and sections `s l` of `V₁`
  in `L^{p l}`, with `1/p₀ + ∑ₗ 1/p l = 1/r`, the section `x ↦ φ x (fun l ↦ s l x)` lies in `Lʳ`
  (`TauCeti.SobolevSection.exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv`).

Combined with the Sobolev embedding `W^{k,p}(V₁) → L^{p⋆}(V₁)`, `1/p⋆ = 1/p - k/n`, the last
statement places polynomial nonlinearities of `W^{k,p}` sections in a Lebesgue space
(`TauCeti.SobolevSection.exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv`):
for `φ` in `L^{p₀}` and `s` in `W^{k,p}`, the section `x ↦ φ x (fun _ ↦ s x)` lies in `Lʳ` when
`1/p₀ + |ι|/p⋆ = 1/r`. For instance on a compact manifold of dimension `4`, an essentially bounded
fibrewise bilinear map `Q` and `f ∈ W^{1,3}` give `f ∈ L^{12}` and `Q(f, f) ∈ L⁶`, since
`1/12 = 1/3 - 1/4` and `1/6 = 1/12 + 1/12`. This is the first step in bootstrapping the
regularity of solutions of quadratic elliptic equations `D f = Q(f, f)`. When `V₁` and `V₂` are
smooth and the coefficient is a continuous section `Q`, the condition on the charts of `A` can be
dropped and the product read in any finite bundle atlas of `V₂`
(`exists_represents_contMDiffSection_apply_const_of_inv_add_card_mul_inv_eq_inv`, in the namespace
`TauCeti.SobolevSection`): the product is built in an atlas of `V₁` satisfying the condition
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`), and Sobolev sections of smooth
bundles transfer between atlases
(`TauCeti.SobolevSection.transfersTo_of_contMDiffVectorBundle`).

The proofs work chart by chart. In a chart, the coordinates of the reading of `x ↦ φ x (s x)` are
finite combinations of products of coordinates of the readings of the factors
(`TauCeti.SobolevSection.exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul`,
`TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le`), and
these products lie in `Lʳ` by Hölder's inequality (`MeasureTheory.MemLp.mul`,
`MeasureTheory.MemLp.fun_prod`). Boundedness of the bilinear map needs no further estimate: it
follows from the closed graph theorem (`TauCeti.SectionChartData.bilinOfAeEq`).

## Main definitions

* `TauCeti.SobolevSection.homMulHolderL`: the action of `Lᵖ` hom sections on `L^q` sections with
  values in `Lʳ`, as a continuous bilinear map.

## Main results

* `TauCeti.SobolevSection.chartValueL_homMulHolderL_ae`,
  `TauCeti.SobolevSection.chartValueL_homMulHolderL_ae_coord`: in every chart the product is the
  pointwise application of the chart data, and of section representatives.
* `TauCeti.SobolevSection.exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv`:
  multilinear Hölder products lie in `Lʳ`.
* `TauCeti.SobolevSection.exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv`:
  polynomial nonlinearities of `W^{k,p}` sections lie in a Lebesgue space.
* `exists_represents_contMDiffSection_apply_const_of_inv_add_card_mul_inv_eq_inv`, in the
  namespace `TauCeti.SobolevSection`: the same for continuous coefficients, in any atlases of smooth
  bundles `V₁` and `V₂`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 2.4 (Hölder's inequality) and Theorem 4.12 (the Sobolev embedding).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

/-! ### Hom coefficients -/

section Hom

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [p.HolderTriple q r]

/-- **Products lie in `Lʳ`.** For `1/p + 1/q = 1/r`, an `Lᵖ` section `α` of the hom bundle and an
`L^q` section `ξ` of `V₁`, some `Lʳ` section of `V₂` has, in every chart, chart data equal almost
everywhere to the pointwise application of the chart data of `α` to those of `ξ`. -/
theorem hasAeProducts_hom_holder :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ p q r 0 0 0 :=
  hasAeProducts_hom_of_represents A h fun α ξ φ s hφ hs ↦
    exists_represents_iff_forall_memLp_repr_coord.2 fun j m ↦ by
      have hsub := image_ofBaseSet_subset A h j
      have hsub' := image_ofBaseSet_subset_image_hom (𝕜 := ℝ) A h j
      have hφ' := exists_represents_iff_forall_memLp_repr_coord.1 ⟨α, hφ⟩ j
      have hs' := exists_represents_iff_forall_memLp_repr_coord.1 ⟨ξ, hs⟩ j
      -- Each product of a coordinate of `φ` with a coordinate of `s` lies in `Lʳ`, by Hölder.
      obtain ⟨w, hw⟩ := exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul A h (k := 0)
        (φ := φ) (s := s) hsub (fun al ↦
          have hprod := ((hφ' al.1).mono_measure (Measure.restrict_mono hsub' le_rfl)).fun_mul
            ((hs' al.2).mono_measure (Measure.restrict_mono hsub le_rfl)) (r := r)
          ⟨hprod.toLp _, by rw [Wkp.value_zero]; exact hprod.coeFn_toLp⟩) m
      exact (Lp.memLp _).ae_eq hw

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Hölder multiplication of `Lᵖ` sections.** For `1/p + 1/q = 1/r`, applying `Lᵖ` sections of
the bundle `x ↦ V₁ x →L[ℝ] V₂ x` to `L^q` sections of `V₁` pointwise is a continuous bilinear map
into the `Lʳ` sections of `V₂`. -/
def homMulHolderL :
    SobolevSection (A.hom (𝕜 := ℝ) h) μ p 0 →L[ℝ]
      SobolevSection A μ q 0 →L[ℝ] SobolevSection (A.ofBaseSet h) μ r 0 :=
  SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (hasAeProducts_hom_holder A h)

/-- The chart data of `homMulHolderL α ξ` are the pointwise application of the chart data of `α` to
those of `ξ`. -/
theorem chartValueL_homMulHolderL_ae (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p 0)
    (ξ : SobolevSection A μ q 0) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r 0 j (homMulHolderL (r := r) A h α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ p 0 j α z
          (A.sectionChartData.chartValueL μ q 0 j ξ z) :=
  chartValueL_bilinOfAeEq_hom_ae (hasAeProducts_hom_holder A h) α ξ j

/-- **Sections.** If, in chart `j`, the chart data of `α` and `ξ` are the readings of sections `φ`
and `s`, those of `homMulHolderL α ξ` are the readings of `x ↦ φ x (s x)`. -/
theorem chartValueL_homMulHolderL_ae_coord {α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p 0}
    {ξ : SobolevSection A μ q 0} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ p 0 j α
      =ᵐ[μ.restrict (A.image j)] (A.hom (𝕜 := ℝ) h).coord j φ)
    (hs : A.sectionChartData.chartValueL μ q 0 j ξ =ᵐ[μ.restrict (A.image j)] A.coord j s) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r 0 j (homMulHolderL (r := r) A h α ξ)
      =ᵐ[μ.restrict (A.image j)] (A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) :=
  chartValueL_bilinOfAeEq_hom_ae_coord (hasAeProducts_hom_holder A h) hφ hs

end Hom

/-! ### Multilinear coefficients -/

section Multilinear

variable {ι : Type*} [Fintype ι] {p₀ r : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ r)]

/-- **Hölder products with multilinear coefficients lie in `Lʳ`.** Let `ι` be a finite index type
and let `1/p₀ + ∑ₗ 1/p l = 1/r`. If `φ` represents an `L^{p₀}` section of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and each `s l` represents an `L^{p l}`
section of `V₁`, then `x ↦ φ x (fun l ↦ s l x)` represents an `Lʳ` section of `V₂`. -/
theorem exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv {p : ι → ℝ≥0∞}
    [∀ l, Fact (1 ≤ p l)] (hr : p₀⁻¹ + ∑ l, (p l)⁻¹ = r⁻¹)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p₀ 0}
    {ξ : ∀ l, SobolevSection A μ (p l) 0}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ r 0, w.Represents fun x ↦ φ x fun l ↦ s l x := by
  classical
  have : ENNReal.HolderTriple p₀ (∑ l, (p l)⁻¹)⁻¹ r := ⟨by rw [inv_inv, hr]⟩
  obtain ⟨K, -, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le A h μ (ι := ι) r 0
  refine exists_represents_iff_forall_memLp_repr_coord.2 fun (j : Fin A.n) m ↦ ?_
  have hsub := image_ofBaseSet_subset A h j
  have hsub' : ((A.ofBaseSet h).image j : Set E) ⊆ (A.continuousMultilinearMap ℝ ι h).image j := by
    rw [image_continuousMultilinearMap]
    exact hsub
  -- Each product of a coordinate of `φ` with one coordinate of each `s l` lies in `Lʳ`, by
  -- Hölder's inequality for the finite product of the coordinates of the `s l`.
  have hprod (al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
      (ι → Fin (finrank ℝ F₁))) :
      MemLp (fun y ↦ (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
          ((A.continuousMultilinearMap ℝ ι h).coord j φ y) al.1 *
        ∏ l, (finBasis ℝ F₁).repr (A.coord j (s l) y) (al.2 l)) r
        (μ.restrict ((A.ofBaseSet h).image j)) :=
    ((exists_represents_iff_forall_memLp_repr_coord.1 ⟨α, hφ⟩ j al.1).mono_measure
      (Measure.restrict_mono hsub' le_rfl)).fun_mul
        (MemLp.fun_prod fun l _ ↦
          (exists_represents_iff_forall_memLp_repr_coord.1 ⟨ξ l, hs l⟩ j (al.2 l)).mono_measure
            (Measure.restrict_mono hsub le_rfl))
  obtain ⟨w, hw, -⟩ := hK hsub (fun al ↦ (hprod al).toLp _)
    (fun al ↦ by rw [Wkp.value_zero]; exact (hprod al).coeFn_toLp) m
  exact (Lp.memLp _).ae_eq hw

/-- **Polynomial nonlinearities of `W^{k,p}` sections.** On a compact manifold without boundary of
dimension `n`, given by a finite bundle atlas of a Hausdorff manifold, let `1/p⋆ = 1/p - k/n` with
`p⋆ < ∞`, and let `1/p₀ + |ι|/p⋆ = 1/r`. If `φ` represents an `L^{p₀}` section of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and `s` represents a `W^{k,p}` section
of `V₁`, then `x ↦ φ x (fun _ ↦ s x)` represents an `Lʳ` section of `V₂`. For `n = 4`, `k = 1`,
`p = 3`, `p₀ = ∞` and `|ι| = 2` this says that a bounded fibrewise bilinear map takes `W^{1,3}`
sections to `L⁶` sections. -/
theorem exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv [T2Space M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)] {p q : ℝ≥0∞}
    {k : ℕ} [Fact (1 ≤ p)] (hq : q ≠ ⊤) (hexp : q⁻¹ + k * (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hr : p₀⁻¹ + Fintype.card ι * q⁻¹ = r⁻¹)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p₀ 0}
    {ξ : SobolevSection A μ p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ξ.Represents s) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ r 0, w.Represents fun x ↦ φ x fun _ ↦ s x := by
  let _ : Fact (1 ≤ q) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  -- The Sobolev embedding places `s` in `L^{p⋆}`.
  have hemb := exists_sobolevEmbeddingL_of_inv_add_eq A μ 0 k hq hexp
  -- The embedding is stated on `W^{0 + k,p}`; `0 + k` is not syntactically `k`.
  rw [zero_add] at hemb
  obtain ⟨T, hT⟩ := hemb
  refine exists_represents_multilinear_apply_of_inv_add_sum_inv_eq_inv A h (p := fun _ ↦ q)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hr]) hφ
    (ξ := fun _ ↦ T ξ) fun _ i ↦ ?_
  exact (hT ξ i).trans (hs i)

/-- **Polynomial nonlinearities of `W^{k,p}` sections, in any atlases.** On a compact manifold
without boundary of dimension `n`, given by a finite bundle atlas `A` of a smooth vector bundle
`V₁` over a Hausdorff manifold, let `V₂` be a smooth vector bundle, let `1/p⋆ = 1/p - k/n` with
`p⋆ < ∞`, and let `|ι|/p⋆ = 1/r`. For a continuous section `Q` of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and a section `s` representing a
`W^{k,p}` section of `V₁` for `A`, the section `x ↦ Q x (fun _ ↦ s x)` represents an `Lʳ` section
of `V₂` for every finite bundle atlas `B` of `V₂`. Unlike
`TauCeti.SobolevSection.exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv`,
no condition relates the charts of `A` to the trivializations of `V₂`. -/
theorem exists_represents_contMDiffSection_apply_const_of_inv_add_card_mul_inv_eq_inv
    [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
    [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] (B : FiniteBundleAtlas E M F₂ V₂) {p q : ℝ≥0∞}
    {k : ℕ} [Fact (1 ≤ p)] (hq : q ≠ ⊤) (hexp : q⁻¹ + k * (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hr : Fintype.card ι * q⁻¹ = r⁻¹)
    (Q : Cₛ^0⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)⟯)
    {ξ : SobolevSection A μ p k} {s : ∀ x, V₁ x} (hs : ξ.Represents s) :
    ∃ w : SobolevSection B μ r 0, w.Represents fun x ↦ Q x fun _ ↦ s x := by
  have := A.compactSpace
  -- The product is built in an atlas of `V₁` whose chart domains have closures inside the base
  -- sets of the preferred trivializations of `V₂`, and then read in the charts of `B`.
  obtain ⟨A', hA'⟩ := exists_closure_dom_subset_baseSet (E := E) (M := M) (F := F₁) (V := V₁)
    (F' := F₂) (V' := V₂)
  obtain ⟨ξ', hξ'⟩ := transfersTo_iff.1
    (transfersTo_of_contMDiffVectorBundle (A := A) (B := A')) ξ s hs
  -- A continuous coefficient is an `L^∞` section.
  obtain ⟨w, hw⟩ := exists_represents_multilinear_apply_const_of_inv_add_card_mul_inv_eq_inv A' hA'
    (p₀ := ⊤) (r := r) hq hexp (by rwa [ENNReal.inv_top, zero_add])
    (chartValueL_ofContMDiffSection_ae (A'.continuousMultilinearMap ℝ ι hA') μ ⊤ 0 Q) hξ'
  exact transfersTo_iff.1 (transfersTo_of_contMDiffVectorBundle (A := A'.ofBaseSet hA') (B := B))
    w _ hw

end Multilinear

end SobolevSection

end TauCeti
