/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.SeparatelyContinuous
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Atlas.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Algebra

/-!
# Continuous multilinear maps on Sobolev sections

Let `A` be a finite bundle atlas of a real vector bundle `V₁` over a manifold modelled on a real
inner product space `E`, and `V₂` a real vector bundle such that the closures of the chart domains
of `A` lie in the base sets of the preferred trivializations of `V₂`. For a finite index type `ι`,
a section `φ` of the bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` acts on
sections `s l` of `V₁` by `x ↦ φ x (fun l ↦ s l x)`. This file makes these products into continuous
multilinear maps of Sobolev sections, depending linearly and continuously on the coefficient `φ`.

For a compact smooth manifold without boundary of dimension `n`, `1 ≤ p ≤ ∞` and `k > n / p`, this
gives a continuous linear map

`W^{k,p}(Mult(V₁, …, V₁; V₂)) → L(W^{k,p}(V₁), …, W^{k,p}(V₁); W^{k,p}(V₂))`

(`TauCeti.SobolevSection.multilinearApplyOfFinrankLtL`), which is the multilinear form of the
algebra property of `W^{k,p}`. In particular there is a constant `C` with
`‖φ(s₁, …, sₘ)‖ ≤ C ‖φ‖ ‖s₁‖ ⋯ ‖sₘ‖` in the `W^{k,p}` norms (`ContinuousLinearMap.le_opNorm` and
`ContinuousMultilinearMap.le_opNorm`). For smooth bundles and a `Cᵏ` coefficient the product is
available between any finite bundle atlases of `V₁` and `V₂`
(`TauCeti.SobolevSection.multilinearOfFinrankLtL`); this is the form in which the nonlinear terms
of semilinear equations act on `W^{k,p}` sections. Both endpoints `p = 1` and `p = ∞` are included.

For coefficients in `W^{k,p}` and sections in `W^{k,∞}` the product lies in `W^{k,p}` at every order
`k` and for every `1 ≤ p ≤ ∞` (`TauCeti.SobolevSection.multilinearApplyTopL`).

## The argument

That the products lie in the target space is the analytic input. For `p < ∞` it is
`TauCeti.SobolevSection.exists_represents_multilinear_apply_of_finrank_lt_mul`; for sections in
`W^{k,∞}` it is proved here, from the Euclidean fact that multiplication by finitely many elements
of `W^{k,∞}` preserves `W^{k,p}` (`TauCeti.Wkp.exists_value_ae_eq_mul_prod_top`).

Continuity needs no further estimate, as for bilinear products
(`TauCeti.SectionChartData.bilinOfAeEq`). In every chart the chart data of the product are the chart
data of the coefficient applied to those of the factors. Convergence of Sobolev sections gives
almost everywhere convergence of their chart data along a subsequence
(`TauCeti.SectionChartData.chartValueL_ae_eq_of_tendsto`), so the product has closed graph in each
variable and is separately continuous. A separately continuous multilinear map on Banach spaces is
continuous (`MultilinearMap.continuous_of_forall_continuous_update`), and one that is also
continuous in a linear parameter is bounded jointly in the parameter and the variables
(`LinearMap.exists_forall_norm_apply_le_mul_prod`).

## Main definitions

* `TauCeti.SobolevSection.multilinearOfRepresents`: a fibrewise multilinear map whose products of
  Sobolev sections are Sobolev sections, as a continuous multilinear map.
* `TauCeti.SobolevSection.multilinearApplyOfRepresents`: the same with Sobolev coefficients, as a
  continuous linear map of the coefficient.
* `TauCeti.SobolevSection.multilinearApplyTopL`: `W^{k,p}` coefficients on `W^{k,∞}` sections.
* `TauCeti.SobolevSection.multilinearApplyOfFinrankLtL`: `W^{k,p}` coefficients on `W^{k,p}`
  sections, for `k > n / p`.
* `TauCeti.SobolevSection.multilinearOfFinrankLtL`: `Cᵏ` coefficients on `W^{k,p}` sections, for
  `k > n / p`, in arbitrary finite bundle atlases of smooth bundles.

## Main results

* `TauCeti.SobolevSection.exists_represents_multilinear_apply_top`: `W^{k,p}` multilinear
  coefficients send `W^{k,∞}` sections to `W^{k,p}` sections.
* For each definition `f`, a theorem `represents_f` stating that representatives of the coefficient
  and the factors give a representative of the product, which determines it
  (`TauCeti.SobolevSection.eq_of_ae_eq_coord`). For the first four definitions there is also
  `chartValueL_f_ae`, the formula for the chart data.

The corresponding maps on Bessel-potential spaces `H^{s,p}`, for `1 < p < ∞` and `s p > n`, are
`TauCeti.SquareChartPartition.besselPotentialMultilinearApplyOfFinrankLtL` and
`TauCeti.SquareChartPartition.besselPotentialMultilinearOfFinrankLtL`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  {A : FiniteBundleAtlas E M F₁ V₁}
  {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet}
  {ι : Type*} [Fintype ι] {μ : Measure E} [μ.IsAddHaarMeasure]

variable (A h ι) in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] in
private theorem image_subset_image_continuousMultilinearMap (j : Fin A.n) :
    (A.image j : Set E) ⊆ (A.continuousMultilinearMap ℝ ι h).image j :=
  SetLike.coe_subset_coe.2 (image_continuousMultilinearMap j).ge

section General

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {k k' m : ℕ}

/-- An element whose chart data are the reading of `φ` applied to the chart data of the `ξ l` is
represented by `x ↦ φ x (fun l ↦ s l x)`, when `s l` represents `ξ l`. The reading of `φ` is only
needed almost everywhere, as a function `Ψ j` in chart `j`. -/
private theorem represents_of_chartValueL_ae_eq {w : SobolevSection (A.ofBaseSet h) μ r m}
    {ξ : ι → SobolevSection A μ p k} {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l))
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)}
    {Ψ : Fin A.n → E → ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂}
    (hΨ : ∀ j, Ψ j =ᵐ[μ.restrict (A.image j)] (A.continuousMultilinearMap ℝ ι h).coord j φ)
    (hw : ∀ j : Fin A.n, (A.ofBaseSet h).sectionChartData.chartValueL μ r m j w
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        Ψ j z fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) z) :
    w.Represents fun x ↦ φ x fun l ↦ s l x := fun j ↦ by
  refine ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j) ?_
  filter_upwards [hw j, hΨ j, ae_all_iff.2 fun l ↦ hs l j,
    ae_restrict_mem (A.image j).isOpen.measurableSet] with z hz hΨz hsz hzj
  rw [hz, hΨz]
  simp only [hsz]
  exact A.coord_continuousMultilinearMap_apply h j φ s hzj

/-! ### A fixed fibrewise multilinear map -/

section Fixed

variable {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)}
  (H : ∀ (ξ : ι → SobolevSection A μ p k) (s : ι → ∀ x, V₁ x), (∀ l, (ξ l).Represents (s l)) →
    ∃ w : SobolevSection (A.ofBaseSet h) μ r m, w.Represents fun x ↦ φ x fun l ↦ s l x)

/-- The product, before multilinearity and continuity are established. -/
private def multilinearAux (ξ : ι → SobolevSection A μ p k) :
    SobolevSection (A.ofBaseSet h) μ r m :=
  (H ξ (fun l ↦ (ξ l).representative) fun l ↦ (ξ l).represents_representative).choose

/-- In chart `j`, the chart data of the product are the reading of `φ` applied to the chart
data of the factors. -/
private theorem chartValueL_multilinearAux_ae (ξ : ι → SobolevSection A μ p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearAux H ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦ (A.continuousMultilinearMap ℝ ι h).coord j φ z
        fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) z := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (A.image_ofBaseSet j).ge) ((H ξ (fun l ↦ (ξ l).representative)
        fun l ↦ (ξ l).represents_representative).choose_spec j),
    ae_all_iff.2 fun l ↦ (ξ l).represents_representative j,
    ae_restrict_mem (A.image j).isOpen.measurableSet] with z hz hξ hzj
  simp only [hξ]
  rw [A.coord_continuousMultilinearMap_apply h j φ _ hzj]
  exact hz

omit [Fintype ι] in
/-- The product of sections represented by `s l` is represented by `x ↦ φ x (fun l ↦ s l x)`, not
only for the chosen representatives. -/
private theorem represents_multilinearAux [Finite ι] {ξ : ι → SobolevSection A μ p k}
    {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearAux H ξ).Represents fun x ↦ φ x fun l ↦ s l x := by
  have := Fintype.ofFinite ι
  exact represents_of_chartValueL_ae_eq hs (fun _ ↦ .rfl) (chartValueL_multilinearAux_ae H ξ)

omit [Fintype ι] in
/-- The section representing the product after one factor is replaced. -/
private theorem represents_multilinearAux_update [Finite ι] [DecidableEq ι]
    {ξ : ι → SobolevSection A μ p k} {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l)) (i : ι)
    {η : SobolevSection A μ p k} {t : ∀ x, V₁ x} (ht : η.Represents t) :
    (multilinearAux H (update ξ i η)).Represents fun x ↦ φ x (update (fun l ↦ s l x) i (t x)) := by
  have hst (l : ι) : (update ξ i η l).Represents (update s i t l) := by
    obtain rfl | hl := eq_or_ne l i
    · simpa using ht
    · simpa [hl] using hs l
  convert! represents_multilinearAux H hst using 3 with x
  exact funext fun l ↦ (apply_update (fun _ (f : ∀ x, V₁ x) ↦ f x) s i t l).symm

/-- The product as a multilinear map, before continuity is established. -/
private def multilinearₗ :
    (ι → SobolevSection A μ p k) →ₘₗ[ℝ] SobolevSection (A.ofBaseSet h) μ r m where
  toFun := multilinearAux H
  map_update_add' ξ i η η' := by
    have hξ l := (ξ l).represents_representative
    have hη := η.represents_representative
    have hη' := η'.represents_representative
    refine eq_of_ae_eq_coord (represents_multilinearAux_update H hξ i (hη.add hη')) ?_
    convert! (represents_multilinearAux_update H hξ i hη).add
      (represents_multilinearAux_update H hξ i hη') using 5 with x
    exact (φ x).map_update_add _ i _ _
  map_update_smul' ξ i c η := by
    have hξ l := (ξ l).represents_representative
    have hη := η.represents_representative
    refine eq_of_ae_eq_coord (represents_multilinearAux_update H hξ i (hη.smul c)) ?_
    convert! (represents_multilinearAux_update H hξ i hη).smul c using 5 with x
    exact (φ x).map_update_smul _ i _ _

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- The product is continuous in each factor, by the closed graph theorem. -/
private theorem continuous_multilinearₗ_update [DecidableEq ι] (ξ : ι → SobolevSection A μ p k)
    (i : ι) : Continuous fun η ↦ multilinearₗ H (update ξ i η) := by
  refine ((multilinearₗ H).toLinearMap ξ i).continuous_of_seq_closed_graph fun u η z hu hz ↦
    SectionChartData.eq_of_chartValueL_ae_eq fun j ↦ ?_
  -- In chart `j` the chart data of the product depend on those of the factor `i` through the
  -- pointwise continuous linear maps given by the reading of `φ` and the other factors.
  let Φ (y : E) : F₁ →L[ℝ] F₂ :=
    ((A.continuousMultilinearMap ℝ ι h).coord j φ y).toContinuousLinearMap
      (fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) y) i
  have hΦ (η : SobolevSection A μ p k) :
      (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearAux H (update ξ i η))
        =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
          fun y ↦ Φ y (A.sectionChartData.chartValueL μ p k j η y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j)
      (chartValueL_multilinearAux_ae H (update ξ i η) j)] with y hy
    rw [hy]
    exact congrArg _ (funext fun l ↦ apply_update
      (fun _ (w : SobolevSection A μ p k) ↦ A.sectionChartData.chartValueL μ p k j w y) ξ i η l)
  exact (SectionChartData.chartValueL_ae_eq_of_tendsto (C := (A.ofBaseSet h).sectionChartData)
    (C' := A.sectionChartData) (i' := j) (image_ofBaseSet_subset A h j) Φ hu hz
    fun n ↦ hΦ (u n)).trans (hΦ η).symm

/-- **Fibrewise multilinear maps on Sobolev sections.** Let `φ x` be continuous multilinear maps
from the fibres of `V₁` to those of `V₂`, and suppose that `x ↦ φ x (fun l ↦ s l x)` represents a
`W^{m,r}` section of `V₂` whenever the `s l` represent `W^{k,p}` sections of `V₁`. Then this is a
continuous multilinear map from `W^{k,p}(V₁)` to `W^{m,r}(V₂)`. Nothing is assumed about the
dependence of `φ x` on `x`. The product is characterized by
`TauCeti.SobolevSection.represents_multilinearOfRepresents`. -/
def multilinearOfRepresents : ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A μ p k)
    (SobolevSection (A.ofBaseSet h) μ r m) :=
  { multilinearₗ H with
    cont := by
      classical
      exact (multilinearₗ H).continuous_of_forall_continuous_update
        (continuous_multilinearₗ_update H) }

/-- If `s l` represents `ξ l`, then `x ↦ φ x (fun l ↦ s l x)` represents
`multilinearOfRepresents H ξ`. -/
theorem represents_multilinearOfRepresents {ξ : ι → SobolevSection A μ p k} {s : ι → ∀ x, V₁ x}
    (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearOfRepresents H ξ).Represents fun x ↦ φ x fun l ↦ s l x :=
  represents_multilinearAux H hs

/-- The chart data of `multilinearOfRepresents H ξ` are the reading of `φ` applied to the chart
data of the `ξ l`. -/
theorem chartValueL_multilinearOfRepresents_ae (ξ : ι → SobolevSection A μ p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearOfRepresents H ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦ (A.continuousMultilinearMap ℝ ι h).coord j φ z
        fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) z :=
  chartValueL_multilinearAux_ae H ξ j

end Fixed

/-! ### Sobolev coefficients -/

section Coefficients

variable [IsManifold 𝓘(ℝ, E) 1 M]
  (H : ∀ (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k')
    (ξ : ι → SobolevSection A μ p k)
    (φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)) (s : ι → ∀ x, V₁ x),
    α.Represents φ → (∀ l, (ξ l).Represents (s l)) →
      ∃ w : SobolevSection (A.ofBaseSet h) μ r m, w.Represents fun x ↦ φ x fun l ↦ s l x)

/-- The product with a fixed coefficient `α`, formed with its chosen representative. -/
private def multilinearApplyAux (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k') :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A μ p k)
      (SobolevSection (A.ofBaseSet h) μ r m) :=
  multilinearOfRepresents fun ξ s hs ↦ H α ξ _ s α.represents_representative hs

/-- In chart `j`, the chart data of the product are the chart data of the coefficient applied to
those of the factors. -/
private theorem chartValueL_multilinearApplyAux_ae
    (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k')
    (ξ : ι → SobolevSection A μ p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearApplyAux H α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.continuousMultilinearMap ℝ ι h).sectionChartData.chartValueL μ q k' j α z
          fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) z := by
  filter_upwards [chartValueL_multilinearOfRepresents_ae
      (fun ξ s hs ↦ H α ξ _ s α.represents_representative hs) ξ j,
    ae_restrict_of_ae_restrict_of_subset
      (image_subset_image_continuousMultilinearMap A h ι j)
      (α.represents_representative j)] with z hz hα
  exact hz.trans (DFunLike.congr_fun hα.symm _)

/-- The product of represented sections, for every representative of the coefficient. -/
private theorem represents_multilinearApplyAux
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k'} {ξ : ι → SobolevSection A μ p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearApplyAux H α ξ).Represents fun x ↦ φ x fun l ↦ s l x :=
  represents_of_chartValueL_ae_eq hs (fun j ↦ ae_restrict_of_ae_restrict_of_subset
    (image_subset_image_continuousMultilinearMap A h ι j) (hφ j))
    (chartValueL_multilinearApplyAux_ae H α ξ)

/-- The product as a linear map of the coefficient into multilinear maps. -/
private def multilinearApplyₗ : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k' →ₗ[ℝ]
    (ι → SobolevSection A μ p k) →ₘₗ[ℝ] SobolevSection (A.ofBaseSet h) μ r m where
  toFun α := (multilinearApplyAux H α).toMultilinearMap
  map_add' α β := MultilinearMap.ext fun ξ ↦ by
    have hξ l := (ξ l).represents_representative
    have hα := α.represents_representative
    have hβ := β.represents_representative
    exact eq_of_ae_eq_coord (represents_multilinearApplyAux H (hα.add hβ) hξ)
      ((represents_multilinearApplyAux H hα hξ).add (represents_multilinearApplyAux H hβ hξ))
  map_smul' c α := MultilinearMap.ext fun ξ ↦ by
    have hξ l := (ξ l).represents_representative
    have hα := α.represents_representative
    exact eq_of_ae_eq_coord (represents_multilinearApplyAux H (hα.smul c) hξ)
      ((represents_multilinearApplyAux H hα hξ).smul c)

/-- The product is continuous in the coefficient, by the closed graph theorem. -/
private theorem continuous_multilinearApplyₗ_apply (ξ : ι → SobolevSection A μ p k) :
    Continuous fun α ↦ multilinearApplyₗ H α ξ := by
  let g : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k' →ₗ[ℝ]
      SobolevSection (A.ofBaseSet h) μ r m :=
    { toFun α := multilinearApplyₗ H α ξ
      map_add' α β := by simp
      map_smul' c α := by simp }
  refine g.continuous_of_seq_closed_graph fun u α z hu hz ↦
    SectionChartData.eq_of_chartValueL_ae_eq fun j ↦ ?_
  have hsub := image_ofBaseSet_subset A h j
  -- The chart data of the product are those of the coefficient evaluated at the chart data of `ξ`.
  let Φ (y : E) : ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂ →L[ℝ] F₂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : ι ↦ F₁) F₂
      fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) y
  have hΦ (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k') :
      (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearApplyAux H α ξ)
        =ᵐ[μ.restrict ((A.ofBaseSet h).image j)] fun y ↦
          Φ y ((A.continuousMultilinearMap ℝ ι h).sectionChartData.chartValueL μ q k' j α y) :=
    ae_restrict_of_ae_restrict_of_subset hsub (chartValueL_multilinearApplyAux_ae H α ξ j)
  exact (SectionChartData.chartValueL_ae_eq_of_tendsto (C := (A.ofBaseSet h).sectionChartData)
    (C' := (A.continuousMultilinearMap ℝ ι h).sectionChartData) (i' := j)
    (hsub.trans (image_subset_image_continuousMultilinearMap A h ι j)) Φ hu hz
    fun n ↦ hΦ (u n)).trans (hΦ α).symm

/-- **Sobolev coefficients of multilinear maps.** Suppose that `x ↦ φ x (fun l ↦ s l x)` represents
a `W^{m,r}` section of `V₂` whenever `φ` represents a `W^{k',q}` section of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and the `s l` represent `W^{k,p}`
sections of `V₁`. Then this product is a continuous linear map of the coefficient into the Banach
space of continuous multilinear maps from `W^{k,p}(V₁)` to `W^{m,r}(V₂)`. The product is
characterized by `TauCeti.SobolevSection.represents_multilinearApplyOfRepresents`. -/
def multilinearApplyOfRepresents :
    SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k' →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A μ p k)
        (SobolevSection (A.ofBaseSet h) μ r m) :=
  MultilinearMap.mkContinuousLinear (multilinearApplyₗ H) _
    ((multilinearApplyₗ H).exists_forall_norm_apply_le_mul_prod
      (fun α ↦ (multilinearApplyAux H α).cont)
      (continuous_multilinearApplyₗ_apply H)).choose_spec.2

/-- If `φ` represents `α` and `s l` represents `ξ l`, then `x ↦ φ x (fun l ↦ s l x)` represents
`multilinearApplyOfRepresents H α ξ`. -/
theorem represents_multilinearApplyOfRepresents
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k'} {ξ : ι → SobolevSection A μ p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearApplyOfRepresents H α ξ).Represents fun x ↦ φ x fun l ↦ s l x :=
  represents_multilinearApplyAux H hφ hs

/-- The chart data of `multilinearApplyOfRepresents H α ξ` are the pointwise application of the
chart data of `α` to those of the `ξ l`. -/
theorem chartValueL_multilinearApplyOfRepresents_ae
    (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ q k')
    (ξ : ι → SobolevSection A μ p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ r m j (multilinearApplyOfRepresents H α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.continuousMultilinearMap ℝ ι h).sectionChartData.chartValueL μ q k' j α z
          fun l ↦ A.sectionChartData.chartValueL μ p k j (ξ l) z :=
  chartValueL_multilinearApplyAux_ae H α ξ j

end Coefficients

end General

/-! ### Bounded weak derivatives -/

section Top

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **Multilinear coefficients on `W^{k,∞}` sections.** For every order `k` and every `1 ≤ p ≤ ∞`,
if `φ` represents a `W^{k,p}` section of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and each `s l` represents a `W^{k,∞}`
section of `V₁`, then `x ↦ φ x (fun l ↦ s l x)` represents a `W^{k,p}` section of `V₂`. -/
theorem exists_represents_multilinear_apply_top
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k} {ξ : ι → SobolevSection A μ ∞ k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents fun x ↦ φ x fun l ↦ s l x := by
  classical
  refine exists_represents_iff_forall_exists_value_ae_eq.2 fun j m ↦ ?_
  have hsub := image_ofBaseSet_subset A h j
  have hsub' := hsub.trans (image_subset_image_continuousMultilinearMap A h ι j)
  -- The coordinates of the readings of `φ` and the `s l`, restricted to the chart image of `V₂`.
  let a (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      Wkp μ ((A.ofBaseSet h).image j) p k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub') k
      ((α : (A.continuousMultilinearMap ℝ ι h).sectionChartData.SobolevData μ p k) j o)
  let b (l : ι) (o : Fin (finrank ℝ F₁)) : Wkp μ ((A.ofBaseSet h).image j) ∞ k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub) k
      ((ξ l : A.sectionChartData.SobolevData μ ∞ k) j o)
  have ha (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      (Wkp.value k (a o) : E → ℝ) =ᵐ[μ.restrict ((A.ofBaseSet h).image j)] fun y ↦
        (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
          ((A.continuousMultilinearMap ℝ ι h).coord j φ y) o :=
    (Wkp.value_restrictL_ae _ k _).trans (ae_restrict_of_ae_restrict_of_subset hsub'
      (SectionChartData.value_ae_eq_repr_coord (hφ j) o))
  have hb (l : ι) (o : Fin (finrank ℝ F₁)) : (Wkp.value k (b l o) : E → ℝ)
      =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ F₁).repr (A.coord j (s l) y) o :=
    (Wkp.value_restrictL_ae _ k _).trans (ae_restrict_of_ae_restrict_of_subset hsub
      (SectionChartData.value_ae_eq_repr_coord (hs l j) o))
  -- Each product of a coordinate of `φ` with one coordinate of each `s l` lies in `W^{k,p}`.
  obtain ⟨K, -, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le A h μ (ι := ι) p k
  choose w hw using fun al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
    (ι → Fin (finrank ℝ F₁)) ↦ Wkp.exists_value_ae_eq_mul_prod_top Finset.univ k (a al.1)
      fun l ↦ b l (al.2 l)
  refine (hK hsub w (fun al ↦ (hw al).trans ?_) m).imp fun _ ↦ And.left
  filter_upwards [ha al.1, ae_all_iff.2 fun l ↦ hb l (al.2 l)] with y h₁ h₂
  simp only [h₁, h₂]

variable [IsManifold 𝓘(ℝ, E) 1 M]

variable (A h ι μ p k) in
/-- **Multilinear maps on `W^{k,∞}` sections.** For every order `k` and every `1 ≤ p ≤ ∞`, applying
`W^{k,p}` sections of the bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` to
`W^{k,∞}` sections of `V₁` pointwise is a continuous linear map of the coefficient into the
continuous multilinear maps from `W^{k,∞}(V₁)` to `W^{k,p}(V₂)`. At `p = ∞` this is the multilinear
form of the algebra property of `W^{k,∞}`. -/
def multilinearApplyTopL :
    SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A μ ∞ k)
        (SobolevSection (A.ofBaseSet h) μ p k) :=
  multilinearApplyOfRepresents fun _ _ _ _ hφ hs ↦ exists_represents_multilinear_apply_top hφ hs

/-- If `φ` represents `α` and `s l` represents `ξ l`, then `x ↦ φ x (fun l ↦ s l x)` represents
`multilinearApplyTopL A h ι μ p k α ξ`. -/
theorem represents_multilinearApplyTopL
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k} {ξ : ι → SobolevSection A μ ∞ k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearApplyTopL A h ι μ p k α ξ).Represents fun x ↦ φ x fun l ↦ s l x :=
  represents_multilinearApplyOfRepresents _ hφ hs

/-- The chart data of `multilinearApplyTopL A h ι μ p k α ξ` are the pointwise application of the
chart data of `α` to those of the `ξ l`. -/
theorem chartValueL_multilinearApplyTopL_ae
    (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k)
    (ξ : ι → SobolevSection A μ ∞ k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ p k j (multilinearApplyTopL A h ι μ p k α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.continuousMultilinearMap ℝ ι h).sectionChartData.chartValueL μ p k j α z
          fun l ↦ A.sectionChartData.chartValueL μ ∞ k j (ξ l) z :=
  chartValueL_multilinearApplyOfRepresents_ae _ α ξ j

end Top

/-! ### The range `k > n / p` -/

section FinrankLt

variable [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- The multilinear products for `k p > n`, with the endpoint `p = ∞` included. -/
private theorem exists_represents_multilinear_apply (hk : (finrank ℝ E : ℝ≥0∞) < k * p)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k}
    {ξ : ι → SobolevSection A volume p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) volume p k, w.Represents fun x ↦ φ x fun l ↦ s l x := by
  obtain rfl | hp := eq_or_ne p ∞
  · exact exists_represents_multilinear_apply_top hφ hs
  · refine exists_represents_multilinear_apply_of_finrank_lt_mul A h ?_ hφ hs
    simpa using (ENNReal.toReal_lt_toReal (by simp) (ENNReal.mul_ne_top (by simp) hp)).2 hk

variable (A h ι) in
/-- **Multilinear maps on `W^{k,p}` for `k p > n`.** On a compact manifold of dimension `n` without
boundary, given by a finite bundle atlas of a Hausdorff manifold, for `1 ≤ p ≤ ∞` and `k > n / p`,
applying `W^{k,p}` sections of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` to `W^{k,p}` sections of `V₁` pointwise
is a continuous linear map of the coefficient into the Banach space of continuous multilinear maps
from `W^{k,p}(V₁)` to `W^{k,p}(V₂)`. The condition `k > n / p` is stated as `n < k p` in `ℝ≥0∞`; at
`p = ∞` it says `k ≠ 0`, and `TauCeti.SobolevSection.multilinearApplyTopL` covers `k = 0`. -/
def multilinearApplyOfFinrankLtL (hk : (finrank ℝ E : ℝ≥0∞) < k * p) :
    SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A volume p k)
        (SobolevSection (A.ofBaseSet h) volume p k) :=
  multilinearApplyOfRepresents fun _ _ _ _ hφ hs ↦ exists_represents_multilinear_apply hk hφ hs

/-- If `φ` represents `α` and `s l` represents `ξ l`, then `x ↦ φ x (fun l ↦ s l x)` represents
`multilinearApplyOfFinrankLtL A h ι hk α ξ`. -/
theorem represents_multilinearApplyOfFinrankLtL (hk : (finrank ℝ E : ℝ≥0∞) < k * p)
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k}
    {ξ : ι → SobolevSection A volume p k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearApplyOfFinrankLtL A h ι hk α ξ).Represents fun x ↦ φ x fun l ↦ s l x :=
  represents_multilinearApplyOfRepresents _ hφ hs

/-- The chart data of `multilinearApplyOfFinrankLtL A h ι hk α ξ` are the pointwise application of
the chart data of `α` to those of the `ξ l`. -/
theorem chartValueL_multilinearApplyOfFinrankLtL_ae (hk : (finrank ℝ E : ℝ≥0∞) < k * p)
    (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) volume p k)
    (ξ : ι → SobolevSection A volume p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL volume p k j
        (multilinearApplyOfFinrankLtL A h ι hk α ξ)
      =ᵐ[volume.restrict (A.image j)] fun z ↦
        (A.continuousMultilinearMap ℝ ι h).sectionChartData.chartValueL volume p k j α z
          fun l ↦ A.sectionChartData.chartValueL volume p k j (ξ l) z :=
  chartValueL_multilinearApplyOfRepresents_ae _ α ξ j

/-! ### Coefficients of class `Cᵏ`, in arbitrary atlases -/

variable [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  (Q : Cₛ^k⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂,
    fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)⟯)

/-- The products by `Q`, together with their characterization by representatives. -/
private theorem exists_continuousMultilinearMap_represents (A : FiniteBundleAtlas E M F₁ V₁)
    (B : FiniteBundleAtlas E M F₂ V₂) (hk : (finrank ℝ E : ℝ≥0∞) < k * p) :
    ∃ T : ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A volume p k)
        (SobolevSection B volume p k),
      ∀ (ξ : ι → SobolevSection A volume p k) (s : ι → ∀ x, V₁ x),
        (∀ l, (ξ l).Represents (s l)) → (T ξ).Represents fun x ↦ Q x fun l ↦ s l x := by
  have := A.compactSpace
  -- The product is formed in an atlas `A'` of `V₁` whose chart domains have closures inside the
  -- base sets of the preferred trivializations of `V₂`.
  obtain ⟨A', hA'⟩ := exists_closure_dom_subset_baseSet (E := E) (M := M) (F := F₁) (V := V₁)
    (F' := F₂) (V' := V₂)
  have hA : TransfersTo A A' volume p k := transfersTo_of_contMDiffVectorBundle
  have hB : TransfersTo (A'.ofBaseSet hA') B volume p k := transfersTo_of_contMDiffVectorBundle
  let T := multilinearApplyOfFinrankLtL A' hA' ι hk
    (ofContMDiffSection (A'.continuousMultilinearMap ℝ ι hA') volume p k Q)
  refine ⟨(changeAtlas hB).compContinuousMultilinearMap
    (T.compContinuousLinearMap fun _ ↦ changeAtlas hA), fun ξ s hs ↦ ?_⟩
  exact chartValueL_changeAtlas_ae hB (represents_multilinearApplyOfFinrankLtL hk
    (chartValueL_ofContMDiffSection_ae (A'.continuousMultilinearMap ℝ ι hA') volume p k Q)
    fun l ↦ chartValueL_changeAtlas_ae hA (hs l))

/-- **Fibrewise multilinear maps of class `Cᵏ` on `W^{k,p}` for `k p > n`.** Let `V₁` and `V₂` be
smooth vector bundles over a compact Hausdorff manifold of dimension `n` without boundary, with any
finite bundle atlases `A` and `B`, and let `1 ≤ p ≤ ∞` and `k > n / p`. A `Cᵏ` section `Q` of the
bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)`, applied pointwise, is a
continuous multilinear map from `W^{k,p}(V₁)` to `W^{k,p}(V₂)`. For a fibrewise product on `V` this
is the algebra property of `W^{k,p}(V)`. -/
def multilinearOfFinrankLtL (A : FiniteBundleAtlas E M F₁ V₁) (B : FiniteBundleAtlas E M F₂ V₂)
    (hk : (finrank ℝ E : ℝ≥0∞) < k * p) :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ SobolevSection A volume p k)
      (SobolevSection B volume p k) :=
  (exists_continuousMultilinearMap_represents Q A B hk).choose

/-- If `s l` represents `ξ l`, then `x ↦ Q x (fun l ↦ s l x)` represents
`multilinearOfFinrankLtL Q A B hk ξ`. -/
theorem represents_multilinearOfFinrankLtL {B : FiniteBundleAtlas E M F₂ V₂}
    (hk : (finrank ℝ E : ℝ≥0∞) < k * p) {ξ : ι → SobolevSection A volume p k}
    {s : ι → ∀ x, V₁ x} (hs : ∀ l, (ξ l).Represents (s l)) :
    (multilinearOfFinrankLtL Q A B hk ξ).Represents fun x ↦ Q x fun l ↦ s l x :=
  (exists_continuousMultilinearMap_represents Q A B hk).choose_spec ξ s hs

end FinrankLt

end SobolevSection

end TauCeti
