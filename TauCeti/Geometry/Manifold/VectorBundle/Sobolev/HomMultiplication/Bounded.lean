/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.BigOperators.Option
import TauCeti.Analysis.Sobolev.Wkp.Algebra.Bounded
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Interior

/-!
# The Moser product estimate for bounded Sobolev sections

Let `M` be a compact smooth manifold without boundary, given by a finite bundle atlas `A` of a
Hausdorff manifold modelled on a real inner product space `E`, let `V₁` and `V₂` be real vector
bundles over `M` with finite-dimensional model fibres, `V₂` smooth, and suppose that the closures
of the chart domains of `A` lie in the base sets of the preferred trivializations of `V₂`. For
`1 < p < ∞` and every order `k`, this file proves the **Moser product estimate** for the action
`x ↦ α x (ξ x)` of a section `α` of the hom bundle `x ↦ V₁ x →L[ℝ] V₂ x` on a section `ξ` of
`V₁`, both in `W^{k,p}` and essentially bounded: there is a constant `C` such that if the readings
of `α` and `ξ` in the charts of `A` are bounded by `R` and `S` almost everywhere, then
`x ↦ α x (ξ x)` is a `W^{k,p}` section of `V₂` with

`‖α ξ‖_{W^{k,p}} ≤ C (R ‖ξ‖_{W^{k,p}} + ‖α‖_{W^{k,p}} S)`

(`TauCeti.SobolevSection.exists_represents_apply_and_norm_le_of_ae_bound`). No relation between
`k`, `p` and the dimension is assumed: in contrast with the algebra property for `k p > n`
(`TauCeti.SobolevSection.homMulOfFinrankLtL`), the factors are not bounded by their Sobolev
norms, so their `L^∞` bounds enter the estimate. Each term involves the Sobolev norm of only one
factor, which is what makes the estimate the basic tool for bootstrapping nonlinear equations on
compact manifolds. For trivial line bundles, identifying `ℝ →L[ℝ] ℝ` with `ℝ`, it is the estimate
for products of functions.

The same holds for multilinear coefficient maps. For a finite index type `ι`, a section `α` of the
bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and sections `ξ l` of `V₁`, all
in `W^{k,p}` with chart readings bounded almost everywhere by `R` and `S l`, the section
`x ↦ α x (fun l ↦ ξ l x)` is a `W^{k,p}` section of `V₂` with

`‖α (ξ ·)‖_{W^{k,p}} ≤ C (R ∑ₗ ‖ξ l‖_{W^{k,p}} ∏_{l' ≠ l} S l' + ‖α‖_{W^{k,p}} ∏ₗ S l)`

(`TauCeti.SobolevSection.exists_represents_multilinear_apply_and_norm_le_of_ae_bound`). Again each
term involves the Sobolev norm of only one factor. This covers nonlinearities of polynomial type
in a section, such as `x ↦ α x (fun _ ↦ ξ x)`.

## The argument

The analytic input is the interior Moser estimate on open subsets of `E`
(`TauCeti.Wkp.exists_value_ae_eq_mul_and_norm_le_of_isCompact_closure_of_ae_bound`). In a chart,
the coordinates of the reading of `x ↦ α x (ξ x)` are finite sums of products of coordinates of
the readings of `α` and `ξ` with constant coefficients
(`TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_hom_apply_and_norm_le`). So on a
fixed open set `Q i` with compact closure in the image of chart `i`, these coordinates lie in
`W^{k,p}(Q i)` with the Moser bound. Transferring between charts and gluing over a finite cover
turns this interior bound into a bound on the norm in `W^{k,p}(V₂)`
(`TauCeti.SobolevSection.exists_forall_exists_represents_and_norm_le`).

For multilinear coefficients the coordinates of the reading of `x ↦ α x (fun l ↦ ξ l x)` are
finite sums of products of one coordinate of the reading of `α` with one coordinate of the reading
of each `ξ l`, read in the charts of the atlas
`TauCeti.FiniteBundleAtlas.continuousMultilinearMap`
(`TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le`),
and the interior Moser estimate for finite
products (`TauCeti.Wkp.exists_value_ae_eq_prod_and_norm_le_of_isCompact_closure_of_ae_bound`)
bounds them.

## Main results

* `TauCeti.SobolevSection.exists_represents_apply_and_norm_le_of_ae_bound`: the Moser product
  estimate for the action of bounded `W^{k,p}` hom sections on bounded `W^{k,p}` sections.
* `TauCeti.SobolevSection.exists_represents_multilinear_apply_and_norm_le_of_ae_bound`: the Moser
  estimate for bounded `W^{k,p}` sections of the bundle of continuous multilinear maps applied to
  bounded `W^{k,p}` sections.

## References

* J. Moser, *A rapidly convergent iteration method and non-linear partial differential
  equations I*, Ann. Scuola Norm. Sup. Pisa (3) 20 (1966), 265–315.
* M. E. Taylor, *Partial Differential Equations III*, 2nd ed., Springer, 2011, Chapter 13, §3.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {k : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

open Module in
/-- **A bounded coordinate of a reading.** If `φ` represents a `W^{k,p}` section `σ` of a bundle
with finite bundle atlas `B`, and the reading of `φ` in chart `i` is bounded by `R` almost
everywhere on an open set `U` inside the chart image, then coordinate `j` of that reading is almost
everywhere on `U` the value of an element of `W^{k,p}(U)` of norm at most `‖σ‖`, bounded almost
everywhere by `R` times the norm of the coordinate map `(finBasis ℝ F).equivFunL`. -/
private theorem exists_value_ae_eq_repr_coord_and_ae_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {B : FiniteBundleAtlas E M F V}
    {σ : SobolevSection B μ p k} {φ : ∀ x, V x} (hφ : σ.Represents φ) (i : Fin B.n)
    {U : Opens E} (hU : U ≤ B.image i) {R : ℝ}
    (hR : ∀ᵐ z ∂μ.restrict (U : Set E), ‖B.coord i φ z‖ ≤ R) (j : Fin (finrank ℝ F)) :
    ∃ a : Wkp μ U p k, (Wkp.value k a : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
        (fun y ↦ (finBasis ℝ F).repr (B.coord i φ y) j) ∧
      (∀ᵐ z ∂μ.restrict (U : Set E), ‖Wkp.value k a z‖ ≤
        ‖((finBasis ℝ F).equivFunL : F →L[ℝ] Fin (finrank ℝ F) → ℝ)‖ * R) ∧
      ‖a‖ ≤ ‖σ‖ := by
  have ha : (Wkp.value k (Wkp.restrictL hU k ((σ : B.sectionChartData.SobolevData μ p k) i j)) :
      E → ℝ) =ᵐ[μ.restrict (U : Set E)] fun y ↦ (finBasis ℝ F).repr (B.coord i φ y) j :=
    (Wkp.value_restrictL_ae hU k _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hU) (SectionChartData.value_ae_eq_repr_coord (hφ i) j))
  refine ⟨_, ha, ?_,
    (Wkp.norm_restrictL_le hU k _).trans (SectionChartData.norm_component_le σ i j)⟩
  filter_upwards [ha, hR] with z hz hzR
  rw [hz, ← Basis.equivFun_apply]
  exact (norm_le_pi_norm _ j).trans ((((finBasis ℝ F).equivFunL :
    F →L[ℝ] Fin (finrank ℝ F) → ℝ).le_opNorm _).trans (by gcongr))

/-- **The Moser estimate in one chart.** In chart `i`, on an open set `Q` with compact closure in
the chart image, each product of a coordinate of the reading of `φ` with a coordinate of the
reading of `s` is the value of an element of `W^{k,p}(Q)` of norm at most
`C (R ‖ξ‖ + ‖α‖ S)`, when `φ` and `s` represent `W^{k,p}` sections `α` and `ξ` whose readings in
chart `i` are bounded by `R ≥ 0` and `S ≥ 0`. -/
private theorem exists_value_ae_eq_mul_repr_coord_and_norm_le (hp : 1 < p) (hp' : p ≠ ⊤)
    (i : Fin A.n) {Q : Opens E} (hQc : IsCompact (closure (Q : Set E)))
    (hQ : closure (Q : Set E) ⊆ A.image i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p k)
      (ξ : SobolevSection A μ p k) {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {R S : ℝ},
      0 ≤ R → 0 ≤ S → α.Represents φ → ξ.Represents s →
      (∀ᵐ z ∂μ.restrict (A.image i), ‖(A.hom (𝕜 := ℝ) h).coord i φ z‖ ≤ R) →
      (∀ᵐ z ∂μ.restrict (A.image i), ‖A.coord i s z‖ ≤ S) →
      ∀ al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁), ∃ w : Wkp μ Q p k,
        (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (Q : Set E)] (fun y ↦
          (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord i φ y) al.1 *
            (finBasis ℝ F₁).repr (A.coord i s y) al.2) ∧
        ‖w‖ ≤ C * (R * ‖ξ‖ + ‖α‖ * S) := by
  obtain ⟨C, hC0, hC⟩ :=
    Wkp.exists_value_ae_eq_mul_and_norm_le_of_isCompact_closure_of_ae_bound (mu := μ) hp hp' k
      hQc hQ
  -- The norms of the coordinate maps of the two model fibres bound the coordinates.
  set c₁ := ‖((finBasis ℝ (F₁ →L[ℝ] F₂)).equivFunL :
    (F₁ →L[ℝ] F₂) →L[ℝ] Fin (finrank ℝ (F₁ →L[ℝ] F₂)) → ℝ)‖
  set c₂ := ‖((finBasis ℝ F₁).equivFunL : F₁ →L[ℝ] Fin (finrank ℝ F₁) → ℝ)‖
  set c := max c₁ c₂
  refine ⟨C * c, by positivity, fun α ξ φ s R S hR hS hφ hs hφR hsS al ↦ ?_⟩
  have hle : A.image i ≤ (A.hom (𝕜 := ℝ) h).image i := (image_hom (𝕜 := ℝ) (h := h) i).ge
  -- The coordinates of the readings of `φ` and `s`, as bounded elements of `W^{k,p}` of the chart
  -- image.
  obtain ⟨a, ha, haR, hav⟩ := exists_value_ae_eq_repr_coord_and_ae_le hφ i hle hφR al.1
  obtain ⟨b, hb, hbS, hbv⟩ := exists_value_ae_eq_repr_coord_and_ae_le hs i le_rfl hsS al.2
  obtain ⟨w, hw, hwn⟩ := hC a b haR hbS
  have hQi : (Q : Set E) ⊆ A.image i := subset_closure.trans hQ
  refine ⟨w, hw.trans ?_, hwn.trans ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQi ha,
      ae_restrict_of_ae_restrict_of_subset hQi hb] with y h₁ h₂
    rw [h₁, h₂]
  · calc C * (c₁ * R * ‖b‖ + ‖a‖ * (c₂ * S))
        ≤ C * (c * R * ‖ξ‖ + ‖α‖ * (c * S)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = C * c * (R * ‖ξ‖ + ‖α‖ * S) := by ring

/-- If the chart images of a finite bundle atlas are empty, every Sobolev section vanishes. -/
private theorem norm_eq_zero_of_forall_image_eq_empty {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {B : FiniteBundleAtlas E M F V}
    (hB : ∀ i, (B.image i : Set E) = ∅) (w : SobolevSection B μ p k) : ‖w‖ = 0 := by
  refine le_antisymm ?_ (norm_nonneg w)
  simpa using B.sectionChartData.norm_le_sum_of_norm_le μ p k (b := 0) fun i l ↦ by
    have := Wkp.subsingleton_of_eq_empty (mu := μ) (p := p) (Omega := B.sectionChartData.image i) k
      (hB i)
    simp [Subsingleton.elim ((w : B.sectionChartData.SobolevData μ p k) i l) 0]

omit [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [VectorBundle ℝ F₁ V₁] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] in
/-- If the chart images of `A` are empty, the zero section of `V₂` represents every section. -/
private theorem represents_zero_of_forall_image_eq_empty (hempty : ∀ i, (A.image i : Set E) = ∅)
    (s : ∀ x, V₂ x) : (0 : SobolevSection (A.ofBaseSet h) μ p k).Represents s := fun i ↦
  Filter.Eventually.filter_mono (ae_eq_bot.2 (Measure.restrict_eq_zero.2
    (measure_mono_null (image_ofBaseSet_subset A h i) (by simp [hempty i])))).le
      Filter.eventually_bot

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [VectorBundle ℝ F₁ V₁] in
/-- If nonnegative functions `g i` are bounded almost everywhere on the chart images of `A` by a
negative constant, the chart images are empty. -/
private theorem image_eq_empty_of_ae_le_of_neg {g : Fin A.n → E → ℝ} {T : ℝ} (hT : T < 0)
    (hg : ∀ i z, 0 ≤ g i z) (hgT : ∀ i, ∀ᵐ z ∂μ.restrict (A.image i), g i z ≤ T) (i : Fin A.n) :
    (A.image i : Set E) = ∅ := by
  have : ∀ᵐ _ ∂μ.restrict (A.image i), False :=
    (hgT i).mono fun z hz ↦ ((hg i z).trans hz).not_gt hT
  rwa [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
    (A.image i).isOpen.measure_eq_zero_iff μ] at this

/-- If the chart images of `A` are empty, every Sobolev section vanishes, so the zero section of
`V₂` satisfies the conclusion of the Moser estimate for every constant and every bound. -/
private theorem exists_represents_apply_and_norm_le_of_image_eq_empty
    (hempty : ∀ i, (A.image i : Set E) = ∅) (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p k)
    (ξ : SobolevSection A μ p k) (φ : ∀ x, V₁ x →L[ℝ] V₂ x) (s : ∀ x, V₁ x) (C R S : ℝ) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents (fun x ↦ φ x (s x)) ∧
      ‖w‖ ≤ C * (R * ‖ξ‖ + ‖α‖ * S) := by
  refine ⟨0, represents_zero_of_forall_image_eq_empty A h hempty _, ?_⟩
  rw [norm_zero, norm_eq_zero_of_forall_image_eq_empty hempty ξ,
    norm_eq_zero_of_forall_image_eq_empty (B := A.hom (𝕜 := ℝ) h)
      (fun i ↦ (congrArg SetLike.coe (image_hom (𝕜 := ℝ) (h := h) i)).trans (hempty i)) α]
  simp

omit [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [VectorBundle ℝ F₁ V₁] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] in
/-- **Gluing the chartwise bounds.** Let `Q i` be open sets with closure inside the chart images
of `A`, and `C₀` a constant such that a section of `V₂` whose coordinates on every `Q i` are values
of elements of `W^{k,p}(Q i)` of norm at most `B` represents a `W^{k,p}` section of norm at most
`C₀ B` (as provided by
`TauCeti.SobolevSection.exists_forall_exists_represents_and_norm_le`). Suppose that on every open
set `U` inside chart image `i`, the coordinates of the reading of `g` are values of elements of
`W^{k,p}(U)` of norm at most `K ∑ al, ‖u al‖` once the functions `f i al` are the values of
`u al ∈ W^{k,p}(U)`, and that on `Q i` each `f i al` is the value of an element of norm at most
`C i X`. Then `g` represents a `W^{k,p}` section of `V₂` of norm at most
`C₀ (K (card κ ∑ i, C i)) X`. -/
private theorem exists_represents_and_norm_le_of_forall_coord {κ : Type*} [Fintype κ]
    {Q : Fin A.n → Opens E} (hQi : ∀ i, closure (Q i : Set E) ⊆ A.image i) {C₀ : ℝ}
    (hC₀ : ∀ (s : ∀ x, V₂ x) (B : ℝ), (∀ (i : Fin A.n) (m : Fin (finrank ℝ F₂)),
        ∃ u : Wkp μ (Q i) p k, (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict (Q i : Set E)]
          (fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord i s y) m) ∧ ‖u‖ ≤ B) →
      ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents s ∧ ‖w‖ ≤ C₀ * B)
    {g : ∀ x, V₂ x} {f : Fin A.n → κ → E → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (i : Fin A.n) {U : Opens E}, (U : Set E) ⊆ A.image i → ∀ u : κ → Wkp μ U p k,
      (∀ al, (Wkp.value k (u al) : E → ℝ) =ᵐ[μ.restrict (U : Set E)] f i al) →
      ∀ m : Fin (finrank ℝ F₂), ∃ v : Wkp μ U p k,
        (Wkp.value k v : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
          (fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord i g y) m) ∧
        ‖v‖ ≤ K * ∑ al, ‖u al‖)
    {C : Fin A.n → ℝ} (hC0 : ∀ i, 0 ≤ C i) {X : ℝ} (hX : 0 ≤ X)
    (hC : ∀ i al, ∃ u : Wkp μ (Q i) p k,
      (Wkp.value k u : E → ℝ) =ᵐ[μ.restrict (Q i : Set E)] f i al ∧ ‖u‖ ≤ C i * X) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents g ∧
      ‖w‖ ≤ C₀ * (K * (Fintype.card κ * ∑ i, C i)) * X := by
  obtain ⟨w, hw, hwn⟩ := hC₀ g (K * (Fintype.card κ * ((∑ i, C i) * X))) fun i m ↦ by
    choose u hu hun using hC i
    obtain ⟨v, hv, hvn⟩ := hK i (subset_closure.trans (hQi i)) u hu m
    refine ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
    calc ∑ al, ‖u al‖ ≤ ∑ _al, (∑ i, C i) * X := Finset.sum_le_sum fun al _ ↦ (hun al).trans
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hC0 i)
            (Finset.mem_univ i)) hX)
      _ = Fintype.card κ * ((∑ i, C i) * X) := by simp
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]

variable (μ k) in
/-- **The Moser product estimate for sections.** On a compact manifold without boundary, given by
a finite bundle atlas of a Hausdorff manifold, let `1 < p < ∞`. There is a constant `C ≥ 0` such
that for every `W^{k,p}` section `α` of the hom bundle `x ↦ V₁ x →L[ℝ] V₂ x`, represented by `φ`,
and every `W^{k,p}` section `ξ` of `V₁`, represented by `s`, whose readings in the charts are
bounded almost everywhere by `R` and `S`, the section `x ↦ φ x (s x)` represents a `W^{k,p}`
section `w` of `V₂` with

`‖w‖ ≤ C (R ‖ξ‖ + ‖α‖ S)`. -/
theorem exists_represents_apply_and_norm_le_of_ae_bound [T2Space M] (hp : 1 < p) (hp' : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p k)
      (ξ : SobolevSection A μ p k) {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {R S : ℝ},
      α.Represents φ → ξ.Represents s →
      (∀ i : Fin A.n, ∀ᵐ z ∂μ.restrict (A.image i), ‖(A.hom (𝕜 := ℝ) h).coord i φ z‖ ≤ R) →
      (∀ i : Fin A.n, ∀ᵐ z ∂μ.restrict (A.image i), ‖A.coord i s z‖ ≤ S) →
      ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents (fun x ↦ φ x (s x)) ∧
        ‖w‖ ≤ C * (R * ‖ξ‖ + ‖α‖ * S) := by
  obtain ⟨Q, hQc, hQ, C₀, hC₀0, hC₀⟩ :=
    exists_forall_exists_represents_and_norm_le (A.ofBaseSet h) μ p k
  have hQi (i : Fin A.n) : closure (Q i : Set E) ⊆ A.image i :=
    (hQ i).trans (image_ofBaseSet_subset A h i)
  choose C hC0 hC using fun i ↦
    exists_value_ae_eq_mul_repr_coord_and_norm_le A h (μ := μ) (k := k) hp hp' i (hQc i) (hQi i)
  obtain ⟨K, hK0, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_hom_apply_and_norm_le A h μ p k
  let N : ℕ := Fintype.card (Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁))
  refine ⟨C₀ * (K * (N * ∑ i, C i)), mul_nonneg hC₀0 (mul_nonneg hK0 (mul_nonneg
    (Nat.cast_nonneg N) (Finset.sum_nonneg fun i _ ↦ hC0 i))), fun α ξ φ s R S hφ hs hφR hsS ↦ ?_⟩
  -- A negative bound forces every chart image to be empty, and every section to vanish.
  rcases lt_or_ge R 0 with hR | hR
  · exact exists_represents_apply_and_norm_le_of_image_eq_empty A h
      (image_eq_empty_of_ae_le_of_neg A hR (fun _ _ ↦ norm_nonneg _) hφR) α ξ φ s _ R S
  rcases lt_or_ge S 0 with hS | hS
  · exact exists_represents_apply_and_norm_le_of_image_eq_empty A h
      (image_eq_empty_of_ae_le_of_neg A hS (fun _ _ ↦ norm_nonneg _) hsS) α ξ φ s _ R S
  -- In every chart, the coordinates of the product reading on `Q i` obey the Moser bound.
  set X := R * ‖ξ‖ + ‖α‖ * S
  have hX : 0 ≤ X := by positivity
  exact exists_represents_and_norm_le_of_forall_coord A h hQi hC₀ hK0 (fun _ _ hU ↦ hK hU) hC0 hX
    fun i ↦ hC i α ξ hR hS hφ hs (hφR i) (hsS i)

/-!
### Multilinear coefficient maps
-/

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bound of the multilinear Moser estimate in one chart, after rescaling every bound by a
factor `c ≥ 1` coming from the coordinates: if `x ≤ y` and `z l ≤ w l`, then
`x ∏ₗ c S l + c R ∑ₗ z l ∏_{l' ≠ l} c S l'` is at most
`c ^ (card ι + 1) (R ∑ₗ w l ∏_{l' ≠ l} S l' + y ∏ₗ S l)`. -/
private theorem add_mul_prod_add_mul_sum_le {c R x y : ℝ} {S z w : ι → ℝ} (hc1 : 1 ≤ c)
    (hR : 0 ≤ R) (hS : ∀ l, 0 ≤ S l) (hx : 0 ≤ x) (hxy : x ≤ y) (hz : ∀ l, 0 ≤ z l)
    (hzw : ∀ l, z l ≤ w l) :
    x * ∏ l, c * S l + c * R * ∑ l, z l * ∏ l' ∈ Finset.univ.erase l, c * S l' ≤
      c ^ (Fintype.card ι + 1) *
        (R * ∑ l, w l * ∏ l' ∈ Finset.univ.erase l, S l' + y * ∏ l, S l) := by
  have hSe (l : ι) : 0 ≤ ∏ l' ∈ Finset.univ.erase l, S l' := Finset.prod_nonneg fun _ _ ↦ hS _
  have hSp : 0 ≤ ∏ l, S l := Finset.prod_nonneg fun _ _ ↦ hS _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  -- Each term carries at most `card ι + 1` factors `c`.
  have h₁ : x * (c ^ Fintype.card ι * ∏ l, S l) ≤ c ^ (Fintype.card ι + 1) * (y * ∏ l, S l) := by
    rw [mul_left_comm]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.le_succ _))
      (mul_le_mul_of_nonneg_right hxy hSp) (mul_nonneg hx hSp) (by positivity)
  have h₂ (l : ι) : c * (z l * (c ^ (Finset.univ.erase l).card * ∏ l' ∈ Finset.univ.erase l, S l'))
      ≤ c ^ (Fintype.card ι + 1) * (w l * ∏ l' ∈ Finset.univ.erase l, S l') := by
    rw [show c * (z l * (c ^ (Finset.univ.erase l).card * ∏ l' ∈ Finset.univ.erase l, S l')) =
      c ^ ((Finset.univ.erase l).card + 1) * (z l * ∏ l' ∈ Finset.univ.erase l, S l') by ring]
    exact mul_le_mul (pow_le_pow_right₀ hc1 (Nat.succ_le_succ (Finset.card_le_univ _)))
      (mul_le_mul_of_nonneg_right (hzw l) (hSe l)) (mul_nonneg (hz l) (hSe l)) (by positivity)
  calc x * (c ^ Fintype.card ι * ∏ l, S l) +
        c * R * ∑ l, z l * (c ^ (Finset.univ.erase l).card * ∏ l' ∈ Finset.univ.erase l, S l')
      = x * (c ^ Fintype.card ι * ∏ l, S l) + R * ∑ l,
          c * (z l * (c ^ (Finset.univ.erase l).card * ∏ l' ∈ Finset.univ.erase l, S l')) := by
        rw [mul_comm c R, mul_assoc, Finset.mul_sum]
    _ ≤ c ^ (Fintype.card ι + 1) * (y * ∏ l, S l) +
          R * ∑ l, c ^ (Fintype.card ι + 1) * (w l * ∏ l' ∈ Finset.univ.erase l, S l') :=
        add_le_add h₁ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ h₂ l) hR)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
open Module in
/-- **The multilinear Moser estimate in one chart.** In chart `i`, on an open set `Q` with compact
closure in the chart image, each product of a coordinate of the reading of `φ` with one coordinate
of the reading of each `s l` is the value of an element of `W^{k,p}(Q)` of norm at most
`C (R ∑ₗ ‖ξ l‖ ∏_{l' ≠ l} S l' + ‖α‖ ∏ₗ S l)`, when `φ` and the `s l` represent `W^{k,p}` sections
`α` and `ξ l` whose readings in chart `i` are bounded by `R ≥ 0` and `S l ≥ 0`. -/
private theorem exists_value_ae_eq_mul_prod_repr_coord_and_norm_le (hp : 1 < p) (hp' : p ≠ ⊤)
    (i : Fin A.n) {Q : Opens E} (hQc : IsCompact (closure (Q : Set E)))
    (hQ : closure (Q : Set E) ⊆ A.image i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k)
      (ξ : ι → SobolevSection A μ p k)
      {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
      {R : ℝ} {S : ι → ℝ}, 0 ≤ R → (∀ l, 0 ≤ S l) → α.Represents φ →
      (∀ l, (ξ l).Represents (s l)) →
      (∀ᵐ z ∂μ.restrict (A.image i), ‖(A.continuousMultilinearMap ℝ ι h).coord i φ z‖ ≤ R) →
      (∀ l, ∀ᵐ z ∂μ.restrict (A.image i), ‖A.coord i (s l) z‖ ≤ S l) →
      ∀ al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
        (ι → Fin (finrank ℝ F₁)), ∃ w : Wkp μ Q p k,
        (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (Q : Set E)] (fun y ↦
          (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
              ((A.continuousMultilinearMap ℝ ι h).coord i φ y) al.1 *
            ∏ l, (finBasis ℝ F₁).repr (A.coord i (s l) y) (al.2 l)) ∧
        ‖w‖ ≤ C * (R * ∑ l, ‖ξ l‖ * ∏ l' ∈ Finset.univ.erase l, S l' + ‖α‖ * ∏ l, S l) := by
  obtain ⟨C, hC0, hC⟩ :=
    Wkp.exists_value_ae_eq_prod_and_norm_le_of_isCompact_closure_of_ae_bound (mu := μ) hp hp' k
      hQc hQ (Finset.univ_nonempty (α := Option ι))
  -- The norms of the coordinate maps of the two model fibres bound the coordinates.
  set c₁ := ‖((finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).equivFunL :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂ →L[ℝ]
      Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) → ℝ)‖
  set c₂ := ‖((finBasis ℝ F₁).equivFunL : F₁ →L[ℝ] Fin (finrank ℝ F₁) → ℝ)‖
  set c := max (max c₁ c₂) 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hce₁ : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hce₂ : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C * c ^ (Fintype.card ι + 1), by positivity,
    fun α ξ φ s R S hR hS hφ hs hφR hsS al ↦ ?_⟩
  have hle : A.image i ≤ (A.continuousMultilinearMap ℝ ι h).image i :=
    (image_continuousMultilinearMap i).ge
  -- The coordinates of the readings of `φ` and the `s l`, as bounded elements of `W^{k,p}` of the
  -- chart image.
  obtain ⟨a, ha, haR, hav⟩ := exists_value_ae_eq_repr_coord_and_ae_le hφ i hle hφR al.1
  choose b hb hbS hbv using fun l ↦
    exists_value_ae_eq_repr_coord_and_ae_le (hs l) i le_rfl (hsS l) (al.2 l)
  -- The product of the coordinate of `φ` with those of the `s l`, indexed by `Option ι`.
  obtain ⟨w, hw, hwn⟩ := hC (fun o ↦ o.elim a b) (R := fun o ↦ o.elim (c * R) fun l ↦ c * S l)
    (by
      rintro (_ | l) -
      exacts [haR.mono fun z hz ↦ hz.trans (mul_le_mul_of_nonneg_right hce₁ hR),
        (hbS l).mono fun z hz ↦ hz.trans (mul_le_mul_of_nonneg_right hce₂ (hS l))])
  have hQi : (Q : Set E) ⊆ A.image i := subset_closure.trans hQ
  refine ⟨w, hw.trans ?_, hwn.trans ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQi ha,
      ae_restrict_of_ae_restrict_of_subset hQi (ae_all_iff.2 hb)] with y h₁ h₂
    simp [Fintype.prod_option, h₁, h₂]
  rw [Fintype.sum_mul_prod_erase_option, mul_assoc]
  simp only [Option.elim_none, Option.elim_some]
  exact mul_le_mul_of_nonneg_left (add_mul_prod_add_mul_sum_le hc1 hR hS (norm_nonneg a) hav
    (fun l ↦ norm_nonneg (b l)) hbv) hC0

open Module in
variable (μ k) in
/-- **The Moser estimate for multilinear coefficient maps.** On a compact manifold without
boundary, given by a finite bundle atlas of a Hausdorff manifold, let `1 < p < ∞` and let `ι` be a
finite index type. There is a constant `C ≥ 0` such that for every `W^{k,p}` section `α` of the
bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)`, represented by `φ`, and every
family of `W^{k,p}` sections `ξ l` of `V₁`, represented by `s l`, whose readings in the charts are
bounded almost everywhere by `R` and `S l`, the section `x ↦ φ x (fun l ↦ s l x)` represents a
`W^{k,p}` section `w` of `V₂` with

`‖w‖ ≤ C (R ∑ₗ ‖ξ l‖ ∏_{l' ≠ l} S l' + ‖α‖ ∏ₗ S l)`.

Each term involves the Sobolev norm of only one factor. -/
theorem exists_represents_multilinear_apply_and_norm_le_of_ae_bound [T2Space M] (hp : 1 < p)
    (hp' : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k)
      (ξ : ι → SobolevSection A μ p k)
      {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
      {R : ℝ} {S : ι → ℝ}, α.Represents φ → (∀ l, (ξ l).Represents (s l)) →
      (∀ i : Fin A.n, ∀ᵐ z ∂μ.restrict (A.image i),
        ‖(A.continuousMultilinearMap ℝ ι h).coord i φ z‖ ≤ R) →
      (∀ l, ∀ i : Fin A.n, ∀ᵐ z ∂μ.restrict (A.image i), ‖A.coord i (s l) z‖ ≤ S l) →
      ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents (fun x ↦ φ x fun l ↦ s l x) ∧
        ‖w‖ ≤ C * (R * ∑ l, ‖ξ l‖ * ∏ l' ∈ Finset.univ.erase l, S l' + ‖α‖ * ∏ l, S l) := by
  obtain ⟨Q, hQc, hQ, C₀, hC₀0, hC₀⟩ :=
    exists_forall_exists_represents_and_norm_le (A.ofBaseSet h) μ p k
  have hQi (i : Fin A.n) : closure (Q i : Set E) ⊆ A.image i :=
    (hQ i).trans (image_ofBaseSet_subset A h i)
  choose C hC0 hC using fun i ↦ exists_value_ae_eq_mul_prod_repr_coord_and_norm_le A h (ι := ι)
    (μ := μ) (k := k) hp hp' i (hQc i) (hQi i)
  obtain ⟨K, hK0, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le A h μ (ι := ι) p k
  let N : ℕ := Fintype.card (Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
    (ι → Fin (finrank ℝ F₁)))
  refine ⟨C₀ * (K * (N * ∑ i, C i)), mul_nonneg hC₀0 (mul_nonneg hK0 (mul_nonneg
    (Nat.cast_nonneg N) (Finset.sum_nonneg fun i _ ↦ hC0 i))), fun α ξ φ s R S hφ hs hφR hsS ↦ ?_⟩
  -- A negative bound forces every chart image to be empty, and every section to vanish.
  have hzero (hA : ∀ i, (A.image i : Set E) = ∅) :
      ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents (fun x ↦ φ x fun l ↦ s l x) ∧
        ‖w‖ ≤ C₀ * (K * (N * ∑ i, C i)) *
          (R * ∑ l, ‖ξ l‖ * ∏ l' ∈ Finset.univ.erase l, S l' + ‖α‖ * ∏ l, S l) := by
    refine ⟨0, represents_zero_of_forall_image_eq_empty A h hA _, ?_⟩
    rw [norm_zero, norm_eq_zero_of_forall_image_eq_empty (B := A.continuousMultilinearMap ℝ ι h)
      (fun i ↦ (congrArg SetLike.coe (image_continuousMultilinearMap (h := h) i)).trans (hA i)) α]
    simp [norm_eq_zero_of_forall_image_eq_empty hA]
  rcases lt_or_ge R 0 with hR | hR
  · exact hzero (image_eq_empty_of_ae_le_of_neg A hR (fun _ _ ↦ norm_nonneg _) hφR)
  by_cases hS : ∃ l, S l < 0
  · obtain ⟨l, hl⟩ := hS
    exact hzero (image_eq_empty_of_ae_le_of_neg A hl (fun _ _ ↦ norm_nonneg _) (hsS l))
  have hS0 (l : ι) : 0 ≤ S l := le_of_not_gt fun hl ↦ hS ⟨l, hl⟩
  -- In every chart, the coordinates of the product reading on `Q i` obey the Moser bound.
  set X := R * ∑ l, ‖ξ l‖ * ∏ l' ∈ Finset.univ.erase l, S l' + ‖α‖ * ∏ l, S l
  have hX : 0 ≤ X := by
    have := Finset.prod_nonneg fun l (_ : l ∈ Finset.univ) ↦ hS0 l
    have : 0 ≤ ∑ l, ‖ξ l‖ * ∏ l' ∈ Finset.univ.erase l, S l' :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ hS0 _)
    positivity
  exact exists_represents_and_norm_le_of_forall_coord A h hQi hC₀ hK0 (fun _ _ hU ↦ hK hU) hC0 hX
    fun i ↦ hC i α ξ hR hS0 hφ hs (hφR i) fun l ↦ hsS l i

end Multilinear

end SobolevSection

end TauCeti
