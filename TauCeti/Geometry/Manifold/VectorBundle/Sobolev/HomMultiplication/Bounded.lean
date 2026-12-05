/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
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

## Main results

* `TauCeti.SobolevSection.exists_represents_apply_and_norm_le_of_ae_bound`: the Moser product
  estimate for the action of bounded `W^{k,p}` hom sections on bounded `W^{k,p}` sections.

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
  -- The coordinate maps of the two model fibres, whose norms bound the coordinates.
  let e₁ : (F₁ →L[ℝ] F₂) →L[ℝ] Fin (finrank ℝ (F₁ →L[ℝ] F₂)) → ℝ :=
    (finBasis ℝ (F₁ →L[ℝ] F₂)).equivFunL
  let e₂ : F₁ →L[ℝ] Fin (finrank ℝ F₁) → ℝ := (finBasis ℝ F₁).equivFunL
  set c₁ := ‖e₁‖
  set c₂ := ‖e₂‖
  refine ⟨C * max c₁ c₂, by positivity, fun α ξ φ s R S hR hS hφ hs hφR hsS al ↦ ?_⟩
  have hle : A.image i ≤ (A.hom (𝕜 := ℝ) h).image i := (image_hom (𝕜 := ℝ) (h := h) i).ge
  -- The coordinates of the readings of `φ` and `s`, as elements of `W^{k,p}` of the chart image.
  let a : Wkp μ (A.image i) p k :=
    Wkp.restrictL hle k ((α : (A.hom (𝕜 := ℝ) h).sectionChartData.SobolevData μ p k) i al.1)
  let b : Wkp μ (A.image i) p k := (ξ : A.sectionChartData.SobolevData μ p k) i al.2
  have ha : (Wkp.value k a : E → ℝ) =ᵐ[μ.restrict (A.image i)]
      fun y ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord i φ y) al.1 :=
    (Wkp.value_restrictL_ae hle k _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hle) (SectionChartData.value_ae_eq_repr_coord (hφ i) al.1))
  have hb : (Wkp.value k b : E → ℝ) =ᵐ[μ.restrict (A.image i)]
      fun y ↦ (finBasis ℝ F₁).repr (A.coord i s y) al.2 :=
    SectionChartData.value_ae_eq_repr_coord (hs i) al.2
  -- Their essential bounds.
  have haR : ∀ᵐ z ∂μ.restrict (A.image i), ‖Wkp.value k a z‖ ≤ c₁ * R := by
    filter_upwards [ha, hφR] with z hz hzR
    rw [hz, ← Basis.equivFun_apply]
    exact (norm_le_pi_norm _ al.1).trans ((e₁.le_opNorm _).trans (by gcongr))
  have hbS : ∀ᵐ z ∂μ.restrict (A.image i), ‖Wkp.value k b z‖ ≤ c₂ * S := by
    filter_upwards [hb, hsS] with z hz hzS
    rw [hz, ← Basis.equivFun_apply]
    exact (norm_le_pi_norm _ al.2).trans ((e₂.le_opNorm _).trans (by gcongr))
  obtain ⟨w, hw, hwn⟩ := hC a b haR hbS
  have hQi : (Q : Set E) ⊆ A.image i := subset_closure.trans hQ
  refine ⟨w, hw.trans ?_, hwn.trans ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQi ha,
      ae_restrict_of_ae_restrict_of_subset hQi hb] with y h₁ h₂
    rw [h₁, h₂]
  · have hav : ‖a‖ ≤ ‖α‖ := (Wkp.norm_restrictL_le hle k _).trans
      (SectionChartData.norm_component_le α i al.1)
    have hbv : ‖b‖ ≤ ‖ξ‖ := SectionChartData.norm_component_le ξ i al.2
    calc C * (c₁ * R * ‖b‖ + ‖a‖ * (c₂ * S))
        ≤ C * (max c₁ c₂ * R * ‖ξ‖ + ‖α‖ * (max c₁ c₂ * S)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = C * max c₁ c₂ * (R * ‖ξ‖ + ‖α‖ * S) := by ring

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

/-- If the chart images of `A` are empty, every Sobolev section vanishes, so the zero section of
`V₂` satisfies the conclusion of the Moser estimate for every constant and every bound. -/
private theorem exists_represents_apply_and_norm_le_of_image_eq_empty
    (hempty : ∀ i, (A.image i : Set E) = ∅) (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p k)
    (ξ : SobolevSection A μ p k) (φ : ∀ x, V₁ x →L[ℝ] V₂ x) (s : ∀ x, V₁ x) (C R S : ℝ) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents (fun x ↦ φ x (s x)) ∧
      ‖w‖ ≤ C * (R * ‖ξ‖ + ‖α‖ * S) := by
  refine ⟨0, fun i ↦ Filter.Eventually.filter_mono (ae_eq_bot.2 (Measure.restrict_eq_zero.2
    (measure_mono_null (image_ofBaseSet_subset A h i) (by simp [hempty i])))).le
      Filter.eventually_bot, ?_⟩
  rw [norm_zero, norm_eq_zero_of_forall_image_eq_empty hempty ξ,
    norm_eq_zero_of_forall_image_eq_empty (B := A.hom (𝕜 := ℝ) h)
      (fun i ↦ (congrArg SetLike.coe (image_hom (𝕜 := ℝ) (h := h) i)).trans (hempty i)) α]
  simp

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
  have hempty {g : Fin A.n → E → ℝ} {T : ℝ} (hT : T < 0) (hg : ∀ i z, 0 ≤ g i z)
      (hgT : ∀ i, ∀ᵐ z ∂μ.restrict (A.image i), g i z ≤ T) (i : Fin A.n) :
      (A.image i : Set E) = ∅ := by
    have : ∀ᵐ _ ∂μ.restrict (A.image i), False :=
      (hgT i).mono fun z hz ↦ ((hg i z).trans hz).not_gt hT
    rwa [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
      (A.image i).isOpen.measure_eq_zero_iff μ] at this
  rcases lt_or_ge R 0 with hR | hR
  · exact exists_represents_apply_and_norm_le_of_image_eq_empty A h
      (hempty hR (fun _ _ ↦ norm_nonneg _) hφR) α ξ φ s _ R S
  rcases lt_or_ge S 0 with hS | hS
  · exact exists_represents_apply_and_norm_le_of_image_eq_empty A h
      (hempty hS (fun _ _ ↦ norm_nonneg _) hsS) α ξ φ s _ R S
  -- In every chart, the coordinates of the product reading on `Q i` obey the Moser bound.
  set X := R * ‖ξ‖ + ‖α‖ * S
  have hX : 0 ≤ X := by positivity
  obtain ⟨w, hw, hwn⟩ := hC₀ (fun x ↦ φ x (s x)) (K * (N * ((∑ i, C i) * X))) fun i m ↦ by
    choose u hu hun using hC i α ξ hR hS hφ hs (hφR i) (hsS i)
    obtain ⟨v, hv, hvn⟩ := hK (subset_closure.trans (hQi i)) u hu m
    refine ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
    calc ∑ al, ‖u al‖ ≤ ∑ _al, (∑ i, C i) * X := Finset.sum_le_sum fun al _ ↦ (hun al).trans
          (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hC0 i)
            (Finset.mem_univ i)) hX)
      _ = N * ((∑ i, C i) * X) := by simp [N]
  exact ⟨w, hw, hwn.trans_eq (by ring)⟩

end SobolevSection

end TauCeti
