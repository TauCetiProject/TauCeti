/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.ReducedAction
public import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Surviving backward paths in the ordinary product

A surviving path has the prescribed backward clock and stays in its time window.
It stores interval integrability of the ordinary spatial action density, which gives
integrability of the horizontal action density. Restriction preserves admissibility on
a smaller closed parameter interval. The product lift agrees with the original path
on its closed interval and preserves its action.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 14.8.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- A backward path on a closed parameter interval that survives in a product time window. -/
structure ProductBackwardPath
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (J : Set ℝ) (T a b : ℝ) where
  /-- The spatial curve on the closed parameter interval. -/
  spatial : Icc a b → M
  /-- The initial parameter is at most the final parameter. -/
  ordered : a ≤ b
  /-- The backward clock stays in the time window throughout the parameter interval. -/
  mapsTo_clock : MapsTo (fun s ↦ T - s) (Icc a b) J
  /-- The spatial curve is continuously differentiable within its parameter interval. -/
  contMDiffOn_spatial : ContMDiffOn 𝓘(ℝ) I 1 (IccExtend ordered spatial) (Icc a b)
  /-- The ordinary action density is interval integrable. -/
  intervalIntegrable_backwardReducedActionDensity :
    IntervalIntegrable (backwardReducedActionDensity g T (IccExtend ordered spatial)) volume a b

namespace ProductBackwardPath

variable {J : Set ℝ} {T a b c d : ℝ} (q : ProductBackwardPath g J T a b)

/-- Extend the spatial curve by its endpoint values. -/
def spatialCurve : ℝ → M := IccExtend q.ordered q.spatial

/-- The endpoint-extended spatial curve is continuously differentiable on the path interval. -/
theorem contMDiffOn_spatialCurve : ContMDiffOn 𝓘(ℝ) I 1 q.spatialCurve (Icc a b) :=
  q.contMDiffOn_spatial

/-- The action density of the endpoint-extended spatial curve is interval integrable. -/
theorem intervalIntegrable_backwardReducedActionDensity_spatialCurve :
    IntervalIntegrable (backwardReducedActionDensity g T q.spatialCurve) volume a b :=
  q.intervalIntegrable_backwardReducedActionDensity

/-- On the interval the extension evaluates to the stored spatial curve. -/
@[simp]
theorem spatialCurve_apply {s : ℝ} (hs : s ∈ Icc a b) :
    q.spatialCurve s = q.spatial ⟨s, hs⟩ :=
  IccExtend_of_mem q.ordered q.spatial hs

/-- The stored spatial value at the clamped parameter is the endpoint-extended value.
This rule takes priority over the spatial projection formulas of constructed paths. -/
@[simp high]
theorem spatial_projIcc (s : ℝ) :
    q.spatial (projIcc a b q.ordered s) = q.spatialCurve s := by
  simp only [spatialCurve, IccExtend, Function.comp_apply]

/-- A backward path is determined by its spatial values on the parameter interval. -/
@[ext]
theorem ext {q r : ProductBackwardPath g J T a b}
    (h : ∀ s, q.spatial s = r.spatial s) : q = r := by
  cases q
  cases r
  cases funext h
  rfl

/-- Attach the backward clock to the endpoint-extended spatial curve. -/
def curve : ℝ → ℝ × M := productBackwardCurve T q.spatialCurve

/-- The time coordinate is the backward clock at every parameter. -/
@[simp]
theorem curve_fst (s : ℝ) : (q.curve s).1 = T - s :=
  productBackwardCurve_fst T q.spatialCurve s

/-- Spatial projection of the spacetime curve is the endpoint-extended spatial curve. -/
@[simp]
theorem curve_snd (s : ℝ) : (q.curve s).2 = q.spatialCurve s :=
  productBackwardCurve_snd T q.spatialCurve s

/-- The projected spacetime curve is the endpoint-extended spatial curve. -/
@[simp]
theorem snd_comp_curve : Prod.snd ∘ q.curve = q.spatialCurve := funext q.curve_snd

/-- The horizontal velocity of a surviving path is represented by its extended spatial velocity. -/
@[simp high]
theorem productHorizontalEquiv_productHorizontalVelocity_curve (s : ℝ) :
    productHorizontalEquiv I (q.curve s) (productHorizontalVelocity I q.curve s) =
      curveVelocity I q.spatialCurve s := by
  unfold curve
  exact productHorizontalEquiv_productHorizontalVelocity_productBackwardCurve T q.spatialCurve s

private theorem curve_eq_prodMk : q.curve = fun s ↦ (T - s, q.spatialCurve s) :=
  funext fun s ↦ Prod.ext (q.curve_fst s) (q.curve_snd s)

/-- The lifted path lies in the spacetime window on the closed parameter interval. -/
theorem mapsTo_curve : MapsTo q.curve (Icc a b) (J ×ˢ (univ : Set M)) := by
  rw [q.curve_eq_prodMk]
  exact q.mapsTo_clock.prodMk (fun s _ ↦ mem_univ (q.spatialCurve s))

/-- The spacetime curve is continuously differentiable within the parameter interval. -/
theorem contMDiffOn_curve : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ).prod I) 1 q.curve (Icc a b) := by
  rw [q.curve_eq_prodMk]
  exact (contMDiff_const.sub contMDiff_id).contMDiffOn.prodMk q.contMDiffOn_spatial

/-- The spatial projection is continuously differentiable within the same parameter interval. -/
theorem contMDiffOn_snd_comp_curve : ContMDiffOn 𝓘(ℝ) I 1 (Prod.snd ∘ q.curve) (Icc a b) :=
  contMDiff_snd.comp_contMDiffOn q.contMDiffOn_curve

/-- The spacetime curve is differentiable at every interior parameter. -/
theorem mdifferentiableAt_curve {s : ℝ} (hs : s ∈ Ioo a b) :
    MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q.curve s :=
  (q.contMDiffOn_curve.mdifferentiableOn one_ne_zero).mdifferentiableAt
    (Icc_mem_nhds hs.1 hs.2)

/-- The product density agrees with the stored spatial density at interior parameters. -/
theorem productBackwardActionDensity_curve {s : ℝ} (hs : s ∈ Ioo a b) :
    productBackwardActionDensity g q.curve s =
      backwardReducedActionDensity g T q.spatialCurve s := by
  rw [← q.snd_comp_curve]
  exact productBackwardActionDensity_eq_backwardReducedActionDensity g
    (q.curve_fst s) (q.mdifferentiableAt_curve hs)

/-- The product action density is interval integrable. -/
theorem intervalIntegrable_productBackwardActionDensity :
    IntervalIntegrable (productBackwardActionDensity g q.curve) volume a b := by
  apply q.intervalIntegrable_backwardReducedActionDensity.congr_uIoo
  rw [uIoo_of_le q.ordered]
  exact fun s hs ↦ (q.productBackwardActionDensity_curve hs).symm

/-- The projected spatial path has the same reduced action. -/
theorem productBackwardAction_curve :
    productBackwardAction g q.curve a b =
      backwardReducedAction I g T q.spatialCurve a b := by
  rw [← q.snd_comp_curve]
  refine productBackwardAction_eq_backwardReducedAction g (fun t _ ↦ q.curve_fst t) ?_
  rw [uIoo_of_le q.ordered]
  exact fun _ ↦ q.mdifferentiableAt_curve

/-- Restrict the path to a smaller closed parameter interval. -/
def restrict (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) : ProductBackwardPath g J T c d where
  spatial := fun s ↦ q.spatialCurve s
  ordered := hcd
  mapsTo_clock := q.mapsTo_clock.mono_left hsub
  contMDiffOn_spatial := q.contMDiffOn_spatial.congr_mono (TauCeti.eqOn_IccExtend hcd _) hsub
  intervalIntegrable_backwardReducedActionDensity := by
    have hsub' : uIcc c d ⊆ uIcc a b := by
      simpa only [uIcc_of_le hcd, uIcc_of_le q.ordered] using hsub
    have hInt := q.intervalIntegrable_backwardReducedActionDensity.mono_set hsub'
    apply hInt.backwardReducedActionDensity_congr_uIoo
    rw [uIoo_of_le hcd]
    exact (TauCeti.eqOn_IccExtend hcd _).symm.mono Ioo_subset_Icc_self

/-- The stored spatial values of a restriction come from the parent path. -/
@[simp]
theorem restrict_spatial (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) (s : Icc c d) :
    (q.restrict hcd hsub).spatial s = q.spatialCurve s := (rfl)

/-- The spatial curve of the restriction agrees with the original on the smaller interval. -/
theorem restrict_spatialCurve_eqOn (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    EqOn (q.restrict hcd hsub).spatialCurve q.spatialCurve (Icc c d) := by
  intro s hs
  rw [spatialCurve_apply _ hs, restrict_spatial]

/-- The spacetime curve of the restriction agrees with the original on the smaller interval. -/
theorem restrict_curve_eqOn (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    EqOn (q.restrict hcd hsub).curve q.curve (Icc c d) := by
  intro s hs
  apply Prod.ext
  · simp only [curve_fst]
  · simpa only [curve_snd] using q.restrict_spatialCurve_eqOn hcd hsub hs

/-- The product action of a restricted path is the original action on the smaller interval. -/
theorem productBackwardAction_restrict_curve (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    productBackwardAction g (q.restrict hcd hsub).curve c d =
      productBackwardAction g q.curve c d := by
  have hc : a ≤ c := (hsub (left_mem_Icc.mpr hcd)).1
  have hd : d ≤ b := (hsub (right_mem_Icc.mpr hcd)).2
  have hmono : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hc hd
  have hdiff : ∀ t ∈ uIoo c d, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q.curve t := by
    rw [uIoo_of_le hcd]
    exact fun _ hs ↦ q.mdifferentiableAt_curve (hmono hs)
  rw [(q.restrict hcd hsub).productBackwardAction_curve,
    productBackwardAction_eq_backwardReducedAction g (fun t _ ↦ q.curve_fst t) hdiff,
    q.snd_comp_curve]
  exact ((q.restrict_spatialCurve_eqOn hcd hsub).mono
    (uIoo_of_le hcd ▸ Ioo_subset_Icc_self)).backwardReducedAction_congr_uIoo

/-- The actions on the two surviving pieces at an intermediate parameter sum to the full action. -/
theorem productBackwardAction_add_adjacent_intervals {s : ℝ} (hs : s ∈ Icc a b) :
    productBackwardAction g q.curve a s + productBackwardAction g q.curve s b =
      productBackwardAction g q.curve a b := by
  have hleft : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le q.ordered]
    exact Icc_subset_Icc_right hs.2
  have hright : uIcc s b ⊆ uIcc a b := by
    rw [uIcc_of_le hs.2, uIcc_of_le q.ordered]
    exact Icc_subset_Icc_left hs.1
  simp only [productBackwardAction_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (q.intervalIntegrable_productBackwardActionDensity.mono_set hleft)
    (q.intervalIntegrable_productBackwardActionDensity.mono_set hright)

/-- The actions of the two restricted paths at an intermediate parameter sum to the full action. -/
theorem productBackwardAction_restrict_add_adjacent_intervals {s : ℝ} (hs : s ∈ Icc a b) :
    productBackwardAction g (q.restrict hs.1 (Icc_subset_Icc_right hs.2)).curve a s +
      productBackwardAction g (q.restrict hs.2 (Icc_subset_Icc_left hs.1)).curve s b =
      productBackwardAction g q.curve a b := by
  rw [q.productBackwardAction_restrict_curve, q.productBackwardAction_restrict_curve]
  exact q.productBackwardAction_add_adjacent_intervals hs

/-- Lift an ordinary spatial path whose backward clock stays in the prescribed time window. -/
def lift (γ : ℝ → M) (hab : a ≤ b)
    (hJ : MapsTo (fun s ↦ T - s) (Icc a b) J)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hInt : IntervalIntegrable (backwardReducedActionDensity g T γ) volume a b) :
    ProductBackwardPath g J T a b where
  spatial := fun s ↦ γ s
  ordered := hab
  mapsTo_clock := hJ
  contMDiffOn_spatial := hγ.congr (TauCeti.eqOn_IccExtend hab γ)
  intervalIntegrable_backwardReducedActionDensity := by
    apply hInt.backwardReducedActionDensity_congr_uIoo
    rw [uIoo_of_le hab]
    exact (TauCeti.eqOn_IccExtend hab γ).symm.mono Ioo_subset_Icc_self

/-- The stored spatial values of a lift agree with the input curve. -/
@[simp]
theorem lift_spatial (γ : ℝ → M) (hab : a ≤ b)
    (hJ : MapsTo (fun s ↦ T - s) (Icc a b) J)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hInt : IntervalIntegrable (backwardReducedActionDensity g T γ) volume a b)
    (s : Icc a b) :
    (lift (g := g) γ hab hJ hγ hInt).spatial s = γ s := (rfl)

/-- On the parameter interval, the lift agrees with the original spatial curve and clock. -/
theorem lift_curve_eqOn (γ : ℝ → M) (hab : a ≤ b)
    (hJ : MapsTo (fun s ↦ T - s) (Icc a b) J)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hInt : IntervalIntegrable (backwardReducedActionDensity g T γ) volume a b) :
    EqOn (lift (g := g) γ hab hJ hγ hInt).curve (productBackwardCurve T γ) (Icc a b) := by
  intro s hs
  apply Prod.ext
  · simp only [curve_fst, productBackwardCurve_fst]
  · rw [curve_snd, spatialCurve_apply _ hs, lift_spatial, productBackwardCurve_snd]

/-- Lifting preserves the ordinary reduced action of the input spatial curve. -/
theorem productBackwardAction_lift_curve (γ : ℝ → M) (hab : a ≤ b)
    (hJ : MapsTo (fun s ↦ T - s) (Icc a b) J)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hInt : IntervalIntegrable (backwardReducedActionDensity g T γ) volume a b) :
    productBackwardAction g (lift (g := g) γ hab hJ hγ hInt).curve a b =
      backwardReducedAction I g T γ a b := by
  rw [(lift γ hab hJ hγ hInt).productBackwardAction_curve]
  exact ((TauCeti.eqOn_IccExtend hab γ).mono
    (uIoo_of_le hab ▸ Ioo_subset_Icc_self)).backwardReducedAction_congr_uIoo

end ProductBackwardPath

end TauCeti.Manifold

end
