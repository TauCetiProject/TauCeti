/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
public import TauCeti.Geometry.RicciFlow.ReducedAction.Product
import TauCeti.Analysis.Real.Sqrt

/-!
# Reduced distance on products

Pairing admissible curves adds their actions. Conversely, the projections of an admissible
product curve are admissible when their scalar terms are integrable and either kinetic term
is measurable. Continuity of both scalar fields and either metric family on the backward slab
gives these conditions. Uniform scalar lower bounds then give additivity of reduced distance,
including empty competitor sets.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {h : ℝ → ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)}
  {α : ℝ → M × N} {β : ℝ → M} {γ : ℝ → N} {T b : ℝ}
  {p q : M} {x y : N}

/-- Pairing admissible curves for the two factors gives an admissible product curve. -/
theorem IsReducedActionPath.prodMk (hβ : IsReducedActionPath I g T b p q β)
    (hγ : IsReducedActionPath J h T b x y γ) :
    IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T b
      (p, x) (q, y) (fun s ↦ (β s, γ s)) := by
  refine ⟨hβ.nonneg, Prod.ext hβ.source hγ.source, Prod.ext hβ.target hγ.target,
    hβ.continuousOn.prodMk hγ.continuousOn, hβ.contMDiffOn.prodMk hγ.contMDiffOn, ?_⟩
  have hd := (hβ.contMDiffOn.prodMk hγ.contMDiffOn).mdifferentiableOn (by norm_num)
  rw [← uIoo_of_le hβ.nonneg] at hd
  exact (hβ.intervalIntegrable.add hγ.intervalIntegrable).congr_uIoo
    (regularizedReducedActionDensity_prodTangentSpace_eqOn hd).symm

/-- A product competitor gives admissible competitors in the factors when the scalar terms
are integrable separately and one projected kinetic term is measurable. -/
theorem IsReducedActionPath.fst_and_snd
    (hα : IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T b
      (p, x) (q, y) α)
    (hg : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s).1) volume 0 b)
    (hh : IntervalIntegrable
      (fun s ↦ 2 * s ^ 2 * (h (T - s ^ 2)).scalarCurvature (α s).2) volume 0 b)
    (hm : AEStronglyMeasurable (regularizedReducedEnergy g T (Prod.fst ∘ α))
      (volume.restrict (Ioo 0 b)) ∨
      AEStronglyMeasurable (regularizedReducedEnergy h T (Prod.snd ∘ α))
        (volume.restrict (Ioo 0 b))) :
    IsReducedActionPath I g T b p q (Prod.fst ∘ α) ∧
      IsReducedActionPath J h T b x y (Prod.snd ∘ α) := by
  have hd := hα.contMDiffOn.mdifferentiableOn (by norm_num)
  rw [← uIoo_of_le hα.nonneg] at hd hm
  obtain ⟨hgint, hhint⟩ :=
    (intervalIntegrable_regularizedReducedActionDensity_prodTangentSpace_iff
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        (hd s hs).mdifferentiableAt (isOpen_Ioo.mem_nhds hs)) hg hh hm).1 hα.intervalIntegrable
  exact ⟨⟨hα.nonneg, congrArg Prod.fst hα.source, congrArg Prod.fst hα.target,
      hα.continuousOn.fst, contMDiff_fst.comp_contMDiffOn hα.contMDiffOn, hgint⟩,
    ⟨hα.nonneg, congrArg Prod.snd hα.source, congrArg Prod.snd hα.target,
      hα.continuousOn.snd, contMDiff_snd.comp_contMDiffOn hα.contMDiffOn, hhint⟩⟩

private theorem coe_normalizedAction_prodTangentSpace
    (hα : IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T b
      (p, x) (q, y) α)
    (hβ : IsReducedActionPath I g T b p q (Prod.fst ∘ α))
    (hγ : IsReducedActionPath J h T b x y (Prod.snd ∘ α)) :
    ((regularizedReducedAction (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T α 0 b /
        (2 * b) : ℝ) : EReal) =
      ((regularizedReducedAction I g T (Prod.fst ∘ α) 0 b / (2 * b) : ℝ) : EReal) +
      ((regularizedReducedAction J h T (Prod.snd ∘ α) 0 b / (2 * b) : ℝ) : EReal) := by
  have hd := hα.contMDiffOn.mdifferentiableOn (by norm_num)
  rw [← uIoo_of_le hα.nonneg] at hd
  have hae : ∀ᵐ s ∂volume.restrict (uIoo 0 b), MDifferentiableAt 𝓘(ℝ) (I.prod J) α s :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      (hd s hs).mdifferentiableAt (isOpen_Ioo.mem_nhds hs)
  rw [regularizedReducedAction_prodTangentSpace hae hβ.intervalIntegrable hγ.intervalIntegrable,
    add_div, EReal.coe_add]

/-- If every product competitor projects to admissible factor competitors, reduced distance
splits as a sum. The two exclusions are needed when one factor has no competitors and the
other factor's action is unbounded below: the product has no competitors, but the sum of
opposite infinities in `EReal` is `⊥`. -/
theorem reducedDistance_prodTangentSpace_of_admissible_projections {S : Set ℝ} {τ : ℝ}
    (hproj : 0 < τ → ∀ α, IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T
      (Real.sqrt τ) (p, x) (q, y) α →
      IsReducedActionPath I g T (Real.sqrt τ) p q (Prod.fst ∘ α) ∧
        IsReducedActionPath J h T (Real.sqrt τ) x y (Prod.snd ∘ α))
    (hL : reducedDistance I g S T p q τ = ⊤ → reducedDistance J h S T x y τ ≠ ⊥)
    (hR : reducedDistance J h S T x y τ = ⊤ → reducedDistance I g S T p q τ ≠ ⊥) :
    reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) S T (p, x) (q, y) τ =
      reducedDistance I g S T p q τ + reducedDistance J h S T x y τ := by
  by_cases hs : 0 < τ ∧ Icc (T - τ) T ⊆ S
  swap
  · simp only [reducedDistance_eq_top_of_invalid_slab hs, EReal.top_add_top]
  obtain ⟨hτ, hslab⟩ := hs
  let G := fun t ↦ (g t).prodTangentSpace (h t)
  let P := reducedDistance (I.prod J) G S T (p, x) (q, y) τ
  let L := reducedDistance I g S T p q τ
  let R := reducedDistance J h S T x y τ
  -- Use the local distance names to compare the two infima.
  change P = L + R
  have hlo : L + R ≤ P := (le_reducedDistance_iff hτ hslab).2 fun α hα ↦ by
    obtain ⟨hβ, hγ⟩ := hproj hτ α hα
    rw [coe_normalizedAction_prodTangentSpace hα hβ hγ]
    exact add_le_add (hβ.reducedDistance_le hτ hslab) (hγ.reducedDistance_le hτ hslab)
  refine le_antisymm ?_ hlo
  by_cases hlt : L = ⊤
  · rw [hlt, EReal.top_add_of_ne_bot (hL hlt)]
    exact le_top
  by_cases hrt : R = ⊤
  · rw [hrt, EReal.add_top_of_ne_bot (hR hrt)]
    exact le_top
  rw [add_comm]
  apply (EReal.sub_le_iff_le_add (b := L) (c := R) (Or.inr hrt) (Or.inl hlt)).1
  apply (le_reducedDistance_iff hτ hslab).2
  intro γ hγ
  let c : ℝ := regularizedReducedAction J h T γ 0 (Real.sqrt τ) / (2 * Real.sqrt τ)
  -- Keep the fixed competitor's finite action visible in the subtraction argument.
  change P - L ≤ (c : EReal)
  apply EReal.sub_le_of_le_add
  have hpc : P - (c : EReal) ≤ L := (le_reducedDistance_iff hτ hslab).2 fun β hβ ↦ by
    apply EReal.sub_le_of_le_add
    have hpair := hβ.prodMk hγ
    have hle := hpair.reducedDistance_le hτ hslab
    rw [coe_normalizedAction_prodTangentSpace hpair hβ hγ] at hle
    exact hle
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c))
    (Or.inl (EReal.coe_ne_top c))).1 hpc

/-- A product competitor on a closed backward slab projects to admissible curves when both
scalar fields and either metric family are continuous on that slab. -/
theorem IsReducedActionPath.fst_and_snd_of_continuousOn
    (hα : IsReducedActionPath (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) T b
      (p, x) (q, y) α)
    (hcMetric : IsContinuousMetricFamilyOn g (Icc (T - b ^ 2) T) ∨
      IsContinuousMetricFamilyOn h (Icc (T - b ^ 2) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ))
    (hRh : ContinuousOn (fun z : ℝ × N ↦ (h z.1).scalarCurvature z.2)
      (Icc (T - b ^ 2) T ×ˢ univ)) :
    IsReducedActionPath I g T b p q (Prod.fst ∘ α) ∧
      IsReducedActionPath J h T b x y (Prod.snd ∘ α) := by
  have ht : MapsTo (fun s : ℝ ↦ T - s ^ 2) (Icc 0 b) (Icc (T - b ^ 2) T) :=
    Real.mapsTo_sub_sq_Icc hα.nonneg
  have hc : ContinuousOn (fun s : ℝ ↦ T - s ^ 2) (Icc 0 b) :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have hw : ContinuousOn (fun s : ℝ ↦ 2 * s ^ 2) (Icc 0 b) :=
    (continuous_const.mul (continuous_id.pow 2)).continuousOn
  have hg' := hRg.comp (hc.prodMk hα.continuousOn.fst) (fun _ hs ↦ ⟨ht hs, mem_univ _⟩)
  have hh' := hRh.comp (hc.prodMk hα.continuousOn.snd) (fun _ hs ↦ ⟨ht hs, mem_univ _⟩)
  refine hα.fst_and_snd ((hw.mul hg').intervalIntegrable_of_Icc hα.nonneg)
    ((hw.mul hh').intervalIntegrable_of_Icc hα.nonneg) ?_
  have ht' := ht.mono_left Ioo_subset_Icc_self
  rcases hcMetric with hg | hh
  · have hβ := contMDiff_fst.comp_contMDiffOn hα.contMDiffOn
    apply Or.inl
    exact (continuousOn_regularizedReducedEnergy hg ht'
      (fun s hs ↦ (hβ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs))).aestronglyMeasurable
        measurableSet_Ioo
  · have hγ := contMDiff_snd.comp_contMDiffOn hα.contMDiffOn
    apply Or.inr
    exact (continuousOn_regularizedReducedEnergy hh ht'
      (fun s hs ↦ (hγ s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs))).aestronglyMeasurable
        measurableSet_Ioo

/-- The reduced distance of a product of metric families is the sum of the reduced distances
assuming continuous scalar fields, continuity of either metric family,
and a uniform lower bound for each scalar field. -/
theorem reducedDistance_prodTangentSpace {S : Set ℝ} {τ R₁ R₂ : ℝ}
    (hcMetric : IsContinuousMetricFamilyOn g (Icc (T - τ) T) ∨
      IsContinuousMetricFamilyOn h (Icc (T - τ) T))
    (hRg : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hRh : ContinuousOn (fun z : ℝ × N ↦ (h z.1).scalarCurvature z.2)
      (Icc (T - τ) T ×ˢ univ))
    (hg₀ : ∀ t ∈ Icc (T - τ) T, ∀ z, R₁ ≤ (g t).scalarCurvature z)
    (hh₀ : ∀ t ∈ Icc (T - τ) T, ∀ z, R₂ ≤ (h t).scalarCurvature z) :
    reducedDistance (I.prod J) (fun t ↦ (g t).prodTangentSpace (h t)) S T (p, x) (q, y) τ =
      reducedDistance I g S T p q τ + reducedDistance J h S T x y τ := by
  apply reducedDistance_prodTangentSpace_of_admissible_projections
  · intro hτ α hα
    have hsq := Real.sq_sqrt hτ.le
    exact hα.fst_and_snd_of_continuousOn (by rwa [hsq]) (by rwa [hsq]) (by rwa [hsq])
  · exact fun _ ↦ reducedDistance_ne_bot_of_scalar_lower_bound hh₀
  · exact fun _ ↦ reducedDistance_ne_bot_of_scalar_lower_bound hg₀

end TauCeti.Manifold
