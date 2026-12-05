/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.ConsumerTheoryDuality.Expenditure
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Topology.Constructions.SumProd

/-!
# Shephard's lemma

Let `u` be a utility on the nonnegative orthant of `ι → ℝ` and `ū` a utility level. Shephard's
lemma says that for `u` upper semicontinuous on the orthant and prices `p` with positive
coordinates, if the Hicksian demand at `(p, ū)` is a single bundle `h`, then the expenditure
function `q ↦ expenditure u q ū` is differentiable in the prices at `p` with gradient the Hicksian
demand: `∂e/∂pᵢ = hᵢ`.

## Main results

* `hasFDerivAt_expenditure`: for `u` upper semicontinuous on the orthant and prices `p` with
  positive coordinates, if the Hicksian demand at `(p, ū)` is `{h}`, then the expenditure function
  has at `p` the derivative `q ↦ q ⬝ᵥ h`.
* `fderiv_expenditure_of_mem_hicksianDemand`: conversely, for every `u`, where the expenditure
  function is differentiable at prices with positive coordinates, its derivative is `q ↦ q ⬝ᵥ x`
  for every bundle `x` in the Hicksian demand;
  `fderiv_expenditure_apply_single_of_mem_hicksianDemand` states this as `∂e/∂pᵢ = xᵢ`.
* `subsingleton_hicksianDemand_of_differentiableAt`: hence there the Hicksian demand has at most one
  element.

No differentiability, monotonicity or convexity of `u` is assumed, and the upper contour sets need
be neither convex nor compact. The proof is the direct envelope argument: the expenditure is at most
`q ⬝ᵥ h`, with equality at `p`, and at least `e(p) + (q - p) ⬝ᵥ x_q` for a Hicksian bundle `x_q` at
`q`; the bundles `x_q` tend to `h` as `q → p`, by compactness and uniqueness of `h`. The
derivatives are written in coordinates as `∑ i, h i • proj i`, which is `q ↦ h ⬝ᵥ q` by
`TauCeti.sum_smul_proj_apply`.

## References

* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020), p. 2.
* Kim C. Border, *Convex analysis and profit/cost/support functions*, Caltech lecture notes
  (2016), Comparative statics.
-/

public section

open Set Filter Topology Asymptotics

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {ū : ℝ}

/-- If the Hicksian demand at `(p, ū)` is a single bundle `h`, then bundles in the Hicksian demand
at prices `q` tend to `h` as `q` tends to `p`. -/
private theorem tendsto_of_hicksianDemand_eq_singleton (hu : UpperSemicontinuousOn u (Ici 0))
    (hp : ∀ i, 0 < p i) {h : ι → ℝ} (hh : hicksianDemand u p ū = {h})
    {x : (ι → ℝ) → ι → ℝ} (hx : ∀ᶠ q in 𝓝 p, x q ∈ hicksianDemand u q ū) :
    Tendsto x (𝓝 p) (𝓝 h) := by
  obtain ⟨hh₀, hhu, hhmin⟩ := mem_hicksianDemand_iff.1 (hh ▸ mem_singleton h)
  -- Near `p`, the prices lie between `p / 2` and `2 p`.
  have hnear : ∀ᶠ q in 𝓝 p, (2⁻¹ : ℝ) • p ≤ q ∧ q ≤ (2 : ℝ) • p := by
    have hi : ∀ i, ∀ᶠ q in 𝓝 p, q i ∈ Ioo (2⁻¹ * p i) (2 * p i) := fun i =>
      ((continuous_apply i).tendsto p).eventually
        (Ioo_mem_nhds (by linarith [hp i]) (by linarith [hp i]))
    filter_upwards [eventually_all.2 hi] with q hq
    exact ⟨fun i => (hq i).1.le, fun i => (hq i).2.le⟩
  refine (isCompact_setOf_nonneg_and_le_and_dotProduct_le hu hp ū (4 * (p ⬝ᵥ h)))
    |>.tendsto_nhds_of_unique_mapClusterPt ?_ fun y hy hcl => ?_
  · -- So the bundles `x q` cost at most `4 (p ⬝ᵥ h)` at the prices `p`.
    filter_upwards [hx, hnear] with q hxq hq
    obtain ⟨hx₀, hxu, hxmin⟩ := mem_hicksianDemand_iff.1 hxq
    have h₁ := dotProduct_le_dotProduct_of_nonneg_right hq.1 hx₀
    have h₂ := dotProduct_le_dotProduct_of_nonneg_right hq.2 hh₀
    rw [smul_dotProduct, smul_eq_mul] at h₁ h₂
    exact ⟨hx₀, hxu, by linarith [hxmin h hh₀ hhu]⟩
  · -- A cluster point `y` costs at most `p ⬝ᵥ h`, since `q ⬝ᵥ x q ≤ q ⬝ᵥ h`, so it is `h`.
    have hcl' : MapClusterPt (p, y) (𝓝 p) (fun q => (q, x q)) := hcl.prodMk_of_tendsto tendsto_id
    have hyh : p ⬝ᵥ y ≤ p ⬝ᵥ h :=
      (isClosed_le (continuous_fst.dotProduct continuous_snd)
        (continuous_fst.dotProduct continuous_const)).mem_of_mapClusterPt
        (s := {r : (ι → ℝ) × (ι → ℝ) | r.1 ⬝ᵥ r.2 ≤ r.1 ⬝ᵥ h}) hcl'
        (hx.mono fun q hxq => (mem_hicksianDemand_iff.1 hxq).2.2 h hh₀ hhu)
    have hyD : y ∈ hicksianDemand u p ū :=
      mem_hicksianDemand_iff.2 ⟨hy.1, hy.2.1, fun z hz hzu => hyh.trans (hhmin z hz hzu)⟩
    rwa [hh] at hyD

/-- **Shephard's lemma.** For a utility upper semicontinuous on the orthant and prices with
positive coordinates, if the Hicksian demand at `(p, ū)` is a single bundle `h`, then the
expenditure function is differentiable in the prices at `p` with derivative `q ↦ q ⬝ᵥ h`. -/
theorem hasFDerivAt_expenditure (hu : UpperSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    {h : ι → ℝ} (hh : hicksianDemand u p ū = {h}) :
    HasFDerivAt (fun q => expenditure u q ū)
      (∑ i, h i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p := by
  have hhD : h ∈ hicksianDemand u p ū := hh ▸ mem_singleton h
  obtain ⟨hh₀, hhu, hhmin⟩ := mem_hicksianDemand_iff.1 hhD
  -- Choose a Hicksian bundle `x q` at all prices `q` with positive coordinates.
  have hex : ∀ q : ι → ℝ, ∃ y, (∀ i, 0 < q i) → y ∈ hicksianDemand u q ū := fun q => by
    by_cases hq : ∀ i, 0 < q i
    · exact ⟨_, fun _ => (nonempty_hicksianDemand hu hq ⟨h, hh₀, hhu⟩).some_mem⟩
    · exact ⟨h, fun hq' => absurd hq' hq⟩
  choose x hx using hex
  replace hx : ∀ᶠ q in 𝓝 p, x q ∈ hicksianDemand u q ū :=
    (eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
      (eventually_gt_nhds (hp i))).mono fun q hq => hx q hq
  have hxh := tendsto_of_hicksianDemand_eq_singleton hu hp hh hx
  -- The error term `(q - p) ⬝ᵥ (x q - h)` is `o(q - p)`.
  have hR : (fun q => (q - p) ⬝ᵥ (x q - h)) =o[𝓝 p] fun q => q - p := by
    simp only [dotProduct]
    refine IsLittleO.fun_sum fun i _ => ?_
    have h₁ : (fun q => (x q - h) i) =o[𝓝 p] fun _ => (1 : ℝ) := by
      refine (isLittleO_one_iff ℝ).2 ?_
      simpa using (((continuous_apply i).tendsto h).comp hxh).sub_const (h i)
    have h₂ : (fun q => (q - p) i) =O[𝓝 p] fun q => ‖q - p‖ :=
      (isBigO_of_le _ fun q => norm_le_pi_norm (q - p) i).norm_right
    -- `(q - p) i * (x q - h) i = o(‖q - p‖ * 1)`, and `o(‖q - p‖)` is `o(q - p)`.
    simpa using h₂.mul_isLittleO h₁
  -- The expenditure lies between `e(p) + (q - p) ⬝ᵥ x q` and `e(p) + (q - p) ⬝ᵥ h`.
  refine HasFDerivAt.of_isLittleO <| (IsBigO.of_bound' ?_).trans_isLittleO hR
  filter_upwards [hx] with q hxq
  rw [sum_smul_proj_apply, dotProduct_comm h (q - p),
    expenditure_eq_dotProduct_of_mem_hicksianDemand hxq,
    expenditure_eq_dotProduct_of_mem_hicksianDemand hhD, Real.norm_eq_abs, Real.norm_eq_abs]
  obtain ⟨hx₀, hxu, hxmin⟩ := mem_hicksianDemand_iff.1 hxq
  have h₁ := hhmin _ hx₀ hxu
  have h₂ := hxmin _ hh₀ hhu
  simp only [sub_dotProduct, dotProduct_sub]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

/-- For every utility and prices with positive coordinates, where the expenditure function is
differentiable, its derivative is `q ↦ q ⬝ᵥ x` for every bundle `x` in the Hicksian demand. -/
theorem fderiv_expenditure_of_mem_hicksianDemand (hp : ∀ i, 0 < p i)
    (hd : DifferentiableAt ℝ (fun q => expenditure u q ū) p) {x : ι → ℝ}
    (hx : x ∈ hicksianDemand u p ū) :
    fderiv ℝ (fun q => expenditure u q ū) p =
      ∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i := by
  -- `q ↦ q ⬝ᵥ x - e(q)` is nonnegative near `p` and vanishes at `p`.
  have hmin : IsLocalMin (fun q => q ⬝ᵥ x - expenditure u q ū) p := by
    filter_upwards [eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
      (eventually_gt_nhds (hp i))] with q hq
    rw [← expenditure_eq_dotProduct_of_mem_hicksianDemand hx, sub_self, sub_nonneg]
    exact expenditure_le_dotProduct (fun i => (hq i).le) (mem_hicksianDemand_iff.1 hx).1
      (mem_hicksianDemand_iff.1 hx).2.1
  have hL : HasFDerivAt (fun q => q ⬝ᵥ x)
      (∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p := by
    -- `q ↦ q ⬝ᵥ x` is the continuous linear map `∑ i, x i • proj i` itself.
    convert (∑ i, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
      using 1
    ext q
    rw [sum_smul_proj_apply, dotProduct_comm x q]
  exact (sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero (hL.sub hd.hasFDerivAt))).symm

/-- For every utility and prices with positive coordinates, where the expenditure function is
differentiable, every bundle in the Hicksian demand is its gradient: `∂e/∂pᵢ = xᵢ`. -/
theorem fderiv_expenditure_apply_single_of_mem_hicksianDemand [DecidableEq ι] (hp : ∀ i, 0 < p i)
    (hd : DifferentiableAt ℝ (fun q => expenditure u q ū) p) {x : ι → ℝ}
    (hx : x ∈ hicksianDemand u p ū) (i : ι) :
    fderiv ℝ (fun q => expenditure u q ū) p (Pi.single i 1) = x i := by
  rw [fderiv_expenditure_of_mem_hicksianDemand hp hd hx, sum_smul_proj_apply, dotProduct_single_one]

/-- The converse of Shephard's lemma, for every utility: at prices with positive coordinates where
the expenditure function is differentiable, the Hicksian demand has at most one element. -/
theorem subsingleton_hicksianDemand_of_differentiableAt (hp : ∀ i, 0 < p i)
    (hd : DifferentiableAt ℝ (fun q => expenditure u q ū) p) :
    (hicksianDemand u p ū).Subsingleton := fun x hx y hy =>
  dotProduct_eq x y fun v => by
    rw [← sum_smul_proj_apply, ← sum_smul_proj_apply,
      ← fderiv_expenditure_of_mem_hicksianDemand hp hd hx,
      ← fderiv_expenditure_of_mem_hicksianDemand hp hd hy]

end TauCeti.ConsumerTheoryDuality
