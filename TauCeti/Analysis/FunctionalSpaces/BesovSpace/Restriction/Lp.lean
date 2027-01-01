/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Restriction.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov

/-!
# Besov spaces of positive smoothness on open sets consist of `Lᵖ` functions

For `s > 0` every element of `B^s_{p,q}(E)` is a function in `Lᵖ`. So every element of the
restriction space `B^s_{p,q}(Ω)` of an open set `Ω` is a function in `Lᵖ(Ω)`, with
`‖u‖_{Lᵖ(Ω)} ≤ (1 - 2^{-s})⁻¹ ‖u‖`. The function determines the element.

If `Ω` is bounded, then `B^s_{p,q}(Ω)` contains the restriction of every smooth function on `E`, in
particular the constants: multiply by a smooth cutoff equal to `1` on `Ω`. The cutoff does not
change the restriction to `Ω`. By the `Lᵖ` bound the norm of a nonzero constant is positive when `Ω`
is nonempty.

## Main declarations

* `TauCeti.BesovSpaceOn.toLpCLM`: the continuous inclusion `B^s_{p,q}(Ω) → Lᵖ(Ω)` for `s > 0`.
* `TauCeti.BesovSpaceOn.toDistribution_eq_ofFun_toLpCLM`: the distribution on `Ω` of an element is
  the distribution of its `Lᵖ` function.
* `TauCeti.BesovSpaceOn.toLpCLM_restrictOfLE_ae_eq` and `TauCeti.BesovSpaceOn.toLpCLM_bumpEquiv`:
  the `Lᵖ` function under restriction to a smaller open set and under a change of bump function.
* `TauCeti.BesovSpaceOn.toLpCLM_injective`, `TauCeti.BesovSpaceOn.norm_toLpCLM_apply_le`: the
  inclusion is injective, with norm at most `(1 - 2^{-s})⁻¹`.
* `TauCeti.BesovSpaceOn.exists_toLpCLM_ae_eq_of_contDiff` and
  `TauCeti.BesovSpaceOn.exists_toLpCLM_ae_eq_const`: smooth functions and constants belong to
  `B^s_{p,q}(Ω)` for bounded `Ω`.

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.2 and Chapter 3.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Metric
open scoped ENNReal SchwartzMap Distributions ContDiff

namespace TauCeti.BesovSpaceOn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Ω : Opens E}

/-- The `Lᵖ` function of an element of `B^s_{p,q}(E)` that vanishes on `Ω` as a distribution
vanishes almost everywhere on `Ω`. -/
private theorem toLpCLM_ae_eq_zero_of_mem_vanishingOn (hs : 0 < s) {u : BesovSpace F φ s p q}
    (hu : u ∈ BesovSpace.vanishingOn F φ s p q Ω) :
    BesovSpace.toLpCLM F φ p q hs u =ᵐ[volume.restrict Ω] 0 := by
  have hloc : LocallyIntegrableOn (BesovSpace.toLpCLM F φ p q hs u) Ω volume :=
    ((Lp.memLp _).locallyIntegrable Fact.out).locallyIntegrableOn _
  have h0 : Distribution.ofFun Ω (BesovSpace.toLpCLM F φ p q hs u) volume ⊤ = 0 := by
    rw [← TemperedDistribution.toDistribution_toTemperedDistribution, BesovSpace.coe_toLpCLM]
    exact BesovSpace.mem_vanishingOn_iff.1 hu
  have h := Distribution.ae_eq_zero_of_notMem_dsupport_ofFun (n := ⊤) hloc
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [h] with x hx hxΩ
  exact hx hxΩ (by rw [h0]; simp)

/-- An element that vanishes on `Ω` has the `Lᵖ(Ω)` function zero. -/
private theorem vanishingOn_le_ker_restrict_toLpCLM (hs : 0 < s) :
    BesovSpace.vanishingOn F φ s p q Ω ≤
      (LpToLpRestrictCLM E F ℂ volume p Ω ∘L BesovSpace.toLpCLM F φ p q hs).ker := by
  intro u hu
  refine LinearMap.mem_ker.2 (Lp.ext ?_)
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (Ω : Set E) (BesovSpace.toLpCLM F φ p q hs u),
    toLpCLM_ae_eq_zero_of_mem_vanishingOn hs hu,
    Lp.coeFn_zero F p (volume.restrict (Ω : Set E))] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

variable (F φ p q Ω) in
/-- **The inclusion `B^s_{p,q}(Ω) ⊆ Lᵖ(Ω)` for `s > 0`.** It sends the restriction of `u` to the
restriction of the `Lᵖ` function of `u`. -/
def toLpCLM (hs : 0 < s) : BesovSpaceOn F φ s p q Ω →L[ℂ] Lp F p (volume.restrict (Ω : Set E)) :=
  (BesovSpace.vanishingOn F φ s p q Ω).liftQL
    (LpToLpRestrictCLM E F ℂ volume p Ω ∘L BesovSpace.toLpCLM F φ p q hs)
    (vanishingOn_le_ker_restrict_toLpCLM hs)

/-- The `Lᵖ(Ω)` function of a restriction, as an element of `Lᵖ(Ω)`. -/
private theorem toLpCLM_restrict (hs : 0 < s) (u : BesovSpace F φ s p q) :
    toLpCLM F φ p q Ω hs (restrict F φ s p q Ω u) =
      LpToLpRestrictCLM E F ℂ volume p Ω (BesovSpace.toLpCLM F φ p q hs u) := by
  rw [toLpCLM, restrict_apply, Submodule.liftQL_apply, Submodule.liftQ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

/-- The `Lᵖ(Ω)` function of a restriction is the restriction of the `Lᵖ` function. -/
theorem toLpCLM_restrict_ae_eq (hs : 0 < s) (u : BesovSpace F φ s p q) :
    toLpCLM F φ p q Ω hs (restrict F φ s p q Ω u) =ᵐ[volume.restrict Ω]
      BesovSpace.toLpCLM F φ p q hs u := by
  rw [toLpCLM_restrict]
  exact LpToLpRestrictCLM_coeFn ℂ (Ω : Set E) (BesovSpace.toLpCLM F φ p q hs u)

/-- Restriction to a smaller open set restricts the `Lᵖ` function. -/
theorem toLpCLM_restrictOfLE_ae_eq (hs : 0 < s) {Ω' : Opens E} (h : Ω' ≤ Ω)
    (x : BesovSpaceOn F φ s p q Ω) :
    toLpCLM F φ p q Ω' hs (restrictOfLE F φ s p q h x) =ᵐ[volume.restrict Ω']
      toLpCLM F φ p q Ω hs x := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  rw [restrictOfLE_restrict]
  have hΩ : toLpCLM F φ p q Ω hs (restrict F φ s p q Ω u) =ᵐ[volume.restrict Ω']
      BesovSpace.toLpCLM F φ p q hs u :=
    ae_restrict_of_ae_restrict_of_subset h (toLpCLM_restrict_ae_eq hs u)
  exact (toLpCLM_restrict_ae_eq hs u).trans hΩ.symm

/-- The `Lᵖ` function does not depend on the bump function used to define the space. -/
@[simp]
theorem toLpCLM_bumpEquiv (hs : 0 < s) (φ' : ContDiffBump (0 : E))
    (x : BesovSpaceOn F φ s p q Ω) :
    toLpCLM F φ' p q Ω hs (bumpEquiv F φ φ' s p q Ω x) = toLpCLM F φ p q Ω hs x := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  have h : BesovSpace.toLpCLM F φ' p q hs (BesovSpace.bumpEquiv F φ φ' s p q u) =
      BesovSpace.toLpCLM F φ p q hs u := Lp.toTemperedDistribution_injective (by simp)
  rw [bumpEquiv_restrict, toLpCLM_restrict, toLpCLM_restrict, h]

/-- The distribution on `Ω` of an element of `B^s_{p,q}(Ω)`, `s > 0`, is that of its `Lᵖ`
function. -/
theorem toDistribution_eq_ofFun_toLpCLM (hs : 0 < s) (x : BesovSpaceOn F φ s p q Ω) :
    toDistribution F φ s p q Ω x =
      Distribution.ofFun Ω (toLpCLM F φ p q Ω hs x) volume ⊤ := by
  obtain ⟨u, rfl⟩ := restrict_surjective x
  rw [toDistribution_restrict, ← BesovSpace.coe_toLpCLM hs,
    TemperedDistribution.toDistribution_toTemperedDistribution]
  exact Distribution.ofFun_congr_ae (toLpCLM_restrict_ae_eq hs u).symm

/-- For `s > 0` an element of `B^s_{p,q}(Ω)` is determined by its `Lᵖ` function. -/
theorem toLpCLM_injective (hs : 0 < s) : Function.Injective (toLpCLM F φ p q Ω hs) := by
  intro x y h
  refine toDistribution_injective F φ s p q Ω ?_
  rw [toDistribution_eq_ofFun_toLpCLM hs, toDistribution_eq_ofFun_toLpCLM hs, h]

/-- The `Lᵖ(Ω)` norm is at most `(1 - 2^{-s})⁻¹` times the norm of `B^s_{p,q}(Ω)`. -/
theorem norm_toLpCLM_apply_le (hs : 0 < s) (x : BesovSpaceOn F φ s p q Ω) :
    ‖toLpCLM F φ p q Ω hs x‖ ≤ (1 - 2 ^ (-s))⁻¹ * ‖x‖ := by
  have hC : 0 ≤ (1 - (2 : ℝ) ^ (-s))⁻¹ := inv_nonneg.2 <| sub_nonneg.2 <|
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos_of_nonneg hs.le)
  refine le_mul_norm_of_forall_restrict_eq hC fun u hu ↦ ?_
  refine le_trans ?_ (BesovSpace.norm_toLpCLM_apply_le hs u)
  rw [← hu, toLpCLM_restrict]
  -- By definition `LpToLpRestrictCLM` sends `f` to `((Lp.memLp f).restrict Ω).toLp f`.
  exact norm_Lp_toLp_restrict_le _ _

/-- **Smooth functions on bounded sets.** If `Ω` is bounded and `f` is smooth on `E`, then `f`
restricted to `Ω` belongs to `B^s_{p,q}(Ω)`, for `s > 0`. No decay of `f` is assumed. -/
theorem exists_toLpCLM_ae_eq_of_contDiff (hs : 0 < s) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∃ x : BesovSpaceOn F φ s p q Ω, toLpCLM F φ p q Ω hs x =ᵐ[volume.restrict Ω] f := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  -- A cutoff equal to `1` on `Ω`.
  let χ : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, lt_add_one _⟩
  have hc : HasCompactSupport fun x ↦ χ x • f x := χ.hasCompactSupport.smul_right
  have hsm : ContDiff ℝ ∞ fun x ↦ χ x • f x := χ.contDiff.smul hf
  let g : 𝓢(E, F) := hc.toSchwartzMap hsm
  have hg (x : E) : g x = χ x • f x := HasCompactSupport.toSchwartzMap_toFun _ _ x
  let u : BesovSpace F φ s p q := SchwartzMap.toBesovSpaceCLM F φ s p q g
  have hu : BesovSpace.toLpCLM F φ p q hs u = g.toLp p volume :=
    Lp.toTemperedDistribution_injective <| by simp [u]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ⟨restrict F φ s p q Ω u, ?_⟩
  filter_upwards [toLpCLM_restrict_ae_eq hs u, ae_restrict_of_ae (g.coeFn_toLp hp0 volume),
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3
  rw [h1, hu, h2, hg, χ.one_of_mem_closedBall
    (closedBall_subset_closedBall (le_max_left _ _) (hR h3)), one_smul]

/-- The constant functions belong to `B^s_{p,q}(Ω)` for bounded `Ω` and `s > 0`. -/
theorem exists_toLpCLM_ae_eq_const (hs : 0 < s) (hΩ : Bornology.IsBounded (Ω : Set E)) (c : F) :
    ∃ x : BesovSpaceOn F φ s p q Ω,
      toLpCLM F φ p q Ω hs x =ᵐ[volume.restrict Ω] fun _ ↦ c :=
  exists_toLpCLM_ae_eq_of_contDiff hs hΩ contDiff_const

end TauCeti.BesovSpaceOn
