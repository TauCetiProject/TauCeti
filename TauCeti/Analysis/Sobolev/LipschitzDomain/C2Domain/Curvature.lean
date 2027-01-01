/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.Analysis.InnerProductSpace.OuterUnitNormal.Curvature
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Affine.Isometry.Basic

/-!
# Curvature of a domain with `C²` boundary

On the boundary of a `C²` domain, the outer unit normal `ν` is differentiable along the
boundary. Every vector perpendicular to `ν(x)` is the velocity of a boundary curve, so
`fderivWithin ℝ ν (frontier Ω) x` is uniquely determined on these vectors. Its tangential
trace `Set.sumPrincipalCurvatures` is the sum of the principal curvatures, with positive
sign on a sphere. Both the second fundamental form and its trace are nonnegative on
convex domains, the sign needed in the boundary identities for the Hessian energy.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open Filter Topology TauCeti Submodule
open scoped Gradient InnerProductSpace

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace IsC2Domain

variable [CompleteSpace E] {Ω : Set (WithLp 2 (ℝ × E))} {x v : WithLp 2 (ℝ × E)}

/-- The outer unit normal of a `C²` domain is differentiable along the frontier. -/
theorem differentiableOn_outerUnitNormal (hΩ : Ω.IsC2Domain) :
    DifferentiableOn ℝ Ω.outerUnitNormal (frontier Ω) := by
  intro x hx
  obtain ⟨e, φ, a, b, hex, ha, hb, -, hφ, -, hgraph⟩ := isC2Domain_iff.mp hΩ |>.2 x hx
  let g := fun y ↦ ∇ φ (e y).snd
  have hg : DifferentiableAt ℝ g x :=
    ((hφ.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero _).comp x
      ((WithLp.sndL 2 ℝ ℝ E).differentiableAt.comp x e.hasFDerivAt.differentiableAt)
  have hn : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (1 + ‖g y‖ ^ 2))⁻¹) x :=
    (((hg.norm_sq ℝ).const_add 1).sqrt (by positivity)).inv (by positivity)
  have hp : DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 ((-1 : ℝ), g y)) x :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.differentiableAt.comp x
      ((differentiableAt_const _).prodMk hg)
  have hd := e.linearIsometryEquiv.symm.toContinuousLinearEquiv.differentiableAt.comp x
    (hn.smul hp)
  refine hd.differentiableWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  have hC : ∀ᶠ y in 𝓝 x, e y ∈ normalCylinder a b :=
    e.continuous.continuousAt.eventually ((isOpen_normalCylinder a b).eventually_mem
      (hex ▸ zero_mem_normalCylinder ha hb))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC, self_mem_nhdsWithin] with y hy hyΩ
  exact outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hy hyΩ
    (hφ.differentiable two_ne_zero _)

/-- Every vector orthogonal to the outer normal is the velocity of a curve lying locally
in the boundary. -/
theorem exists_hasDerivAt_eventually_mem_frontier (hΩ : Ω.IsC2Domain) (hx : x ∈ frontier Ω)
    (hv : ⟪Ω.outerUnitNormal x, v⟫_ℝ = 0) :
    ∃ c : ℝ → WithLp 2 (ℝ × E), c 0 = x ∧ HasDerivAt c v 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ frontier Ω := by
  obtain ⟨e, φ, a, b, hex, ha, hb, hp, hφ, hd, hgraph⟩ := isC2Domain_iff.mp hΩ |>.2 x hx
  have hxC : e x ∈ normalCylinder a b := hex ▸ zero_mem_normalCylinder ha hb
  have hg : ∇ φ 0 = 0 := gradient_eq_zero_iff.mpr hd
  have hv₀ : (e.linearIsometryEquiv v).fst = 0 := by
    rw [outerUnitNormal_eq_of_symm_mem_iff hφ.continuous hgraph hxC hx
      (hφ.differentiable two_ne_zero _), hex, ← e.linearIsometryEquiv.inner_map_map] at hv
    simpa [hg, WithLp.prod_inner_apply] using hv
  let w := (e.linearIsometryEquiv v).snd
  let p := fun t : ℝ ↦ normalGraphEmbedding φ (t • w)
  have hp₀ : p 0 = 0 := by simp [p, normalGraphEmbedding_apply, hp, WithLp.ext_iff]
  have hp' : HasDerivAt p (e.linearIsometryEquiv v) 0 := by
    have hw : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
    have h := (hφ.differentiable two_ne_zero 0).hasFDerivAt.normalGraphEmbedding
      |>.comp_hasDerivAt_of_eq 0 hw (zero_smul ℝ w).symm
    refine h.congr_deriv ?_
    simp [hd, WithLp.ext_iff, Prod.ext_iff, normalGraphEmbedding_apply, hv₀, w]
  refine ⟨e.symm ∘ p, by simp [hp₀, ← hex], ?_, ?_⟩
  · simpa using e.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp'
  · have hC := isOpen_normalCylinder (E := E) a b
    have he : e.symm ⁻¹' Ω ∩ normalCylinder a b =
        {z | φ z.snd < z.fst} ∩ normalCylinder a b :=
      Set.ext fun z ↦ and_congr_left (hgraph z)
    filter_upwards [hp'.continuousAt.eventually (hC.eventually_mem
      (hp₀ ▸ zero_mem_normalCylinder ha hb))] with t ht
    apply e.symm.continuous.frontier_preimage_subset Ω
    suffices p t ∈ frontier (e.symm ⁻¹' Ω) ∩ normalCylinder a b from this.1
    rw [← frontier_inter_open_inter hC, he, frontier_inter_open_inter hC,
      frontier_setOf_lt_fst hφ.continuous]
    exact ⟨by simp [p], ht⟩

/-- The second fundamental form with respect to the outer normal is nonnegative on
tangent vectors to the boundary of a convex domain. -/
theorem inner_fderivWithin_outerUnitNormal_nonneg (hΩ : Ω.IsC2Domain) (hc : Convex ℝ Ω)
    (hx : x ∈ frontier Ω) (hv : ⟪Ω.outerUnitNormal x, v⟫_ℝ = 0) :
    0 ≤ ⟪v, fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x v⟫_ℝ := by
  obtain ⟨c, h₀, hd, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx hv
  have hn := (hΩ.differentiableOn_outerUnitNormal x hx).hasFDerivWithinAt
    |>.comp_hasDerivAt_of_eq 0 hd hcF h₀.symm
  -- Pair the two difference quotients. Monotonicity of the normal gives the sign.
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).inner
    (hasDerivAt_iff_tendsto_slope.mp hn)) ?_
  filter_upwards [hcF.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module, slope_def_module, Function.comp_apply, Function.comp_apply, h₀,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  refine mul_nonneg (mul_self_nonneg _) ?_
  have h₁ := (hΩ.isOuterUnitNormalAt_outerUnitNormal hx).inner_sub_nonpos hc
    (frontier_subset_closure ht)
  have h₂ := (hΩ.isOuterUnitNormalAt_outerUnitNormal ht).inner_sub_nonpos hc
    (frontier_subset_closure hx)
  rw [← neg_sub, inner_neg_right, neg_nonpos] at h₂
  rw [real_inner_comm, inner_sub_left]
  exact sub_nonneg.mpr (h₁.trans h₂)

end IsC2Domain

/-- The sum of principal curvatures is nonnegative on the boundary of a convex `C²` domain. -/
theorem IsC2Domain.sumPrincipalCurvatures_nonneg [FiniteDimensional ℝ E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) (hc : Convex ℝ Ω)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) : 0 ≤ Ω.sumPrincipalCurvatures x := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  rw [sumPrincipalCurvatures_eq_sum_inner Ω x b]
  exact Finset.sum_nonneg fun i _ ↦ hΩ.inner_fderivWithin_outerUnitNormal_nonneg hc hx
    (mem_orthogonal_singleton_iff_inner_right.mp (b i).property)

end Set
