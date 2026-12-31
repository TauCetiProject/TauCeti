/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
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

/-- A supporting half-space at a smooth boundary point of a convex domain. -/
theorem inner_outerUnitNormal_sub_nonpos (hΩ : Ω.IsC2Domain) (hc : Convex ℝ Ω)
    (hx : x ∈ frontier Ω) {y : WithLp 2 (ℝ × E)} (hy : y ∈ closure Ω) :
    ⟪Ω.outerUnitNormal x, y - x⟫_ℝ ≤ 0 := by
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hc hΩ.isOpen
    (hΩ.isOpen.frontier_eq ▸ hx : x ∈ closure Ω \ Ω).2
  have hle : ∀ z ∈ closure Ω, L z ≤ L x :=
    fun _ hz ↦ closure_minimal (fun z hz ↦ (hL z hz).le)
      (isClosed_le L.continuous continuous_const) hz
  -- The separator is positive on the outer normal and annihilates every tangent vector.
  have hpos : 0 < L (Ω.outerUnitNormal x) := by
    obtain ⟨t, ht, ht'⟩ := ((hΩ.isOuterUnitNormalAt_outerUnitNormal hx).eventually_sub_smul_mem.and
      self_mem_nhdsWithin).exists
    have h := hL _ ht
    rw [map_sub, map_smul, smul_eq_mul, sub_lt_self_iff] at h
    exact pos_of_mul_pos_right h (le_of_lt ht')
  let a := ⟪Ω.outerUnitNormal x, y - x⟫_ℝ
  have ht : ⟪Ω.outerUnitNormal x, y - x - a • Ω.outerUnitNormal x⟫_ℝ = 0 := by
    rw [inner_eq_zero_symm]
    simpa [a, hΩ.norm_outerUnitNormal hx] using
      inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℝ) (y - x) (Ω.outerUnitNormal x)
  obtain ⟨c, h₀, hdc, hcF⟩ := hΩ.exists_hasDerivAt_eventually_mem_frontier hx ht
  have hm : IsLocalMax (L ∘ c) 0 := by
    filter_upwards [hcF] with t ht
    simpa only [Function.comp_apply, h₀] using hle _ (frontier_subset_closure ht)
  have he := hm.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt 0 hdc)
  rw [map_sub, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  exact nonpos_of_mul_nonpos_left (he ▸ sub_nonpos.mpr (hle _ hy) : a * L _ ≤ 0) hpos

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
  have h₁ := hΩ.inner_outerUnitNormal_sub_nonpos hc hx (frontier_subset_closure ht)
  have h₂ := hΩ.inner_outerUnitNormal_sub_nonpos hc ht (frontier_subset_closure hx)
  rw [← neg_sub, inner_neg_right, neg_nonpos] at h₂
  rw [real_inner_comm, inner_sub_left]
  exact sub_nonneg.mpr (h₁.trans h₂)

end IsC2Domain

section Curvature

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum of the principal curvatures with respect to the outer unit normal. This is the
trace of the tangential derivative of the normal, without division by the boundary dimension.
It is intended for use at points of a `C²` boundary in finite dimensions. -/
noncomputable def sumPrincipalCurvatures (Ω : Set F) (x : F) : ℝ :=
  let T := (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  LinearMap.trace ℝ T ((T.orthogonalProjectionOnto : F →ₗ[ℝ] T) ∘ₗ
    (fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x : F →ₗ[ℝ] F) ∘ₗ T.subtype)

/-- The sum of principal curvatures as a trace on the tangent hyperplane. -/
theorem sumPrincipalCurvatures_def (Ω : Set F) (x : F) :
    Ω.sumPrincipalCurvatures x =
      let T := (ℝ ∙ Ω.outerUnitNormal x)ᗮ
      LinearMap.trace ℝ T ((T.orthogonalProjectionOnto : F →ₗ[ℝ] T) ∘ₗ
        (fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x : F →ₗ[ℝ] F) ∘ₗ T.subtype) := (rfl)

/-- In any orthonormal tangent frame, the sum of the principal curvatures is the sum of
the diagonal entries of the second fundamental form. -/
theorem sumPrincipalCurvatures_eq_sum_inner (Ω : Set F) (x : F) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ) :
    Ω.sumPrincipalCurvatures x =
      ∑ i, ⟪(b i : F), fderivWithin ℝ Ω.outerUnitNormal (frontier Ω) x (b i)⟫_ℝ := by
  rw [sumPrincipalCurvatures_def]
  exact LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner _ _ b

end Curvature

/-- The sum of principal curvatures is nonnegative on the boundary of a convex `C²` domain. -/
theorem IsC2Domain.sumPrincipalCurvatures_nonneg [FiniteDimensional ℝ E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : Ω.IsC2Domain) (hc : Convex ℝ Ω)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier Ω) : 0 ≤ Ω.sumPrincipalCurvatures x := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ Ω.outerUnitNormal x)ᗮ
  rw [sumPrincipalCurvatures_eq_sum_inner Ω x b]
  exact Finset.sum_nonneg fun i _ ↦ hΩ.inner_fderivWithin_outerUnitNormal_nonneg hc hx
    (mem_orthogonal_singleton_iff_inner_right.mp (b i).property)

end Set
