/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Linearization
import TauCeti.Analysis.Calculus.LeftInverseAlong
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.LeadingFactor

/-!
# Tangential Cauchy–Riemann linearization

In a holomorphic source coordinate, the half-normalized linearization on an
infinitesimal reparametrization is the differential applied to the conjugate
Wirtinger derivative of the source field. The identity and the commutation
with the complex structures hold at critical points as well. At a point with injective
differential, the commutation holds on every differentiable field tangent near the point.
By continuity of the linearization, it extends across an isolated branch point, a point where
the map is immersed on a punctured neighbourhood, for continuously differentiable fields tangent
on that punctured neighbourhood.

The linearization also keeps tangent directions tangent across a critical point. At a point with
injective differential this is
`TauCeti.cauchyRiemannLinearization_apply_mem_range_of_eventually_mem_range`.
At a critical point of order `k`, where the derivative factors as `du_z = F z ∘ (z - x) ^ k` with
`F x` injective, a field lying in the range of `F` off the critical point has its normalized
linearization valued in the range of the leading value `F x`
(`TauCeti.normalizedCauchyRiemannLinearization_range_le_of_fderiv_eq`): the ranges are lines that
vary continuously across the critical point, and the linearization is continuous there.

See Wendl, *Automatic transversality and orbifolds of punctured holomorphic
curves in dimension four*, Lemma 3.8, for the unhalved convention.
-/

public noncomputable section

open ContinuousLinearMap Filter Set TopologicalSpace
open scoped ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linearizing on the direction `du · a` gives `du` applied to the conjugate Wirtinger
derivative of `a` in a holomorphic source coordinate. The differential is allowed to vanish. -/
theorem normalizedCauchyRiemannLinearization_fderiv_apply
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ} {a : ℂ → ℂ}
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (v : ℂ) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
      (fun y ↦ fderiv ℝ u y (a y)) x v =
      fderiv ℝ u x (conjWirtingerDeriv a x v) := by
  have h_intertwine := fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol.self_of_nhds
  rw [normalizedCauchyRiemannLinearization_apply,
    cauchyRiemannLinearization_fderiv_apply _ _ _ _ _ _ hu ha hJ hhol, ← h_intertwine,
    ← map_smul, conjWirtingerDeriv_apply]
  apply congrArg (fderiv ℝ u x)
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.coe_smul]
  simp only [map_sub, lsmul_apply, ← mul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add]
  rw [add_comm]

/-- The normalized linearization commutes with the complex structures on a
direction of the form `du · a`, including when `du` vanishes at the point. -/
theorem normalizedCauchyRiemannLinearization_fderiv_apply_complex
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ} {a : ℂ → ℂ}
    (hu : ContDiffAt ℝ 2 u x) (ha : DifferentiableAt ℝ a x)
    (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (v : ℂ) :
    normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
        (fun y ↦ J (u y) (fderiv ℝ u y (a y))) x v =
      J (u x) (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
        (fun y ↦ fderiv ℝ u y (a y)) x v) := by
  have h_eq : (fun y ↦ J (u y) (fderiv ℝ u y (a y))) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ u y ((Complex.I • a) y)) := by
    filter_upwards [hhol] with y hy
    exact (fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hy (a y)).symm
  have h_Ia : DifferentiableAt ℝ (Complex.I • a) x :=
    (lsmul ℝ ℂ Complex.I).differentiableAt.comp x ha
  rw [h_eq.normalizedCauchyRiemannLinearization_eq,
    normalizedCauchyRiemannLinearization_fderiv_apply hu h_Ia hJ hhol,
    normalizedCauchyRiemannLinearization_fderiv_apply hu ha hJ hhol,
    conjWirtingerDeriv_const_smul, smul_apply]
  exact fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero hhol.self_of_nhds _

/-- Given the commutator formula for a zeroth-order complex-antilinear term,
that term annihilates the image of the differential. Testing the commutator
on a constant source vector field suffices. -/
theorem zeroOrder_eq_zero_on_fderiv_of_normalizedCauchyRiemannLinearization
    {J : V → V →L[ℝ] V} {u : ℂ → V} {x : ℂ}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J (u x))
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator (lsmul ℝ ℂ Complex.I) J u y = 0)
    (hJ_sq : ∀ w, J (u x) (J (u x) w) = -w)
    (A : V → ℂ → V)
    (hA : ∀ ξ : ℂ → V, DifferentiableAt ℝ ξ x → ∀ v : ℂ,
      normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u
          (fun y ↦ J (u y) (ξ y)) x v -
        J (u x) (normalizedCauchyRiemannLinearization (lsmul ℝ ℂ Complex.I) J u ξ x v) =
          (-2 : ℝ) • J (u x) (A (ξ x) v))
    (a v : ℂ) : A (fderiv ℝ u x a) v = 0 := by
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_test := hA (fun y ↦ fderiv ℝ u y a) (hdu.clm_apply (differentiableAt_const a)) v
  rw [normalizedCauchyRiemannLinearization_fderiv_apply_complex (a := fun _ ↦ a)
    hu (differentiableAt_const a) hJ hhol v, sub_self] at h_test
  have h_apply := congrArg (J (u x)) h_test
  rw [map_zero, map_smul, hJ_sq, smul_neg, ← neg_smul, neg_neg] at h_apply
  exact (smul_eq_zero.mp h_apply.symm).resolve_left (by norm_num)

local notation "j₀" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- At a point with injective differential, the normalized linearization commutes with the
complex structures on a direction that lies in the differential range near the point. -/
theorem normalizedCauchyRiemannLinearization_commutes_of_injective
    {J : V → V →L[ℝ] V} {u ξ : ℂ → V} {x : ℂ}
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J (u x)) (hξ : DifferentiableAt ℝ ξ x)
    (hinj : Function.Injective (fderiv ℝ u x))
    (hr : ∀ᶠ y in 𝓝 x, ξ y ∈ (fderiv ℝ u y).toLinearMap.range)
    (hhol : ∀ᶠ y in 𝓝 x, cauchyRiemannOperator j₀ J u y = 0) (v : ℂ) :
    normalizedCauchyRiemannLinearization j₀ J u (fun y ↦ J (u y) (ξ y)) x v =
      J (u x) (normalizedCauchyRiemannLinearization j₀ J u ξ x v) := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨a, ha, hEq⟩ := hd.exists_differentiableAt_eventually_eq_apply
    (.of_injective_of_finiteDimensional_domain hinj) hξ hr
  have hηEq : (fun y ↦ J (u y) (ξ y)) =ᶠ[𝓝 x] fun y ↦ J (u y) (fderiv ℝ u y (a y)) :=
    hEq.mono fun y h ↦ congrArg (J (u y)) h
  have hEq' : ξ =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y (a y) := hEq
  rw [hηEq.normalizedCauchyRiemannLinearization_eq, hEq'.normalizedCauchyRiemannLinearization_eq]
  exact normalizedCauchyRiemannLinearization_fderiv_apply_complex hu ha hJ hhol v

/-- The normalized linearization is complex-linear on tangent directions across an isolated
branch point. The direction need only lie in the differential range on the punctured
neighbourhood. -/
theorem normalizedCauchyRiemannLinearization_commutes_on_tangent
    {Ω : Opens ℂ} {u ξ : ℂ → V} {J : V → V →L[ℝ] V}
    {x : ℂ} (hx : x ∈ Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (u z)) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j₀ J u z = 0)
    (ht : ∀ z ∈ Ω, z ≠ x → Function.Injective (fderiv ℝ u z) ∧
      ξ z ∈ (fderiv ℝ u z).toLinearMap.range) (v : ℂ) :
    normalizedCauchyRiemannLinearization j₀ J u (fun z ↦ J (u z) (ξ z)) x v =
      J (u x) (normalizedCauchyRiemannLinearization j₀ J u ξ x v) := by
  have hNx := Ω.isOpen.mem_nhds hx
  have hu₁ : ContDiffAt ℝ 1 u x := (hu.contDiffAt hNx).of_le (by norm_num)
  have hξx := hξ.contDiffAt hNx
  have hη : ContDiffAt ℝ 1 (fun z ↦ J (u z) (ξ z)) x := ((hJ x hx).comp x hu₁).clm_apply hξx
  have hv : ContinuousAt (fun _ : ℂ ↦ v) x := continuousAt_const
  have hL := (hu₁.continuousAt_normalizedCauchyRiemannLinearization (j := j₀) hη
    (hJ x hx)).clm_apply hv
  have hR := ((hJ x hx).continuousAt.comp hu₁.continuousAt).clm_apply
    ((hu₁.continuousAt_normalizedCauchyRiemannLinearization (j := j₀) hξx (hJ x hx)).clm_apply hv)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] x)
    hL.continuousWithinAt hR.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin (a := x) (s := ({x} : Set ℂ)ᶜ),
    mem_nhdsWithin_of_mem_nhds hNx] with z hzx hz
  have hz' : z ≠ x := hzx
  have hzN := Ω.isOpen.mem_nhds hz
  refine normalizedCauchyRiemannLinearization_commutes_of_injective (hu.contDiffAt hzN)
    ((hJ z hz).differentiableAt one_ne_zero) ((hξ.contDiffAt hzN).differentiableAt one_ne_zero)
    (ht z hz hz').1 ?_ ?_ v
  · filter_upwards [hzN, isOpen_ne.mem_nhds hz'] with y hy hy' using (ht y hy hy').2
  · filter_upwards [hzN] with y hy using hhol y hy

/-- **The linearization keeps tangent directions tangent at a critical point.** Let the derivative
of `u` factor as `du_z = F z ∘ (z - x) ^ k` on an open set about `x`, with `F` continuous at `x`
and `F x` injective. Then the normalized linearization at `x` of a `C¹` direction lying in the range
of `F` off `x` takes values in the range of the leading value `F x`. -/
theorem normalizedCauchyRiemannLinearization_range_le_of_fderiv_eq [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {u ξ : ℂ → V} {J : V → V →L[ℝ] V} {F : ℂ → ℂ →L[ℝ] V} {k : ℕ} {x : ℂ}
    (hx : x ∈ Ω) (hu : ContDiffOn ℝ 2 u Ω) (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (u z))
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j₀ J u z = 0)
    (hF : ContinuousAt F x) (hinj : Function.Injective (F x))
    (hfac : ∀ z ∈ Ω, fderiv ℝ u z = F z ∘L lsmul ℝ ℂ ((z - x) ^ k))
    (ht : ∀ z ∈ Ω, z ≠ x → ξ z ∈ (F z).toLinearMap.range) :
    (normalizedCauchyRiemannLinearization j₀ J u ξ x).toLinearMap.range ≤
      (F x).toLinearMap.range := by
  have hNx := Ω.isOpen.mem_nhds hx
  have hu₁ : ContDiffAt ℝ 1 u x := (hu.contDiffAt hNx).of_le (by norm_num)
  have hD := hu₁.continuousAt_normalizedCauchyRiemannLinearization (j := j₀) (hξ.contDiffAt hNx)
    (hJ x hx)
  have hFx : (F x).HasLeftInverse := .of_injective_of_finiteDimensional_domain hinj
  obtain ⟨L, -, hL⟩ := hF.exists_continuousAt_leftInverse hFx
  -- Off `x` the derivative has the range of `F`.
  have hrange (y : ℂ) (hy : y ∈ Ω) (hyx : y ≠ x) :
      (fderiv ℝ u y).toLinearMap.range = (F y).toLinearMap.range := by
    rw [hfac y hy]
    exact range_comp_lsmul _ (pow_ne_zero _ (sub_ne_zero.2 hyx))
  refine hD.continuousWithinAt.clm_range_le_of_eventually_range_le (s := {x}ᶜ)
    hF.continuousWithinAt hFx ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hL.and hNx)] with z hzx hz
  have hzx' : z ≠ x := hzx
  have hzN := Ω.isOpen.mem_nhds hz.2
  -- At `z ≠ x` the derivative is `F z` after multiplication by `(z - x) ^ k ≠ 0`, so injective.
  have hinjz : Function.Injective (fderiv ℝ u z) := by
    rw [hfac z hz.2, ContinuousLinearMap.coe_comp]
    exact hz.1.injective.comp (smul_right_injective ℂ (pow_ne_zero _ (sub_ne_zero.2 hzx')))
  -- At `z` the unnormalized linearization is tangent, and the target structure preserves the
  -- range of the derivative because `u` is pseudoholomorphic at `z`.
  rw [← hrange z hz.2 hzx']
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := cauchyRiemannLinearization_apply_mem_range_of_eventually_mem_range
    (fun _ ↦ j₀) J v (hu.contDiffAt hzN) hinjz ((hξ.contDiffAt hzN).differentiableAt one_ne_zero)
    (differentiableAt_const _) ((hJ z hz.2).differentiableAt one_ne_zero)
    (by filter_upwards [hzN] with y hy using hhol y hy)
    (by
      filter_upwards [hzN, isOpen_ne.mem_nhds hzx'] with y hy hyx
      rw [hrange y hy hyx]
      exact ht y hy hyx)
  rw [ContinuousLinearMap.coe_coe, normalizedCauchyRiemannLinearization_apply, ← hw,
    ContinuousLinearMap.coe_coe, ← fderiv_apply_eq_of_cauchyRiemannOperator_eq_zero (hhol z hz.2),
    ← map_smul]
  exact LinearMap.mem_range_self _ _

end TauCeti
