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
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tangential Cauchy–Riemann linearization

In a holomorphic source coordinate, the half-normalized linearization on an
infinitesimal reparametrization is the differential applied to the conjugate
Wirtinger derivative of the source field. The identity and the commutation
with the complex structures hold at critical points as well. Continuity of the linearization
extends the commutation to continuously differentiable fields tangent on the punctured
neighbourhood.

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

local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The normalized linearization is complex-linear on tangent directions across an isolated
branch point. The direction need only lie in the differential range on the punctured
neighbourhood. -/
theorem normalizedCauchyRiemannLinearization_commutes_on_tangent
    {Ω : Opens ℂ} {W : Set V} {u ξ : ℂ → V} {J : V → V →L[ℝ] V}
    {x : ℂ} (hx : x ∈ Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hW : IsOpen W) (huW : MapsTo u Ω W)
    (hJ : ContDiffOn ℝ 1 J W) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hhol : ∀ z ∈ Ω, cauchyRiemannOperator j J u z = 0)
    (ht : ∀ z ∈ Ω, z ≠ x → Function.Injective (fderiv ℝ u z) ∧
      ξ z ∈ (fderiv ℝ u z).toLinearMap.range) (v : ℂ) :
    normalizedCauchyRiemannLinearization j J u (fun z ↦ J (u z) (ξ z)) x v =
      J (u x) (normalizedCauchyRiemannLinearization j J u ξ x v) := by
  let η (z : ℂ) := J (u z) (ξ z)
  have hη : ContDiffOn ℝ 1 η Ω := (hJ.comp (hu.of_le (by norm_num)) huW).clm_apply hξ
  have hNx := Ω.isOpen.mem_nhds hx
  have hJx := hJ.contDiffAt (hW.mem_nhds (huW hx))
  have hu₁ : ContDiffAt ℝ 1 u x := (hu.contDiffAt hNx).of_le (by norm_num)
  have hv : ContinuousAt (fun _ : ℂ ↦ v) x := continuousAt_const
  have hL := (continuousAt_normalizedCauchyRiemannLinearization («j» := j)
    hu₁ (hη.contDiffAt hNx) hJx).clm_apply hv
  have hR := (hJx.continuousAt.comp (hu.contDiffAt hNx).continuousAt).clm_apply
    ((continuousAt_normalizedCauchyRiemannLinearization («j» := j)
      hu₁ (hξ.contDiffAt hNx) hJx).clm_apply hv)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] x)
    hL.continuousWithinAt hR.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin (a := x) (s := ({x} : Set ℂ)ᶜ),
    mem_nhdsWithin_of_mem_nhds hNx] with z hzx hz
  have hz' : z ≠ x := hzx
  have hzN := Ω.isOpen.mem_nhds hz
  have hhol' : ∀ᶠ y in 𝓝 z, cauchyRiemannOperator j J u y = 0 := by
    filter_upwards [hzN] with y hy using hhol y hy
  have hr : ∀ᶠ y in 𝓝 z, ξ y ∈ (fderiv ℝ u y).toLinearMap.range := by
    filter_upwards [hzN, isOpen_ne.mem_nhds hz'] with y hy hy' using (ht y hy hy').2
  have huz := hu.contDiffAt hzN
  have hd := (huz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨a, ha, hEq⟩ := hd.exists_differentiableAt_eventually_eq_apply
    (.of_injective_of_finiteDimensional_domain (ht z hz hz').1)
    ((hξ.contDiffAt hzN).differentiableAt one_ne_zero) hr
  have hηEq : η =ᶠ[𝓝 z] fun y ↦ J (u y) (fderiv ℝ u y (a y)) :=
    hEq.mono fun y h ↦ congrArg (J (u y)) h
  have hEq' : ξ =ᶠ[𝓝 z] fun y ↦ fderiv ℝ u y (a y) := hEq
  rw [hηEq.normalizedCauchyRiemannLinearization_eq, hEq'.normalizedCauchyRiemannLinearization_eq]
  exact normalizedCauchyRiemannLinearization_fderiv_apply_complex huz ha
    ((hJ.contDiffAt (hW.mem_nhds (huW hz))).differentiableAt one_ne_zero) hhol' v

end TauCeti
