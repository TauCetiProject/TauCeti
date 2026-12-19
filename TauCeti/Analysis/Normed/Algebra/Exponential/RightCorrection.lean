/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Transverse corrections in exponential coordinates

Let `B` map a Banach space into a Banach algebra over a real or complex
scalar field. If `P` is a continuous linear left inverse of `B`, then near
`(0, 1)` there is a local solution
`θ(u, a)` of `P (exp (B u) * a * exp (B (-θ(u, a))) - 1) = 0`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Set Filter Topology Metric NormedSpace
open scoped NNReal

namespace TauCeti

variable {𝕂 R E : Type*} [RCLike 𝕂] [NormedRing R] [NormedAlgebra 𝕂 R]
  [CompleteSpace R] [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {B : E →L[𝕂] R} {P : R →L[𝕂] E}
  (hl : Function.LeftInverse P B)

omit [CompleteSpace E] in
include hl in
private theorem adjustment_derivative :
    ∃ D : ((E × R) × E) →L[𝕂] E,
      HasStrictFDerivAt (fun p : (E × R) × E ↦
        P (1 - exp (B p.1.1) * p.1.2 * exp (B (-p.2)))) D ((0, 1), 0) ∧
      D ∘L .inr 𝕂 (E × R) E = ContinuousLinearMap.id 𝕂 E ∧
      ∀ u, D ((u, 0), 0) = -u := by
  let A : ((E × R) × E) →L[𝕂] R := B ∘L .fst 𝕂 E R ∘L .fst 𝕂 (E × R) E
  let C : ((E × R) × E) →L[𝕂] R := .snd 𝕂 E R ∘L .fst 𝕂 (E × R) E
  let Z : ((E × R) × E) →L[𝕂] R := B ∘L (-ContinuousLinearMap.snd 𝕂 (E × R) E)
  let z : (E × R) × E := ((0, 1), 0)
  have hAz : A z = 0 := by simp [A, z]
  have hZz : Z z = 0 := by simp [Z, z]
  have hA : HasStrictFDerivAt exp (1 : R →L[𝕂] R) (A z) := by
    rw [hAz]
    exact hasStrictFDerivAt_exp_zero
  have hZ : HasStrictFDerivAt exp (1 : R →L[𝕂] R) (Z z) := by
    rw [hZz]
    exact hasStrictFDerivAt_exp_zero
  have h := (((hA.comp z A.hasStrictFDerivAt).mul' C.hasStrictFDerivAt).mul'
    (hZ.comp z Z.hasStrictFDerivAt)).const_sub 1
  refine ⟨_, P.hasStrictFDerivAt.comp z h, ?_, ?_⟩
  · ext u
    simp [A, C, Z, z, hl u]
  intro u
  simp [A, C, Z, z, hl u]

include hl in
/-- The transverse equation has a local solution whose derivative
in the left parameter is the identity. -/
theorem exists_differentiable_right_correction :
    ∃ (θ : E × R → E) (D : (E × R) →L[𝕂] E),
      HasStrictFDerivAt θ D (0, 1) ∧ (∀ u, D (u, 0) = u) ∧
      (∀ᶠ u in 𝓝 0, θ (u, 1) = u) ∧
      ∀ᶠ p in 𝓝 (0, 1), P (exp (B p.1) * p.2 * exp (B (-θ p)) - 1) = 0 := by
  obtain ⟨D, hD, hr, hD'⟩ := adjustment_derivative hl
  have hi : (D ∘L .inr 𝕂 (E × R) E).IsInvertible := by
    rw [hr]
    exact ⟨ContinuousLinearEquiv.refl 𝕂 E, rfl⟩
  refine ⟨_, _, hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hi, ?_, ?_, ?_⟩
  · intro u
    rw [hr, ContinuousLinearMap.inverse_id]
    simp [hD']
  · have ht : Tendsto (fun u : E ↦ ((u, (1 : R)), u)) (𝓝 0) (𝓝 ((0, 1), 0)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi)]
      with u hu
    apply hu.mp
    have he := exp_add_of_commute_of_mem_ball (𝕂 := 𝕂) ((Commute.refl (B u)).neg_right)
      ((expSeries_radius_eq_top 𝕂 R).symm ▸ edist_lt_top _ _)
      ((expSeries_radius_eq_top 𝕂 R).symm ▸ edist_lt_top _ _)
    simp [← he]
  filter_upwards [hD.eventually_apply_implicitFunctionOfProdDomain hi] with p hp
  have hzero : P (1 - exp (B 0) * 1 * exp (B (-0))) = 0 := by simp
  have he : P (1 - exp (B p.1) * p.2 *
      exp (B (-hD.implicitFunctionOfProdDomain hi p))) = 0 := hp.trans hzero
  rw [map_sub, sub_eq_zero] at he
  rw [map_sub, sub_eq_zero]
  exact he.symm

include hl in
/-- On a fixed ball one can choose the right correction so that the
inverse parameter change has Lipschitz constant two. -/
theorem exists_right_correction :
    ∃ (θ : E × R → E) (r : ℝ), 0 < r ∧
      (∀ u ∈ closedBall (0 : E) r, θ (u, 1) = u ∧ ContinuousAt θ (u, 1)) ∧
      ∀ᶠ a in 𝓝 (1 : R),
        (∀ u ∈ closedBall (0 : E) r, θ (u, a) ∈ closedBall (0 : E) 1 ∧
          P (exp (B u) * a * exp (B (-θ (u, a))) - 1) = 0) ∧
        ∀ u ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
          ‖u - w‖ ≤ 2 * ‖θ (u, a) - θ (w, a)‖ := by
  obtain ⟨θ, D, hd, hD, he, hp⟩ := exists_differentiable_right_correction hl
  obtain ⟨S, hs, hlip⟩ := hd.approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by positivity))
  have ht := hd.continuousAt.tendsto
  rw [he.self_of_nhds] at ht
  have hh : ∀ᶠ p in 𝓝 (0, (1 : R)), p ∈ interior S ∧ θ p ∈ closedBall 0 1 ∧
      P (exp (B p.1) * p.2 * exp (B (-θ p)) - 1) = 0 :=
    (eventually_mem_set.mpr (interior_mem_nhds.mpr hs)).and
      ((ht.eventually (closedBall_mem_nhds _ one_pos)).and hp)
  obtain ⟨V, hv, W, hw, h⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨r, hr, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hv he)
  have hmem {u : E} {a : R} (hu : u ∈ closedBall (0 : E) r) (ha : a ∈ W) :
      (u, a) ∈ V ×ˢ W := ⟨(hV hu).1, ha⟩
  refine ⟨θ, r, hr, fun u hu ↦ ⟨(hV hu).2, ?_⟩, ?_⟩
  · exact hlip.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp
      (h (hmem hu (mem_of_mem_nhds hw))).1)
  filter_upwards [hw] with a ha
  refine ⟨fun u hu ↦ (h (hmem hu ha)).2, ?_⟩
  intro u hu w hw'
  have hs' (z) (hz : z ∈ closedBall (0 : E) r) : (z, a) ∈ S :=
    interior_subset (h (hmem hz ha)).1
  have hb := hlip _ (hs' u hu) _ (hs' w hw')
  rw [Prod.mk_sub_mk, sub_self, hD] at hb
  simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat] at hb
  have he' := norm_sub_le (θ (u, a) - θ (w, a))
    (θ (u, a) - θ (w, a) - (u - w))
  rw [sub_sub_cancel] at he'
  linarith

end TauCeti
