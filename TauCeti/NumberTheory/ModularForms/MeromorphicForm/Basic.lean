/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField.UpperHalfPlane

/-!
# Meromorphic modular forms

For a subgroup `Γ ≤ SL₂(ℤ)` and `k : ℤ`, a **meromorphic modular form** of weight `k` for `Γ` is a
meromorphic function `F` on the upper half-plane with `F (γ z) = (c z + d) ^ k F z` for every
`γ ∈ Γ`, such that for every `g ∈ SL₂(ℤ)` the translate `F ∣[k] g` grows at most exponentially in
`Im τ` as `Im τ → ∞`. Poles are allowed both in the upper half-plane and at the cusps. For `Γ` of
finite index the growth condition says that the poles do not accumulate at a cusp and that no cusp
is an essential singularity. The meromorphic modular forms without poles in the upper half-plane are
the weak forms (`TauCeti.IsWeakForm`).

A meromorphic function on `ℍ` is here a holomorphic map `F : ℍ → ℂ ∪ {∞}`
(`TauCeti.RiemannSurface.MeromorphicFunction`), and the slash action is applied to its finite part,
the function `ℍ → ℂ` which is `F` away from the poles and `0` at them. As `c z + d` has no zeros and
no poles, `F` satisfies the transformation law exactly when its finite part does.

## Main definitions

* `TauCeti.meromorphicForms Γ k`: the complex vector space of meromorphic modular forms of weight
  `k` for `Γ`.
* `TauCeti.IsWeakForm.toMeromorphicFunction`: a weak form as a meromorphic function on `ℍ`.

## Main results

* `TauCeti.finitePart_smul_of_mem_meromorphicForms`: the transformation law at every point.
* `TauCeti.mul_mem_meromorphicForms`: the product of forms of weights `k` and `l` has weight
  `k + l`.
* `TauCeti.eventually_smul_ne_infty_of_mem_meromorphicForms`: a meromorphic modular form has no
  poles near a cusp, except possibly at the cusp.
* `TauCeti.isWeakForm_finitePart_iff_of_mem_meromorphicForms`: a meromorphic modular form is a weak
  form exactly when it has no poles on `ℍ`.
-/

public noncomputable section

open Asymptotics Filter Function OnePoint Topology UpperHalfPlane
open TauCeti.ModularForm TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

variable {Γ Γ' : Subgroup SL(2, ℤ)} {k l : ℤ} {F G : MeromorphicFunction ℍ}

/-! ### The transformation law as an identity of meromorphic functions -/

/-- The factor `c z + d` of `γ ∈ SL₂(ℤ)` as a meromorphic function on `ℍ`. -/
private def denomFunction (γ : SL(2, ℤ)) : MeromorphicFunction ℍ :=
  ofMeromorphic (h := fun z ↦ denom γ z) fun _ ↦
    meromorphicAt_of_eventually_mdifferentiableAt (.of_forall (mdifferentiable_denom _))

private theorem denomFunction_apply (γ : SL(2, ℤ)) (z : ℍ) :
    denomFunction γ z = (denom γ z : ℂ) :=
  ofMeromorphic_apply_of_continuousAt _ (mdifferentiable_denom _).continuous.continuousAt

private theorem denomFunction_zpow_apply (γ : SL(2, ℤ)) (k : ℤ) (z : ℍ) :
    (denomFunction γ ^ k) z = ((denom γ z ^ k : ℂ) : OnePoint ℂ) :=
  zpow_apply_of_eq_coe (denomFunction_apply γ z) (denom_ne_zero _ z) k

private theorem denomFunction_ne_zero (γ : SL(2, ℤ)) : denomFunction γ ≠ 0 := fun h ↦ by
  have := denomFunction_apply γ UpperHalfPlane.I
  rw [h, MeromorphicFunction.coe_zero, OnePoint.coe_eq_coe] at this
  exact denom_ne_zero _ _ this.symm

private theorem finitePart_slash_eq_iff_apply {γ : SL(2, ℤ)} :
    F.finitePart ∣[k] γ = F.finitePart ↔
      ∀ z, F.finitePart (γ • z) = denom γ z ^ k * F.finitePart z := by
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [ModularGroup.denom_apply]
  exact ModularForm.slash_action_eq'_iff k F.finitePart γ z

/-- The finite part of `F` is invariant under the weight-`k` slash action of `γ` exactly when
`F(γ z) = (c z + d)ᵏ F(z)` as meromorphic functions of `z`. -/
private theorem finitePart_slash_eq_iff {γ : SL(2, ℤ)} :
    F.finitePart ∣[k] γ = F.finitePart ↔ precompSL γ F = denomFunction γ ^ k * F := by
  rw [finitePart_slash_eq_iff_apply]
  have hmul {z : ℍ} (hz : F z ≠ ∞) : (denomFunction γ ^ k * F) z =
      ((denom γ z ^ k * F.finitePart z : ℂ) : OnePoint ℂ) :=
    mul_apply_of_eq_coe (denomFunction_zpow_apply γ k z) (coe_finitePart hz).symm
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · refine eq_of_forall_apply_eq (p := fun z ↦ F z ≠ ∞ ∧ precompSL γ F z ≠ ∞)
      (fun z ↦ (F.eventually_ne_infty z).and ((precompSL γ F).eventually_ne_infty z))
      fun z ⟨hz, hγz⟩ ↦ ?_
    rw [precompSL_apply] at hγz ⊢
    rw [hmul hz, ← h, coe_finitePart hγz]
  · by_cases hz : F z = ∞
    · -- `F = (c z + d)⁻ᵏ F(γ z)`, so a pole at `z` is a pole at `γ z`
      have hF : F = denomFunction γ ^ (-k) * precompSL γ F := by
        rw [h, ← mul_assoc, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k (denomFunction_ne_zero γ)),
          one_mul]
      have hγz : F (γ • z) = ∞ := by
        by_contra hγz
        rw [hF, mul_apply_of_eq_coe (denomFunction_zpow_apply γ _ z)
          ((precompSL_apply γ F z).trans (coe_finitePart hγz).symm)] at hz
        exact OnePoint.coe_ne_infty _ hz
      rw [finitePart_of_eq_infty hz, finitePart_of_eq_infty hγz, mul_zero]
    · exact finitePart_of_eq_coe (by rw [← precompSL_apply, h, hmul hz])

/-! ### Growth at the cusps -/

private theorem finitePart_slash_apply (g : SL(2, ℤ)) (z : ℍ) :
    (F.finitePart ∣[k] g) z = F.finitePart (g • z) * denom g z ^ (-k) :=
  ModularForm.SL_slash_apply _ _ _

/-- If `F ∣[k] g` grows at most exponentially at `i∞`, then `F` has no poles at `g • z` for `z`
sufficiently high in the upper half-plane. -/
theorem eventually_smul_ne_infty_of_isBigO_exp {g : SL(2, ℤ)} {C : ℝ}
    (h : (F.finitePart ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    ∀ᶠ z in atImInfty, F (g • z) ≠ ∞ := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hc
  refine (atImInfty_mem _).2 ⟨A + 1, fun z hz ↦ ?_⟩
  -- near `z` the finite part of `F (g z)` is bounded by a continuous function
  let B (w : ℍ) : ℝ := c * ‖Real.exp (C * w.im)‖ * ‖(denom g w : ℂ) ^ k‖
  have hB : Continuous B := by
    have := (mdifferentiable_denom_zpow g k).continuous
    fun_prop
  have hb : ∀ᶠ w in 𝓝[≠] z, ‖(precompSL g F).finitePart w‖ ≤ B z + 1 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hB.continuousAt.eventually_lt_const (lt_add_one (B z)),
      UpperHalfPlane.continuous_im.continuousAt.eventually_const_lt
        (show A < z.im by linarith)] with w hw hAw
    refine le_trans ?_ hw.le
    have hgw : (precompSL g F).finitePart w = F.finitePart (g • w) := by
      rw [finitePart_def, finitePart_def, precompSL_apply]
    have := hA w hAw.le
    simp only [Set.mem_ofPred_eq, finitePart_slash_apply, norm_mul, zpow_neg, norm_inv] at this
    rwa [← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 (zpow_ne_zero k (denom_ne_zero _ w))),
      ← hgw] at this
  rw [Set.mem_ofPred_eq, ← precompSL_apply]
  exact apply_ne_infty_of_eventually_norm_finitePart_le hb

/-! ### The space of meromorphic modular forms -/

variable (Γ k) in
/-- The complex vector space of **meromorphic modular forms** of weight `k` for `Γ ≤ SL₂(ℤ)`: the
meromorphic functions `F` on the upper half-plane which are invariant under the weight-`k` slash
action of `Γ` and for which every translate `F ∣[k] g`, `g ∈ SL₂(ℤ)`, grows at most exponentially
at `i∞`. -/
def meromorphicForms : Submodule ℂ (MeromorphicFunction ℍ) where
  carrier := {F | (∀ γ ∈ Γ, F.finitePart ∣[k] γ = F.finitePart) ∧
    ∀ g : SL(2, ℤ), ∃ C : ℝ, (F.finitePart ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, finitePart_zero]
    exact ⟨(isWeakForm_zero (Γ := Γ)).slash_eq, (isWeakForm_zero (Γ := Γ)).exists_isBigO_exp⟩
  add_mem' {F G} hF hG := by
    refine ⟨fun γ hγ ↦ ?_, fun g ↦ ?_⟩
    · rw [finitePart_slash_eq_iff, map_add, finitePart_slash_eq_iff.1 (hF.1 γ hγ),
        finitePart_slash_eq_iff.1 (hG.1 γ hγ), mul_add]
    · obtain ⟨C, hC⟩ := hF.2 g
      obtain ⟨D, hD⟩ := hG.2 g
      refine ⟨max C D, ((UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C D) hC).add
        (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C D) hD)).congr' ?_ .rfl⟩
      filter_upwards [eventually_smul_ne_infty_of_isBigO_exp hC,
        eventually_smul_ne_infty_of_isBigO_exp hD] with z hz hz'
      simp only [finitePart_slash_apply, finitePart_of_eq_coe (add_apply hz hz'), add_mul]
  smul_mem' c F hF := by
    refine ⟨fun γ hγ ↦ ?_, fun g ↦ ?_⟩
    · rw [finitePart_slash_eq_iff, Algebra.smul_def, map_mul,
        finitePart_slash_eq_iff.1 (hF.1 γ hγ), mul_left_comm]
      congr 2
      exact MeromorphicFunction.ext fun z ↦ by simp
    · obtain ⟨C, hC⟩ := hF.2 g
      refine ⟨C, (hC.const_mul_left c).congr' ?_ .rfl⟩
      filter_upwards [eventually_smul_ne_infty_of_isBigO_exp hC] with z hz
      rw [Algebra.smul_def, finitePart_slash_apply, finitePart_slash_apply, finitePart_of_eq_coe
        (mul_apply_of_eq_coe (congrFun (coe_algebraMap c) _) (coe_finitePart hz).symm), mul_assoc]

/-- Membership in `meromorphicForms Γ k`: invariance of the finite part under the weight-`k` slash
action of `Γ`, and exponential growth of all its translates. -/
theorem mem_meromorphicForms_iff :
    F ∈ meromorphicForms Γ k ↔ (∀ γ ∈ Γ, F.finitePart ∣[k] γ = F.finitePart) ∧
      ∀ g : SL(2, ℤ), ∃ C : ℝ,
        (F.finitePart ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) :=
  .rfl

/-- The finite part of a meromorphic modular form of weight `k` for `Γ` satisfies
`F (γ z) = (c z + d) ^ k F z` for `γ ∈ Γ`, also at the poles of `F`, where both sides are `0`. -/
theorem finitePart_smul_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (z : ℍ) : F.finitePart (γ • z) = denom γ z ^ k * F.finitePart z :=
  finitePart_slash_eq_iff_apply.1 (hF.1 γ hγ) z

/-- A meromorphic modular form for `Γ` is one for every subgroup of `Γ`. -/
theorem meromorphicForms_anti (h : Γ' ≤ Γ) : meromorphicForms Γ k ≤ meromorphicForms Γ' k :=
  fun _ hF ↦ ⟨fun γ hγ ↦ hF.1 γ (h hγ), hF.2⟩

/-- A meromorphic modular form has no poles at `g • z` for `z` sufficiently high in the upper
half-plane. -/
theorem eventually_smul_ne_infty_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k)
    (g : SL(2, ℤ)) : ∀ᶠ z in atImInfty, F (g • z) ≠ ∞ :=
  (hF.2 g).elim fun _ ↦ eventually_smul_ne_infty_of_isBigO_exp

/-- The product of meromorphic modular forms of weights `k` and `l` is one of weight `k + l`. -/
theorem mul_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) (hG : G ∈ meromorphicForms Γ l) :
    F * G ∈ meromorphicForms Γ (k + l) := by
  refine ⟨fun γ hγ ↦ ?_, fun g ↦ ?_⟩
  · rw [finitePart_slash_eq_iff, map_mul, finitePart_slash_eq_iff.1 (hF.1 γ hγ),
      finitePart_slash_eq_iff.1 (hG.1 γ hγ), zpow_add₀ (denomFunction_ne_zero γ), mul_mul_mul_comm]
  · obtain ⟨C, hC⟩ := hF.2 g
    obtain ⟨D, hD⟩ := hG.2 g
    refine ⟨C + D, (hC.mul hD).congr' ?_ (.of_forall fun z ↦ by simp [add_mul, Real.exp_add])⟩
    filter_upwards [eventually_smul_ne_infty_of_isBigO_exp hC,
      eventually_smul_ne_infty_of_isBigO_exp hD] with z hz hz'
    simp only [finitePart_slash_apply, finitePart_of_eq_coe (mul_apply hz hz'), neg_add,
      zpow_add₀ (denom_ne_zero (g : GL (Fin 2) ℝ) z)]
    ring

/-! ### Weak forms -/

/-- A weak form, regarded as a meromorphic function on the upper half-plane. -/
def IsWeakForm.toMeromorphicFunction {u : ℍ → ℂ} (hu : IsWeakForm Γ k u) : MeromorphicFunction ℍ :=
  ofMeromorphic (h := u) fun _ ↦
    meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hu.mdifferentiable)

variable {u : ℍ → ℂ}

/-- A weak form has the same values as a meromorphic function. -/
@[simp]
theorem IsWeakForm.toMeromorphicFunction_apply (hu : IsWeakForm Γ k u) (z : ℍ) :
    hu.toMeromorphicFunction z = (u z : OnePoint ℂ) :=
  ofMeromorphic_apply_of_continuousAt _ hu.mdifferentiable.continuous.continuousAt

/-- The finite part of a weak form, regarded as a meromorphic function, is the weak form. -/
@[simp]
theorem IsWeakForm.finitePart_toMeromorphicFunction (hu : IsWeakForm Γ k u) :
    hu.toMeromorphicFunction.finitePart = u :=
  funext fun z ↦ finitePart_of_eq_coe (hu.toMeromorphicFunction_apply z)

/-- A weak form, regarded as a meromorphic function, has order `0` at `z` exactly when it does not
vanish at `z`. -/
@[simp]
theorem IsWeakForm.order_toMeromorphicFunction_eq_zero_iff (hu : IsWeakForm Γ k u) {z : ℍ} :
    order z hu.toMeromorphicFunction = 0 ↔ u z ≠ 0 := by
  simp [order_eq_zero_iff]

/-- The meromorphic functions attached to `u⁻¹` and `u` are inverse to each other, for a weak form
`u` without zeros on `ℍ`. -/
theorem IsWeakForm.toMeromorphicFunction_inv_mul [Γ.FiniteIndex] (hu : IsWeakForm Γ k u)
    (hu₀ : ∀ z, u z ≠ 0) : (hu.inv hu₀).toMeromorphicFunction * hu.toMeromorphicFunction = 1 :=
  MeromorphicFunction.ext fun z ↦ by
    rw [mul_apply_of_eq_coe ((hu.inv hu₀).toMeromorphicFunction_apply z)
      (hu.toMeromorphicFunction_apply z), Pi.inv_apply, inv_mul_cancel₀ (hu₀ z),
      MeromorphicFunction.coe_one]

/-- A weak form is a meromorphic modular form of the same weight. -/
theorem IsWeakForm.toMeromorphicFunction_mem (hu : IsWeakForm Γ k u) :
    hu.toMeromorphicFunction ∈ meromorphicForms Γ k := by
  rw [mem_meromorphicForms_iff, hu.finitePart_toMeromorphicFunction]
  exact ⟨hu.slash_eq, hu.exists_isBigO_exp⟩

/-- A meromorphic modular form is a weak form exactly when it has no poles on `ℍ`. -/
theorem isWeakForm_finitePart_iff_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) :
    IsWeakForm Γ k F.finitePart ↔ ∀ z, F z ≠ ∞ := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ⟨fun z ↦ mdifferentiableAt_finitePart (h z), hF.1, hF.2⟩⟩
  have hF' : F = h.toMeromorphicFunction :=
    eq_of_eventuallyEq_finitePart fun z ↦ by rw [h.finitePart_toMeromorphicFunction]
  rw [hF', h.toMeromorphicFunction_apply]
  exact OnePoint.coe_ne_infty _

end TauCeti
