/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField.UpperHalfPlane
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order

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

## Main results

* `TauCeti.mem_meromorphicForms_iff_precompSL_eq` and
  `TauCeti.precompSL_eq_of_mem_meromorphicForms`: the transformation law as an identity of
  meromorphic functions on `ℍ`.
* `TauCeti.finitePart_smul_of_mem_meromorphicForms`: the transformation law of the finite part at
  every point.
* `TauCeti.apply_smul_eq_infty_iff_of_mem_meromorphicForms`: the set of poles is invariant under
  `Γ`.
* `TauCeti.mul_mem_meromorphicForms`: the product of forms of weights `k` and `l` has weight
  `k + l`.
* `TauCeti.pow_mem_meromorphicForms`: the `n`-th power of a form of weight `k` has weight `n k`.
* `TauCeti.eventually_apply_smul_ne_infty_of_mem_meromorphicForms`: a meromorphic modular form
  has no poles near a cusp, except possibly at the cusp.
* `TauCeti.IsWeakForm.ofMDifferentiable_mem_meromorphicForms`: a weak form, regarded as a
  meromorphic function on `ℍ`, is a meromorphic modular form.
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
private abbrev denomFunction (γ : SL(2, ℤ)) : MeromorphicFunction ℍ :=
  ofMDifferentiable (h := fun z ↦ denom γ z) (mdifferentiable_denom _)

private theorem denomFunction_zpow_apply (γ : SL(2, ℤ)) (k : ℤ) (z : ℍ) :
    (denomFunction γ ^ k) z = ((denom γ z ^ k : ℂ) : OnePoint ℂ) :=
  zpow_apply_of_eq_coe (ofMDifferentiable_apply _ z) (denom_ne_zero _ z) k

private theorem denomFunction_ne_zero (γ : SL(2, ℤ)) : denomFunction γ ≠ 0 :=
  ofMDifferentiable_ne_zero _ (denom_ne_zero γ UpperHalfPlane.I)

private theorem finitePart_slash_eq_iff_apply {γ : SL(2, ℤ)} :
    F.finitePart ∣[k] γ = F.finitePart ↔
      ∀ z, F.finitePart (γ • z) = denom γ z ^ k * F.finitePart z := by
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [ModularGroup.denom_apply]
  exact ModularForm.slash_action_eq'_iff k F.finitePart γ z

/-- If `F(γ z) = (c z + d)ᵏ F(z)` as meromorphic functions of `z`, then `F` has a pole at `γ z`
exactly when it has one at `z`, because `c z + d` has order `0` everywhere. -/
private theorem apply_smul_eq_infty_iff_of_precompSL_eq {γ : SL(2, ℤ)}
    (h : precompSL γ F = denomFunction γ ^ k * F) (z : ℍ) : F (γ • z) = ∞ ↔ F z = ∞ := by
  have h₀ : order z (denomFunction γ ^ k) = 0 := by
    rw [order_eq_zero_iff, denomFunction_zpow_apply]
    exact ⟨OnePoint.coe_injective.ne (zpow_ne_zero k (denom_ne_zero _ z)), OnePoint.coe_ne_infty _⟩
  rw [← precompSL_apply, h, ← order_neg_iff, AddValuation.map_mul, h₀, zero_add, order_neg_iff]

/-- The finite part of `F` is invariant under the weight-`k` slash action of `γ` exactly when
`F(γ z) = (c z + d)ᵏ F(z)` as meromorphic functions of `z`. -/
theorem finitePart_slash_eq_iff_precompSL_eq {γ : SL(2, ℤ)} :
    F.finitePart ∣[k] γ = F.finitePart ↔
      precompSL γ F = ofMDifferentiable (mdifferentiable_denom (γ : GL (Fin 2) ℝ)) ^ k * F := by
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
    · rw [finitePart_of_eq_infty hz,
        finitePart_of_eq_infty ((apply_smul_eq_infty_iff_of_precompSL_eq h z).2 hz), mul_zero]
    · exact finitePart_of_eq_coe (by rw [← precompSL_apply, h, hmul hz])

/-! ### Growth at the cusps -/

/-- If `F ∣[k] g` grows at most exponentially at `i∞`, then `F` has no poles at `g • z` for `z`
sufficiently high in the upper half-plane. -/
theorem eventually_apply_smul_ne_infty_of_isBigO_exp {g : SL(2, ℤ)} {C : ℝ}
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
    simp only [Set.mem_ofPred_eq, ModularForm.SL_slash_apply, norm_mul, zpow_neg, norm_inv] at this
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
    · rw [finitePart_slash_eq_iff_precompSL_eq, map_add,
        finitePart_slash_eq_iff_precompSL_eq.1 (hF.1 γ hγ),
        finitePart_slash_eq_iff_precompSL_eq.1 (hG.1 γ hγ), mul_add]
    · obtain ⟨C, hC⟩ := hF.2 g
      obtain ⟨D, hD⟩ := hG.2 g
      refine ⟨max C D, ((UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C D) hC).add
        (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C D) hD)).congr' ?_ .rfl⟩
      filter_upwards [eventually_apply_smul_ne_infty_of_isBigO_exp hC,
        eventually_apply_smul_ne_infty_of_isBigO_exp hD] with z hz hz'
      simp only [ModularForm.SL_slash_apply, finitePart_of_eq_coe (add_apply hz hz'), add_mul]
  smul_mem' c F hF := by
    refine ⟨fun γ hγ ↦ ?_, fun g ↦ ?_⟩
    · rw [finitePart_slash_eq_iff_precompSL_eq, Algebra.smul_def, map_mul,
        finitePart_slash_eq_iff_precompSL_eq.1 (hF.1 γ hγ), mul_left_comm]
      congr 2
      exact MeromorphicFunction.ext fun z ↦ by simp
    · obtain ⟨C, hC⟩ := hF.2 g
      refine ⟨C, (hC.const_mul_left c).congr' ?_ .rfl⟩
      filter_upwards [eventually_apply_smul_ne_infty_of_isBigO_exp hC] with z hz
      rw [Algebra.smul_def, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply,
        finitePart_of_eq_coe (mul_apply_of_eq_coe (congrFun (coe_algebraMap c) _)
          (coe_finitePart hz).symm), mul_assoc]

/-- Membership in `meromorphicForms Γ k`: invariance of the finite part under the weight-`k` slash
action of `Γ`, and exponential growth of all its translates. -/
theorem mem_meromorphicForms_iff :
    F ∈ meromorphicForms Γ k ↔ (∀ γ ∈ Γ, F.finitePart ∣[k] γ = F.finitePart) ∧
      ∀ g : SL(2, ℤ), ∃ C : ℝ,
        (F.finitePart ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) :=
  .rfl

/-- Membership in `meromorphicForms Γ k` in terms of `F` itself: `F (γ z) = (c z + d) ^ k F z` as
meromorphic functions of `z` for `γ ∈ Γ`, and exponential growth of all translates. -/
theorem mem_meromorphicForms_iff_precompSL_eq :
    F ∈ meromorphicForms Γ k ↔
      (∀ γ ∈ Γ,
        precompSL γ F = ofMDifferentiable (mdifferentiable_denom (γ : GL (Fin 2) ℝ)) ^ k * F) ∧
      ∀ g : SL(2, ℤ), ∃ C : ℝ,
        (F.finitePart ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  simp only [mem_meromorphicForms_iff, finitePart_slash_eq_iff_precompSL_eq]

/-- **The transformation law.** A meromorphic modular form `F` of weight `k` for `Γ` satisfies
`F (γ z) = (c z + d) ^ k F z` for `γ ∈ Γ`, as an identity of meromorphic functions of `z`. -/
theorem precompSL_eq_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) :
    precompSL γ F = ofMDifferentiable (mdifferentiable_denom (γ : GL (Fin 2) ℝ)) ^ k * F :=
  (mem_meromorphicForms_iff_precompSL_eq.1 hF).1 γ hγ

/-- The finite part of a meromorphic modular form of weight `k` for `Γ` satisfies
`F (γ z) = (c z + d) ^ k F z` for `γ ∈ Γ`, also at the poles of `F`, where both sides are `0`. -/
theorem finitePart_smul_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (z : ℍ) : F.finitePart (γ • z) = denom γ z ^ k * F.finitePart z :=
  finitePart_slash_eq_iff_apply.1 (hF.1 γ hγ) z

/-- A meromorphic modular form for `Γ` has a pole at `γ z`, for `γ ∈ Γ`, exactly when it has one at
`z`. -/
theorem apply_smul_eq_infty_iff_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (z : ℍ) : F (γ • z) = ∞ ↔ F z = ∞ :=
  apply_smul_eq_infty_iff_of_precompSL_eq (precompSL_eq_of_mem_meromorphicForms hF hγ) z

/-- A meromorphic modular form for `Γ` is one for every subgroup of `Γ`. -/
theorem meromorphicForms_anti (h : Γ' ≤ Γ) : meromorphicForms Γ k ≤ meromorphicForms Γ' k :=
  fun _ hF ↦ ⟨fun γ hγ ↦ hF.1 γ (h hγ), hF.2⟩

/-- A meromorphic modular form has no poles at `g • z` for `z` sufficiently high in the upper
half-plane. -/
theorem eventually_apply_smul_ne_infty_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k)
    (g : SL(2, ℤ)) : ∀ᶠ z in atImInfty, F (g • z) ≠ ∞ :=
  (hF.2 g).elim fun _ ↦ eventually_apply_smul_ne_infty_of_isBigO_exp

/-- The product of meromorphic modular forms of weights `k` and `l` is one of weight `k + l`. -/
theorem mul_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) (hG : G ∈ meromorphicForms Γ l) :
    F * G ∈ meromorphicForms Γ (k + l) := by
  refine ⟨fun γ hγ ↦ ?_, fun g ↦ ?_⟩
  · rw [finitePart_slash_eq_iff_precompSL_eq, map_mul, precompSL_eq_of_mem_meromorphicForms hF hγ,
      precompSL_eq_of_mem_meromorphicForms hG hγ, zpow_add₀ (denomFunction_ne_zero γ),
      mul_mul_mul_comm]
  · obtain ⟨C, hC⟩ := hF.2 g
    obtain ⟨D, hD⟩ := hG.2 g
    refine ⟨C + D, (hC.mul hD).congr' ?_ (.of_forall fun z ↦ by simp [add_mul, Real.exp_add])⟩
    filter_upwards [eventually_apply_smul_ne_infty_of_isBigO_exp hC,
      eventually_apply_smul_ne_infty_of_isBigO_exp hD] with z hz hz'
    simp only [ModularForm.SL_slash_apply, finitePart_of_eq_coe (mul_apply hz hz'), neg_add,
      zpow_add₀ (denom_ne_zero (g : GL (Fin 2) ℝ) z)]
    ring

/-! ### Weak forms and powers -/

/-- A weak form, regarded as a meromorphic function on the upper half-plane, is a meromorphic
modular form of the same weight. -/
theorem IsWeakForm.ofMDifferentiable_mem_meromorphicForms {u : ℍ → ℂ} (hu : IsWeakForm Γ k u) :
    ofMDifferentiable hu.mdifferentiable ∈ meromorphicForms Γ k := by
  rw [mem_meromorphicForms_iff, finitePart_ofMDifferentiable]
  exact ⟨hu.slash_eq, hu.exists_isBigO_exp⟩

/-- The `n`-th power of a meromorphic modular form of weight `k` is one of weight `n k`. -/
theorem pow_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) (n : ℕ) :
    F ^ n ∈ meromorphicForms Γ (n * k) := by
  induction n with
  | zero => simpa using (isWeakForm_const (Γ := Γ) 1).ofMDifferentiable_mem_meromorphicForms
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem_meromorphicForms ih hF

/-- A meromorphic modular form is a weak form exactly when it has no poles on `ℍ`. -/
theorem isWeakForm_finitePart_iff_of_mem_meromorphicForms (hF : F ∈ meromorphicForms Γ k) :
    IsWeakForm Γ k F.finitePart ↔ ∀ z, F z ≠ ∞ := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ⟨fun z ↦ mdifferentiableAt_finitePart (h z), hF.1, hF.2⟩⟩
  rw [← ofMeromorphic_finitePart F, ofMeromorphic_eq_ofMDifferentiable h.mdifferentiable,
    ofMDifferentiable_apply]
  exact OnePoint.coe_ne_infty _

end TauCeti
