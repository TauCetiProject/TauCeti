/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Hessian
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Homothety
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Restrictions and `Lᵖ` bounds for changes of variables in `W^{k,p}`

This file collects consequences of the change-of-variables theory of
`TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables` used to straighten a curved boundary: restricting
a pair of mutually inverse changes of variables to the two sides of a boundary, `Lᵖ` bounds for
precomposition with a change of variables, the resulting bounds for the value, weak gradient
and weak Hessian of `u ∘ Φ`, and the transfer of local `W^{k,p}` regularity of `u ∘ Φ` back to
`u`.

## Main declarations

* `TauCeti.Wkp.IsChangeOfVariables.smul_add_const`: a homothety is a change of variables, and
  `TauCeti.Wkp.IsChangeOfVariables.smul_add_const_inv`: so is its inverse.
* `TauCeti.Wkp.IsChangeOfVariables.mono_const` and
  `TauCeti.Wkp.IsChangeOfVariables.norm_fderiv_fderiv_le`: weakening the constants of a change of
  variables, and the bound `L` on its second derivative.
* `TauCeti.Wkp.IsChangeOfVariables.norm_iteratedFDeriv_comp_le`: the pointwise bound
  `N! max(1, L)ᴺ B` on the derivatives of order at most `N` of a composite `g ∘ Φ`.
* `TauCeti.Wkp.IsChangeOfVariables.inf_of_image_eq` and
  `TauCeti.Wkp.IsChangeOfVariables.exists_inf_of_image_eq`: a pair of mutually inverse changes of
  variables mapping `H ∩ U` onto `Ω ∩ V` restricts to the two sides, and to `V ∩ W` for any open
  `W`.
* `TauCeti.Wkp.IsChangeOfVariables.memLp_comp` and
  `TauCeti.Wkp.IsChangeOfVariables.lpNorm_comp_le`: precomposition with a change of variables is
  bounded on `Lᵖ`, between measurable subsets of its domain and of its target, and
  `TauCeti.Wkp.IsChangeOfVariables.lpNorm_le_of_ae_le_mul_comp` the resulting bound for a function
  dominated pointwise by such a composition.
* `TauCeti.Wkp.IsChangeOfVariables.eLpNorm_top_le_of_ae_eq_comp`: precomposition with a change of
  variables does not increase the essential supremum.
* `TauCeti.Wkp.IsChangeOfVariables.memLp_of_ae_eq_adjoint_comp`: a vector field transported by
  the adjoint derivative of a change of variables, the shape of the weak gradient of `u ∘ Φ`,
  stays in `L^q`.
* `TauCeti.Wkp.norm_value_compL_le` and `TauCeti.Wkp.norm_gradient_firstOrder_compL_le`: the
  `Lᵖ` bounds for the value and the weak gradient of `u ∘ Φ`, with
  `TauCeti.Wkp.norm_value_compOfLipschitzFDerivL_le` and
  `TauCeti.Wkp.norm_gradient_firstOrder_compOfLipschitzFDerivL_le` their forms along a change of
  variables of class `C^{1,1}`, and
  `TauCeti.Wkp.IsChangeOfVariables.memLp_value_compL` and
  `TauCeti.Wkp.IsChangeOfVariables.memLp_gradient_firstOrder_compL` their `L^q` membership for any
  exponent `q`.
* `TauCeti.Wkp.norm_iteratedGradient_compL_le_ae`: the pointwise bound
  `‖D²(u ∘ Φ)‖ ≤ L² ‖D²u(Φ ·)‖ + L ‖∇u(Φ ·)‖` for the weak Hessian, and
  `TauCeti.Wkp.norm_iteratedGradient_compOfLipschitzFDerivL_le_ae` its form
  `‖D²(u ∘ Φ)‖ ≤ L² ‖D²u(Φ ·)‖ + M ‖∇u(Φ ·)‖` along a change of variables whose derivative is
  `M`-Lipschitz.
* `TauCeti.Wkp.IsChangeOfVariables.gradient_w1pCompL_smul_add_const_ae`: the weak gradient under a
  homothety, and
  `TauCeti.Wkp.IsChangeOfVariables.exists_holderOnWith_gradient_of_w1pCompL_smul_add_const`:
  a Hölder and a sup bound for `∇u` from those for `∇(u ∘ Φ)`.
* `TauCeti.Wkp.IsChangeOfVariables.value_ae_eq_value_w1pCompL_comp`: if `Φ ∘ Ψ = id`, then `u` is
  `(u ∘ Φ) ∘ Ψ`. Hence `u` inherits `L^q` membership from `u ∘ Φ`
  (`TauCeti.Wkp.IsChangeOfVariables.memLp_value_of_memLp_value_w1pCompL`), and `u - v` inherits a
  bound from `u ∘ Φ - v ∘ Φ`
  (`TauCeti.Wkp.IsChangeOfVariables.abs_value_sub_value_le_of_w1pCompL`).
* `TauCeti.Wkp.iteratedGradient_compL_smul_add_const_ae`: the weak Hessian under a homothety
  `Φ y = R y + a` is `R² D²u ∘ Φ`.
* `TauCeti.Wkp.value_eq_value_restrictL_of_ae_eq_comp` and
  `TauCeti.Wkp.value_compL_eq_value_restrictL`: if `w` has value `u ∘ Φ` and `Φ ∘ Ψ = id`, then
  `w ∘ Ψ` has the value of the restriction of `u`, and
  `TauCeti.Wkp.value_eq_value_restrictL_of_w1pCompL` the same when `u ∘ Φ` is the first-order
  change of variables of `u`.
* `TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq` and
  `TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_compL`: zero boundary values
  of `u ∈ W^{2,p}(Ω)` on a boundary portion carry over to `u ∘ Φ`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal ContDiff

namespace TauCeti.Wkp

namespace IsChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Opens E} {Φ : E → E} {k : ℕ} {L c : ℝ}

/-- A change of variables with constants `L` and `c` is one with any larger derivative bound
`L' ≥ L` and any smaller positive Jacobian bound `c' ≤ c`. -/
theorem mono_const {L' c' : ℝ} (h : IsChangeOfVariables k U V Φ L c) (hL : L ≤ L')
    (hc : 0 < c') (hc' : c' ≤ c) : IsChangeOfVariables k U V Φ L' c' where
  contDiffOn := h.contDiffOn
  differentiableOn := h.differentiableOn
  injOn := h.injOn
  mapsTo := h.mapsTo
  norm_iteratedFDeriv_le i hi hik x hx := (h.norm_iteratedFDeriv_le i hi hik x hx).trans hL
  pos := hc
  le_abs_det x hx := hc'.trans (h.le_abs_det x hx)

/-- The second derivative of a change of variables of order at least two is bounded by `L`. -/
theorem norm_fderiv_fderiv_le (h : IsChangeOfVariables (k + 2) U V Φ L c) :
    ∀ x ∈ (U : Set E), ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ L := fun x hx => by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h.norm_iteratedFDeriv_le 2 one_le_two (by omega) x hx

/-- The derivatives of order at most `N` of a composite `g ∘ Φ` with a change of variables `Φ` of
order `N` are bounded by `N! max(1, L)ᴺ B` at a point `x` of its domain, when those of `g` of
order at most `N` at `Φ x` are bounded by `B`. -/
theorem norm_iteratedFDeriv_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    (h : IsChangeOfVariables N U V Φ L c) {g : E → F} {x : E} (hx : x ∈ (U : Set E))
    (hg : ContDiffAt ℝ N g (Φ x)) {B : ℝ} (hB : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g (Φ x)‖ ≤ B)
    {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun y => g (Φ y)) x‖ ≤ N.factorial * max 1 L ^ N * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le N))
  calc ‖iteratedFDeriv ℝ j (g ∘ Φ) x‖ ≤ j.factorial * B * max 1 L ^ j :=
        TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt (hg.of_le (by exact_mod_cast hj))
          ((h.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj))
          (fun i hi => hB i (hi.trans hj)) fun i hi₁ hi => (h.norm_iteratedFDeriv_le i hi₁
            (hi.trans hj) x hx).trans ((le_max_right 1 L).trans
              (le_self_pow₀ (le_max_left 1 L) (by omega)))
    _ ≤ N.factorial * max 1 L ^ N * B := by
      rw [mul_right_comm]
      gcongr
      exact le_max_left 1 L

/-- A homothety `x ↦ ε x + a` with `ε > 0` mapping `U` into `V` is a change of variables of every
order, with constants `ε` and `ε ^ finrank ℝ E`. -/
theorem smul_add_const {ε : ℝ} (hε : 0 < ε) (a : E) (hA : MapsTo (fun x : E => ε • x + a) U V) :
    IsChangeOfVariables k U V (fun x : E => ε • x + a) ε (ε ^ Module.finrank ℝ E) := by
  have hd := fderiv_smul_add_const ε a
  exact
    { contDiffOn := ((contDiff_id.const_smul ε).add contDiff_const).contDiffOn
      differentiableOn := ((differentiable_id.const_smul ε).add_const a).differentiableOn
      injOn := fun _ _ _ _ h => smul_right_injective E hε.ne' (add_right_cancel h)
      mapsTo := hA
      norm_iteratedFDeriv_le := fun i hi _ x _ => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [← norm_iteratedFDeriv_fderiv]
        rcases n with _ | n
        · simpa [hd, norm_smul, abs_of_pos hε] using
            mul_le_of_le_one_right hε.le ContinuousLinearMap.norm_id_le
        · rw [hd, iteratedFDeriv_const_of_ne n.succ_ne_zero]
          simpa using hε.le
      pos := pow_pos hε _
      le_abs_det := fun x _ => (abs_det_fderiv_smul_add_const hε a x).ge }

/-- **The inverse of a homothety.** If the homothety `x ↦ ε x + a`, `ε > 0`, maps `U` onto `V`, then
`y ↦ ε⁻¹ y - ε⁻¹ a` is a change of variables of every order from `V` into `U`, with constants `ε⁻¹`
and `ε⁻¹ ^ finrank ℝ E`, and it is a two-sided inverse of the homothety. -/
theorem smul_add_const_inv {ε : ℝ} (hε : 0 < ε) {a : E}
    (hUV : (fun x : E => ε • x + a) '' U = V) :
    IsChangeOfVariables k V U (fun y : E => ε⁻¹ • y + -(ε⁻¹ • a)) ε⁻¹
        (ε⁻¹ ^ Module.finrank ℝ E) ∧
      LeftInvOn (fun y : E => ε⁻¹ • y + -(ε⁻¹ • a)) (fun x => ε • x + a) U ∧
      RightInvOn (fun y : E => ε⁻¹ • y + -(ε⁻¹ • a)) (fun x => ε • x + a) V := by
  have hleft : LeftInvOn (fun y : E => ε⁻¹ • y + -(ε⁻¹ • a)) (fun x => ε • x + a) U :=
    fun x _ => by simp [smul_add, smul_smul, inv_mul_cancel₀ hε.ne']
  exact ⟨smul_add_const (inv_pos.2 hε) _ (hUV ▸ hleft.mapsTo (surjOn_image _ _)), hleft,
    fun y _ => by simp [smul_add, smul_smul, mul_inv_cancel₀ hε.ne']⟩

/-- **The chart between the two sides.** If mutually inverse changes of variables `Φ` and `Ψ`
between `U` and `V` satisfy `Φ '' (H ∩ U) = Ω ∩ V`, then `Φ` restricts to a change of variables
from `H ∩ U` into `Ω ∩ V` and `Ψ` to one from `Ω ∩ V` into `H ∩ U`, with the same constants. -/
theorem inf_of_image_eq {Omega H : Opens E} {Ψ : E → E} {L' c' : ℝ}
    (hΦ : IsChangeOfVariables k U V Φ L c) (hΨ : IsChangeOfVariables k V U Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U) (himage : Φ '' ((H : Set E) ∩ U) = (Omega : Set E) ∩ V) :
    IsChangeOfVariables k (H ⊓ U) (Omega ⊓ V) Φ L c ∧
      IsChangeOfVariables k (Omega ⊓ V) (H ⊓ U) Ψ L' c' := by
  refine ⟨hΦ.mono_set inf_le_right fun x hx => ?_, hΨ.mono_set inf_le_right fun y hy => ?_⟩
  · have h : Φ x ∈ Φ '' ((H : Set E) ∩ U) := mem_image_of_mem Φ hx
    rw [himage] at h
    exact h
  · have h : y ∈ (Omega : Set E) ∩ V := hy
    rw [← himage] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [hΨΦ hx.2]
    exact hx

/-- **Restricting a straightening chart.** If mutually inverse changes of variables `Φ` and `Ψ`
between `U` and `V` satisfy `Φ '' (H ∩ U) = Ω ∩ V`, then for every open `W` they restrict to
mutually inverse changes of variables between `U₁ = U ∩ Φ⁻¹(W)` and `V ∩ W`, with the same
constants, and `Φ '' (H ∩ U₁) = Ω ∩ V ∩ W`. -/
theorem exists_inf_of_image_eq {Omega H : Set E} {Ψ : E → E} {L' c' : ℝ}
    (hΦ : IsChangeOfVariables k U V Φ L c) (hΨ : IsChangeOfVariables k V U Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : RightInvOn Ψ Φ V) (himage : Φ '' (H ∩ U) = Omega ∩ V)
    (W : Opens E) :
    ∃ U₁ : Opens E, IsChangeOfVariables k U₁ (V ⊓ W) Φ L c ∧
      IsChangeOfVariables k (V ⊓ W) U₁ Ψ L' c' ∧ LeftInvOn Ψ Φ U₁ ∧
        RightInvOn Ψ Φ (V ⊓ W : Opens E) ∧ Φ '' (H ∩ U₁) = Omega ∩ (V ⊓ W : Opens E) := by
  let U₁ : Opens E := ⟨U ∩ Φ ⁻¹' W,
    hΦ.differentiableOn.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩
  have hU₁ : U₁ ≤ U := fun x hx => hx.1
  refine ⟨U₁, hΦ.mono_set hU₁ fun x hx => ⟨hΦ.mapsTo hx.1, hx.2⟩,
    hΨ.mono_set inf_le_left fun y hy => ⟨hΨ.mapsTo hy.1, ?_⟩, hΨΦ.mono hU₁,
    hΦΨ.mono inf_le_left, ?_⟩
  · rw [mem_preimage, hΦΨ hy.1]
    exact hy.2
  · ext y
    constructor
    · rintro ⟨x, ⟨hxH, hxU, hxW⟩, rfl⟩
      have hx : Φ x ∈ Omega ∩ V := himage ▸ mem_image_of_mem Φ ⟨hxH, hxU⟩
      exact ⟨hx.1, hx.2, hxW⟩
    · rintro ⟨hyΩ, hyV, hyW⟩
      obtain ⟨x, ⟨hxH, hxU⟩, rfl⟩ : y ∈ Φ '' (H ∩ U) := himage ▸ ⟨hyΩ, hyV⟩
      exact ⟨x, ⟨hxH, hxU, hyW⟩, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {mu : Measure E}

/-- Precomposition with a change of variables preserves `Lᵖ`: if `g ∈ Lᵖ(T)` and `Φ` maps a
measurable `S ⊆ U` into `T`, then `g ∘ Φ ∈ Lᵖ(S)`. -/
theorem memLp_comp [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (h : IsChangeOfVariables k U V Φ L c)
    {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hST : MapsTo Φ S T) {G : Type*}
    [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (mu.restrict T)) :
    MemLp (fun x => g (Φ x)) p (mu.restrict S) :=
  (hg.mono_measure (Measure.restrict_mono hST.image_subset le_rfl)).comp_restrict_of_le_abs_det
    U.isOpen h.differentiableOn (h.injOn.mono hSU) hSU hS h.pos fun x hx => h.le_abs_det x (hSU hx)

/-- Transporting a vector field by the adjoint derivative preserves `L^q`: if `f ∈ L^q(V)` and
`g` is a.e. strongly measurable with `g x = DΦ(x)* (f (Φ x))` for almost every `x ∈ U`, then
`g ∈ L^q(U)`. This is the shape of the weak gradient of `u ∘ Φ`. -/
theorem memLp_of_ae_eq_adjoint_comp [mu.IsAddHaarMeasure] {q : ℝ≥0∞}
    (h : IsChangeOfVariables (k + 1) U V Φ L c) {f g : E → E} (hf : MemLp f q (mu.restrict V))
    (hg : AEStronglyMeasurable g (mu.restrict U))
    (hfg : g =ᵐ[mu.restrict U] fun x => (fderiv ℝ Φ x).adjoint (f (Φ x))) :
    MemLp g q (mu.restrict U) := by
  have hU : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  refine (h.memLp_comp hU subset_rfl h.mapsTo hf).of_le_mul (c := L) hg ?_
  filter_upwards [hfg, ae_restrict_mem hU] with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (h.norm_fderiv_le x hx) (norm_nonneg _)

/-- Precomposition with a change of variables is bounded on `Lᵖ`: if `Φ` maps a measurable
`S ⊆ U` into `T`, then `‖g ∘ Φ‖_{Lᵖ(S)} ≤ c^(-1/p) ‖g‖_{Lᵖ(T)}`. -/
theorem lpNorm_comp_le [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (h : IsChangeOfVariables k U V Φ L c)
    {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hST : MapsTo Φ S T) {G : Type*}
    [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (mu.restrict T)) :
    lpNorm (fun x => g (Φ x)) p (mu.restrict S) ≤
      c⁻¹ ^ (1 / p).toReal * lpNorm g p (mu.restrict T) := by
  have hle : eLpNorm (fun x => g (Φ x)) p (mu.restrict S) ≤
      (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm g p (mu.restrict T) :=
    (eLpNorm_comp_restrict_le U.isOpen h.differentiableOn (h.injOn.mono hSU) hSU hS h.pos
      (fun x hx => h.le_abs_det x (hSU hx)) g).trans (by gcongr; exact hST.image_subset)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (by simp [h.pos])) hg.eLpNorm_ne_top) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h.pos.le]

/-- **`Lᵖ` bound from a pointwise bound by a composition.** If `Φ` maps a measurable `S ⊆ U`
into `T`, `g ∈ Lᵖ(T)` and `‖F x‖ ≤ K ‖g (Φ x)‖` almost everywhere on `S` with `K ≥ 0`, then
`‖F‖_{Lᵖ(S)} ≤ K c^(-1/p) ‖g‖_{Lᵖ(T)}`. -/
theorem lpNorm_le_of_ae_le_mul_comp [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
    (h : IsChangeOfVariables k U V Φ L c) {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hST : MapsTo Φ S T) {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    {F : E → H} {g : E → G} {K : ℝ} (hK : 0 ≤ K) (hF : AEStronglyMeasurable F (mu.restrict S))
    (hg : MemLp g p (mu.restrict T)) (hFg : ∀ᵐ x ∂mu.restrict S, ‖F x‖ ≤ K * ‖g (Φ x)‖) :
    lpNorm F p (mu.restrict S) ≤ K * (c⁻¹ ^ (1 / p).toReal * lpNorm g p (mu.restrict T)) :=
  (lpNorm_le_mul_lpNorm_of_ae_le_mul hF (h.memLp_comp hS hSU hST hg) hFg).trans
    (mul_le_mul_of_nonneg_left (h.lpNorm_comp_le hS hSU hST hg) hK)

/-- **Essential supremum of a composite.** If `Φ` maps a measurable `S ⊆ U` into `T` and `F` agrees
with `g ∘ Φ` almost everywhere on `S`, then `‖F‖_{L^∞(S)} ≤ ‖g‖_{L^∞(T)}`. Neither side needs to be
finite. -/
theorem eLpNorm_top_le_of_ae_eq_comp [mu.IsAddHaarMeasure] (h : IsChangeOfVariables k U V Φ L c)
    {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hST : MapsTo Φ S T) {G : Type*}
    [NormedAddCommGroup G] {F g : E → G} (hF : F =ᵐ[mu.restrict S] fun x => g (Φ x)) :
    eLpNorm F ⊤ (mu.restrict S) ≤ eLpNorm g ⊤ (mu.restrict T) := by
  rw [eLpNorm_congr_ae hF]
  refine (eLpNorm_comp_restrict_le U.isOpen h.differentiableOn (h.injOn.mono hSU) hSU hS h.pos
    (fun x hx => h.le_abs_det x (hSU hx)) g).trans ?_
  simpa using eLpNorm_mono_measure g (Measure.restrict_mono hST.image_subset le_rfl)

end IsChangeOfVariables

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E → E} {k : ℕ} {L c : ℝ}

omit [Fact (1 ≤ p)] in
/-- If `g ∈ Lᵖ(U)` is dominated pointwise by `M ‖f ∘ Φ‖` for some `f ∈ Lᵖ(V)` and `M ≥ 0`, then
`‖g‖ ≤ M c^(-1/p) ‖f‖`: the norm bounds for `u ∘ Φ` below. -/
private theorem norm_le_of_ae_le_mul_comp {G : Type*} [NormedAddCommGroup G]
    (h : IsChangeOfVariables k U V Φ L c) {M : ℝ} (hM : 0 ≤ M) {g : Lp G p (mu.restrict U)}
    {f : Lp G p (mu.restrict V)} (hg : ∀ᵐ x ∂mu.restrict U, ‖g x‖ ≤ M * ‖f (Φ x)‖) :
    ‖g‖ ≤ M * (c⁻¹ ^ (1 / p).toReal * ‖f‖) := by
  rw [Lp.norm_def, toReal_eLpNorm, Lp.norm_def, toReal_eLpNorm]
  exact h.lpNorm_le_of_ae_le_mul_comp U.isOpen.measurableSet subset_rfl h.mapsTo hM
    (Lp.aestronglyMeasurable _) (Lp.memLp _) hg

/-- The value of `compL h u` has `Lᵖ(U)` norm at most `c^(-1/p) ‖u‖_{Lᵖ(V)}`. -/
theorem norm_value_compL_le (h : IsChangeOfVariables k U V Φ L c) (u : Wkp mu V p k) :
    ‖value k (compL h u)‖ ≤ c⁻¹ ^ (1 / p).toReal * ‖value k u‖ := by
  refine (norm_le_of_ae_le_mul_comp h zero_le_one ?_).trans_eq (one_mul _)
  filter_upwards [value_compL_ae h u] with x hx
  rw [hx, one_mul]

/-- For `L ≥ 0`, the weak gradient of the first-order part of `compL h u` has `Lᵖ(U)` norm at
most `L c^(-1/p) ‖∇u‖_{Lᵖ(V)}`. -/
theorem norm_gradient_firstOrder_compL_le (h : IsChangeOfVariables (k + 1) U V Φ L c)
    (hL : 0 ≤ L) (u : Wkp mu V p (k + 1)) :
    ‖W1p.gradient (firstOrder k (compL h u))‖ ≤
      L * (c⁻¹ ^ (1 / p).toReal * ‖W1p.gradient (firstOrder k u)‖) := by
  refine norm_le_of_ae_le_mul_comp h hL ?_
  filter_upwards [gradient_firstOrder_compL_ae h u, ae_restrict_mem U.isOpen.measurableSet]
    with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact h.norm_fderiv_le x hx

/-- The value of `compOfLipschitzFDerivL h hM hp u` has `Lᵖ(U)` norm at most
`c^(-1/p) ‖u‖_{Lᵖ(V)}`. -/
theorem norm_value_compOfLipschitzFDerivL_le (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0}
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ‖value 2 (compOfLipschitzFDerivL h hM hp u)‖ ≤ c⁻¹ ^ (1 / p).toReal * ‖value 2 u‖ := by
  refine (norm_le_of_ae_le_mul_comp h zero_le_one ?_).trans_eq (one_mul _)
  filter_upwards [value_compOfLipschitzFDerivL_ae h hM hp u] with x hx
  rw [hx, one_mul]

/-- For `L ≥ 0`, the weak gradient of `compOfLipschitzFDerivL h hM hp u` has `Lᵖ(U)` norm at
most `L c^(-1/p) ‖∇u‖_{Lᵖ(V)}`. -/
theorem norm_gradient_firstOrder_compOfLipschitzFDerivL_le (h : IsChangeOfVariables 1 U V Φ L c)
    {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (hL : 0 ≤ L)
    (u : Wkp mu V p 2) :
    ‖W1p.gradient (firstOrder 1 (compOfLipschitzFDerivL h hM hp u))‖ ≤
      L * (c⁻¹ ^ (1 / p).toReal * ‖W1p.gradient (firstOrder 1 u)‖) := by
  refine norm_le_of_ae_le_mul_comp h hL ?_
  filter_upwards [gradient_firstOrder_compOfLipschitzFDerivL_ae h hM hp u,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact h.norm_fderiv_le x hx

/-- If the value of `u ∈ W^{k,p}(V)` lies in `L^q(V)`, so does the value of `compL h u` in
`L^q(U)`, for any exponent `q`. -/
theorem IsChangeOfVariables.memLp_value_compL (h : IsChangeOfVariables k U V Φ L c)
    (u : Wkp mu V p k) {q : ℝ≥0∞} (hu : MemLp (value k u) q (mu.restrict V)) :
    MemLp (value k (compL h u)) q (mu.restrict U) :=
  (h.memLp_comp U.isOpen.measurableSet subset_rfl h.mapsTo hu).ae_eq (value_compL_ae h u).symm

/-- If the weak gradient of the first-order part of `u ∈ W^{k+1,p}(V)` lies in `L^q(V)`, so does
that of `compL h u` in `L^q(U)`, for any exponent `q`. -/
theorem IsChangeOfVariables.memLp_gradient_firstOrder_compL
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (u : Wkp mu V p (k + 1)) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient (firstOrder k u)) q (mu.restrict V)) :
    MemLp (W1p.gradient (firstOrder k (compL h u))) q (mu.restrict U) :=
  h.memLp_of_ae_eq_adjoint_comp hu (Lp.aestronglyMeasurable _) (gradient_firstOrder_compL_ae h u)

/-- If the value of `u ∈ W^{2,p}(V)` lies in `L^q(V)`, so does the value of
`compOfLipschitzFDerivL h hM hp u` in `L^q(U)`, for any exponent `q`. -/
theorem IsChangeOfVariables.memLp_value_compOfLipschitzFDerivL
    (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U)
    (hp : p ≠ ⊤) (u : Wkp mu V p 2) {q : ℝ≥0∞} (hu : MemLp (value 2 u) q (mu.restrict V)) :
    MemLp (value 2 (compOfLipschitzFDerivL h hM hp u)) q (mu.restrict U) :=
  (h.memLp_comp U.isOpen.measurableSet subset_rfl h.mapsTo hu).ae_eq
    (value_compOfLipschitzFDerivL_ae h hM hp u).symm

/-- If the weak gradient of the first-order part of `u ∈ W^{2,p}(V)` lies in `L^q(V)`, so does
that of `compOfLipschitzFDerivL h hM hp u` in `L^q(U)`, for any exponent `q`. -/
theorem IsChangeOfVariables.memLp_gradient_firstOrder_compOfLipschitzFDerivL
    (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U)
    (hp : p ≠ ⊤) (u : Wkp mu V p 2) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient (firstOrder 1 u)) q (mu.restrict V)) :
    MemLp (W1p.gradient (firstOrder 1 (compOfLipschitzFDerivL h hM hp u))) q (mu.restrict U) :=
  h.memLp_of_ae_eq_adjoint_comp hu (Lp.aestronglyMeasurable _)
    (gradient_firstOrder_compOfLipschitzFDerivL_ae h hM hp u)

/-- **The Hessian under a change of variables.** Let `Φ` be a change of variables of order two
from `U` into `V` with constant `L`, and `1 ≤ p < ∞`. For `u ∈ W^{2,p}(V)`, the weak Hessian of
`u ∘ Φ` satisfies `‖D²(u ∘ Φ)(x)‖ ≤ L² ‖D²u(Φ x)‖ + L ‖∇u(Φ x)‖` for almost every `x ∈ U`. -/
theorem norm_iteratedGradient_compL_le_ae (h : IsChangeOfVariables 2 U V Φ L c) (hp : p ≠ ⊤)
    (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ‖iteratedGradient 1 (compL h u) x‖ ≤
      L ^ 2 * ‖iteratedGradient 1 u (Φ x)‖ + L * ‖iteratedGradient 0 (lowerOrder 1 u) (Φ x)‖ := by
  filter_upwards [inner_iteratedGradient_compL_ae h hp u, ae_restrict_mem U.isOpen.measurableSet]
    with x hx hxU
  exact ContinuousLinearMap.opNorm_le_of_forall_inner_eq hx (h.norm_fderiv_le x hxU)
    (h.norm_fderiv_fderiv_le (k := 0) x hxU)

/-- **The Hessian under a change of variables of class `C^{1,1}`.** Let `Φ` be a change of
variables of order one from `U` into `V` with constant `L`, whose derivative is `M`-Lipschitz on
`U`, and `1 ≤ p < ∞`. For `u ∈ W^{2,p}(V)`, the weak Hessian of `u ∘ Φ` satisfies
`‖D²(u ∘ Φ)(x)‖ ≤ L² ‖D²u(Φ x)‖ + M ‖∇u(Φ x)‖` for almost every `x ∈ U`. -/
theorem norm_iteratedGradient_compOfLipschitzFDerivL_le_ae (h : IsChangeOfVariables 1 U V Φ L c)
    {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ‖iteratedGradient 1 (compOfLipschitzFDerivL h hM hp u) x‖ ≤
      L ^ 2 * ‖iteratedGradient 1 u (Φ x)‖ + M * ‖iteratedGradient 0 (lowerOrder 1 u) (Φ x)‖ := by
  filter_upwards [inner_iteratedGradient_compOfLipschitzFDerivL_ae h hM hp u,
    ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  exact ContinuousLinearMap.opNorm_le_of_forall_inner_eq hx (h.norm_fderiv_le x hxU)
    (norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hxU) hM)

/-- **The gradient under a homothety.** For a homothety `Φ y = R y + a` and `1 ≤ p < ∞`, the weak
gradient of `u ∘ Φ` is `∇(u ∘ Φ) = R ∇u ∘ Φ` almost everywhere on `U`. -/
theorem IsChangeOfVariables.gradient_w1pCompL_smul_add_const_ae (hp : p ≠ ⊤) {R : ℝ} {a : E}
    (h : IsChangeOfVariables (k + 1) U V (fun y => R • y + a) L c) (u : W1p mu V p) :
    W1p.gradient (h.w1pCompL hp u) =ᵐ[mu.restrict U]
      fun y => R • W1p.gradient u (R • y + a) := by
  filter_upwards [W1p.gradient_compL_ae _ hp h.differentiableOn h.injOn h.mapsTo h.norm_fderiv_le
    h.pos h.le_abs_det u] with y hy
  rw [hy, fderiv_smul_add_const]
  simp [ContinuousLinearMap.adjoint_id]

/-- **Undoing a homothety in a gradient estimate.** Let `Φ y = R y + a`, `R > 0`, map `U` onto `V`,
and let `1 ≤ p < ∞`. If `∇(u ∘ Φ)` agrees almost everywhere on `U` with a function that is
`β`-Hölder with constant `K` and bounded by `M` on `closure U`, then `∇u` agrees almost everywhere
on `V` with a function `g` that is `β`-Hölder with constant `K R^{-(1+β)}` and satisfies
`R ‖g‖ ≤ M` on `closure V`. -/
theorem IsChangeOfVariables.exists_holderOnWith_gradient_of_w1pCompL_smul_add_const (hp : p ≠ ⊤)
    {R : ℝ} (hR : 0 < R) {a : E} (hUV : (fun y => R • y + a) '' U = V)
    (h : IsChangeOfVariables (k + 1) U V (fun y => R • y + a) L c) {u : W1p mu V p} {f : E → E}
    {K β : ℝ≥0} {M : ℝ} (hf : W1p.gradient (h.w1pCompL hp u) =ᵐ[mu.restrict U] f)
    (hK : HolderOnWith K β f (closure (U : Set E))) (hM : ∀ y ∈ closure (U : Set E), ‖f y‖ ≤ M) :
    ∃ g : E → E, W1p.gradient u =ᵐ[mu.restrict V] g ∧
      HolderOnWith (K * (R ^ (-(1 + (β : ℝ)))).toNNReal) β g (closure (V : Set E)) ∧
      ∀ x ∈ closure (V : Set E), R * ‖g x‖ ≤ M := by
  obtain ⟨hS, -, hΦS⟩ := IsChangeOfVariables.smul_add_const_inv (k := 1) hR hUV
  have hmaps : MapsTo (fun x => R⁻¹ • x + -(R⁻¹ • a)) (closure (V : Set E)) (closure (U : Set E)) :=
    hS.mapsTo.closure (by fun_prop)
  refine ⟨fun x => R⁻¹ • f (R⁻¹ • x + -(R⁻¹ • a)), ?_, ?_, fun x hx => ?_⟩
  · filter_upwards [hS.ae_comp hf, hS.ae_comp (h.gradient_w1pCompL_smul_add_const_ae hp u),
      ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 hx
    have hx' : R • (R⁻¹ • x + -(R⁻¹ • a)) + a = x := hΦS hx
    rw [← h1, h2, hx', inv_smul_smul₀ hR.ne']
  · have hLip : LipschitzWith ‖R⁻¹‖₊ (fun x => R⁻¹ • x + -(R⁻¹ • a)) := by
      simpa [sub_eq_add_neg] using LipschitzWith.id.const_smul_sub_const R⁻¹ (R⁻¹ • a)
    -- The two factors `R⁻¹` and `R^{-β}` of the Hölder constant.
    have hscale : (R ^ (-(1 + (β : ℝ)))).toNNReal = ‖R⁻¹‖₊ ^ (β : ℝ) * ‖R⁻¹‖₊ := by
      ext
      have hpos : 0 ≤ R⁻¹ * (R ^ (β : ℝ))⁻¹ := by positivity
      simp [Real.rpow_add hR, Real.rpow_neg hR.le, Real.inv_rpow hR.le, abs_of_pos hR, hpos,
        mul_comm]
    rw [hscale, ← mul_assoc]
    exact (hK.comp_lipschitzOnWith hLip.lipschitzOnWith hmaps).smul R⁻¹
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_inv_cancel_left₀ hR.ne']
    exact hM _ (hmaps hx)

/-- **Undoing a change of variables in the value.** Let `Φ` be a change of variables from `U` into
`V`, and `Ψ` one of any order from `V` into `U` with `Φ ∘ Ψ = id` on `V`. Then `u` is
`(u ∘ Φ) ∘ Ψ` almost everywhere on `V`, for `u ∈ W^{1,p}(V)` and `1 ≤ p < ∞`. -/
theorem IsChangeOfVariables.value_ae_eq_value_w1pCompL_comp
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (hp : p ≠ ⊤) {Ψ : E → E} {j : ℕ} {L' c' : ℝ}
    (hΨ : IsChangeOfVariables j V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V) (u : W1p mu V p) :
    W1p.value u =ᵐ[mu.restrict V] fun x => W1p.value (h.w1pCompL hp u) (Ψ x) := by
  filter_upwards [hΨ.ae_comp (h.value_w1pCompL_ae hp u),
    ae_restrict_mem V.isOpen.measurableSet] with x h1 hx
  rw [h1, hΦΨ hx]

/-- **Undoing a change of variables in `L^q` membership.** Let `Φ` be a change of variables from `U`
into `V`, and `Ψ` one of any order from `V` into `U` with `Φ ∘ Ψ = id` on `V`. If the value of
`u ∘ Φ` lies in `L^q(U)`, then that of `u ∈ W^{1,p}(V)` lies in `L^q(V)`, for any exponent `q`. -/
theorem IsChangeOfVariables.memLp_value_of_memLp_value_w1pCompL
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (hp : p ≠ ⊤) {Ψ : E → E} {j : ℕ} {L' c' : ℝ}
    (hΨ : IsChangeOfVariables j V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V) {u : W1p mu V p} {q : ℝ≥0∞}
    (hu : MemLp (W1p.value (h.w1pCompL hp u)) q (mu.restrict U)) :
    MemLp (W1p.value u) q (mu.restrict V) :=
  (hΨ.memLp_comp V.isOpen.measurableSet subset_rfl hΨ.mapsTo hu).ae_eq
    (h.value_ae_eq_value_w1pCompL_comp hp hΨ hΦΨ u).symm

/-- **Undoing a change of variables in a sup estimate.** Let `Φ` be a change of variables from `U`
into `V`, and `Ψ` one of any order from `V` into `U` with `Φ ∘ Ψ = id` on `V`. If
`|u ∘ Φ - v ∘ Φ| ≤ M` almost everywhere on `U`, then `|u - v| ≤ M` almost everywhere on `V`, for
`u, v ∈ W^{1,p}(V)`. -/
theorem IsChangeOfVariables.abs_value_sub_value_le_of_w1pCompL
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (hp : p ≠ ⊤) {Ψ : E → E} {j : ℕ} {L' c' : ℝ}
    (hΨ : IsChangeOfVariables j V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V) {u v : W1p mu V p} {M : ℝ}
    (huv : ∀ᵐ y ∂mu.restrict U,
      |W1p.value (h.w1pCompL hp u) y - W1p.value (h.w1pCompL hp v) y| ≤ M) :
    ∀ᵐ x ∂mu.restrict V, |W1p.value u x - W1p.value v x| ≤ M := by
  filter_upwards [hΨ.ae_comp huv, h.value_ae_eq_value_w1pCompL_comp hp hΨ hΦΨ u,
    h.value_ae_eq_value_w1pCompL_comp hp hΨ hΦΨ v] with x h1 h2 h3
  rwa [h2, h3]

/-- **The Hessian under a homothety.** For a homothety `Φ y = R y + a` and `1 ≤ p < ∞`, the weak
Hessian of `u ∘ Φ` is `D²(u ∘ Φ) = R² D²u ∘ Φ` almost everywhere on `U`. -/
theorem iteratedGradient_compL_smul_add_const_ae (hp : p ≠ ⊤) {R : ℝ} {a : E}
    (h : IsChangeOfVariables 2 U V (fun y => R • y + a) L c) (u : Wkp mu V p 2) :
    iteratedGradient 1 (compL h u) =ᵐ[mu.restrict U]
      fun y => R ^ 2 • iteratedGradient 1 u (R • y + a) := by
  filter_upwards [inner_iteratedGradient_compL_ae h hp u] with y hy
  refine ContinuousLinearMap.ext fun f => ext_inner_right ℝ fun g => ?_
  rw [hy, fderiv_smul_add_const]
  simp only [fderiv_fun_const, zero_apply, inner_zero_right,
    add_zero, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- **Undoing a change of variables.** Let `Ψ` be a change of variables of any order from `V ⊆ Ω`
into `U` with `Φ ∘ Ψ = id` on `V`. If the value of `w ∈ W^{k,p}(U)` is `u ∘ Φ` almost everywhere
on `U`, then every `w' ∈ W^{k,p}(V)` whose value is `w ∘ Ψ` almost everywhere on `V` has the value
of the restriction of `u` to `V`. -/
theorem value_eq_value_restrictL_of_ae_eq_comp {Omega : Opens E} {Ψ : E → E} {j : ℕ} {L' c' : ℝ}
    (hV : V ≤ Omega) (hΨ : IsChangeOfVariables j V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    {u : W1p mu Omega p} {w : Wkp mu U p k}
    (hw : value k w =ᵐ[mu.restrict U] fun y => W1p.value u (Φ y)) {w' : Wkp mu V p k}
    (hw' : value k w' =ᵐ[mu.restrict V] fun x => value k w (Ψ x)) :
    value k w' = W1p.value (W1p.restrictL hV u) := by
  refine Lp.ext ?_
  filter_upwards [hw', hΨ.ae_comp hw, W1p.value_restrictL_ae hV u,
    ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 hx
  rw [h1, h2, hΦΨ hx, h3]

/-- **Undoing a change of variables by precomposition.** Let `Ψ` be a change of variables of order
`k` from `V ⊆ Ω` into `U` with `Φ ∘ Ψ = id` on `V`. If the value of `w ∈ W^{k,p}(U)` is `u ∘ Φ`
almost everywhere on `U`, then the value of `w ∘ Ψ ∈ W^{k,p}(V)` is that of the restriction of `u`
to `V`. -/
theorem value_compL_eq_value_restrictL {Omega : Opens E} {Ψ : E → E} {L' c' : ℝ}
    (hV : V ≤ Omega) (hΨ : IsChangeOfVariables k V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    {u : W1p mu Omega p} {w : Wkp mu U p k}
    (hw : value k w =ᵐ[mu.restrict U] fun y => W1p.value u (Φ y)) :
    value k (compL hΨ w) = W1p.value (W1p.restrictL hV u) :=
  value_eq_value_restrictL_of_ae_eq_comp hV hΨ hΦΨ hw (value_compL_ae hΨ w)

/-- **Pulling `W^{k,p}` back from a straightened side.** Let `Φ` be a change of variables from `Ω'`
into `D ⊆ Ω`, and `Ψ` one of any order from `Ω ∩ V` into `Ω' ∩ V''` with `Φ ∘ Ψ = id` on `Ω ∩ V`.
If `u ∘ Φ` is the value of `w ∈ W^{k,p}(Ω' ∩ V'')`, then every `w' ∈ W^{k,p}(Ω ∩ V)` whose value is
`w ∘ Ψ` almost everywhere has the value of the restriction of `u` to `Ω ∩ V`. -/
theorem value_eq_value_restrictL_of_w1pCompL {Omega D V Ω' V'' : Opens E} {Ψ : E → E} {j : ℕ}
    {L' c' : ℝ} (hp : p ≠ ⊤) (hD : D ≤ Omega)
    (hΦ : IsChangeOfVariables 1 Ω' D Φ L c)
    (hΨ : IsChangeOfVariables j (Omega ⊓ V) (Ω' ⊓ V'') Ψ L' c')
    (hΦΨ : RightInvOn Ψ Φ (Omega ⊓ V : Opens E)) {u : W1p mu Omega p}
    {w : Wkp mu (Ω' ⊓ V'') p k}
    (hw : value k w =
      W1p.value (W1p.restrictL inf_le_left (hΦ.w1pCompL hp (W1p.restrictL hD u))))
    {w' : Wkp mu (Omega ⊓ V) p k}
    (hw' : value k w' =ᵐ[mu.restrict (Omega ⊓ V : Opens E)] fun x => value k w (Ψ x)) :
    value k w' = W1p.value (W1p.restrictL inf_le_left u) := by
  refine value_eq_value_restrictL_of_ae_eq_comp inf_le_left hΨ hΦΨ ?_ hw'
  have hΩ'V : ((Ω' ⊓ V'' : Opens E) : Set E) ⊆ Ω' := fun x hx => hx.1
  rw [hw]
  filter_upwards [W1p.value_restrictL_ae (mu := mu) (p := p) (inf_le_left : Ω' ⊓ V'' ≤ Ω') _,
    ae_restrict_of_ae_restrict_of_subset hΩ'V
      (hΦ.value_w1pCompL_ae hp (W1p.restrictL hD u)),
    ae_restrict_of_ae_restrict_of_subset hΩ'V
      (hΦ.ae_comp (W1p.value_restrictL_ae hD u))] with x h1 h2 h3
  rw [h1, h2, h3]

/-- **Zero boundary values along a straightening chart.** Let `Φ` be a change of variables of order
one from `Ω'` into `Ω ∩ O`, with continuous left inverse `Ψ` mapping `Ω ∩ O` into `Ω'`, and let
`Φ` be continuous on an open `U''` that it maps into `O`. If `χ u ∈ W₀^{1,p}(Ω)` for every smooth
`χ` compactly supported in `O`, then `ψ v ∈ W₀^{1,p}(Ω')` for every `v ∈ W^{2,p}(Ω')` with value
`u ∘ Φ` and every smooth `ψ` compactly supported in `U''`. This is
`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_w1pCompL` for the first-order
part of `u ∈ W^{2,p}(Ω)`. -/
theorem IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq {Omega O Ω' U'' : Opens E}
    {Ψ : E → E} (hΦ : IsChangeOfVariables 1 Ω' (Omega ⊓ O) Φ L c) (hp : p ≠ ⊤)
    (hΦc : ContinuousOn Φ U'') (hΦU'' : MapsTo Φ U'' O) (hΨc : ContinuousOn Ψ (Omega ⊓ O : Opens E))
    (hΨmaps : MapsTo Ψ (Omega ⊓ O : Opens E) Ω') (hΨΦ : LeftInvOn Ψ Φ Ω') {u : Wkp mu Omega p 2}
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∃ w : W1p0 mu Omega p,
        W1p.value (w : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => χ x * value 2 u x)
    {v : Wkp mu Ω' p 2} (hv : value 2 v =ᵐ[mu.restrict Ω'] fun x => value 2 u (Φ x))
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U'') :
    ∃ w : W1p0 mu Ω' p, W1p.value (w : W1p mu Ω' p) =ᵐ[mu.restrict Ω']
      fun x => ψ x * value 2 v x := by
  obtain ⟨w, hw⟩ := hΦ.exists_w1p0_value_ae_eq_mul_value_w1pCompL hp hΦc hΨc hΨmaps hΨΦ hΦU''
    (u := lowerOrder 1 u) (fun χ hχ hχc hχs => by
      simpa only [value_lowerOrder_one] using hu0 χ hχ hχc hχs) ψ hψ hψc hψs
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [hΦ.value_w1pCompL_ae hp (W1p.restrictL inf_le_left (lowerOrder 1 u)),
    hΦ.ae_comp (W1p.value_restrictL_ae inf_le_left (lowerOrder 1 u)), hv] with x h1 h2 h3
  rw [h1, h2, h3, value_lowerOrder_one]

/-- **Zero boundary values along a straightening chart of order two.** Let `Φ` be a change of
variables of order two from `Ω'` into `Ω ∩ O`, with continuous left inverse `Ψ` mapping `Ω ∩ O`
into `Ω'`, and let `Φ` be continuous on an open `U''` that it maps into `O`. If
`χ u ∈ W₀^{1,p}(Ω)` for every smooth `χ` compactly supported in `O`, then
`ψ (u ∘ Φ) ∈ W₀^{1,p}(Ω')` for every smooth `ψ` compactly supported in `U''`. This is
`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq` for
`TauCeti.Wkp.compL`. -/
theorem IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_compL {Omega O Ω' U'' : Opens E}
    {Ψ : E → E} (hΦ : IsChangeOfVariables 2 Ω' (Omega ⊓ O) Φ L c) (hp : p ≠ ⊤)
    (hΦc : ContinuousOn Φ U'') (hΦU'' : MapsTo Φ U'' O) (hΨc : ContinuousOn Ψ (Omega ⊓ O : Opens E))
    (hΨmaps : MapsTo Ψ (Omega ⊓ O : Opens E) Ω') (hΨΦ : LeftInvOn Ψ Φ Ω') {u : Wkp mu Omega p 2}
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∃ w : W1p0 mu Omega p,
        W1p.value (w : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => χ x * value 2 u x)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U'') :
    ∃ w : W1p0 mu Ω' p, W1p.value (w : W1p mu Ω' p) =ᵐ[mu.restrict Ω']
      fun x => ψ x * value 2 (compL hΦ (restrictL inf_le_left 2 u)) x := by
  refine (hΦ.mono one_le_two).exists_w1p0_value_ae_eq_mul_value_of_ae_eq hp hΦc hΦU'' hΨc hΨmaps
    hΨΦ hu0 ?_ ψ hψ hψc hψs
  filter_upwards [value_compL_ae hΦ (restrictL inf_le_left 2 u),
    hΦ.ae_comp (value_restrictL_ae inf_le_left 2 u)] with x h1 h2
  rw [h1, h2]

end TauCeti.Wkp
