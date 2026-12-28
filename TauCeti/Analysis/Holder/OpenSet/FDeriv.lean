/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# The derivative on `C^{k,α}(Ω)`

For an open set `Ω` of a real normed space `E`, the Fréchet derivative `f ↦ Df` maps
`C^{k+1,α}(Ω, F)` to `C^{k,α}(Ω, E →L[ℝ] F)` with operator norm at most one
(`TauCeti.CkHolderSpaceOn.fderivL`): the derivative fields of `Df` are those of `f` of positive
order, with the last variable separated (`TauCeti.CkHolderSpaceOn.iteratedFDeriv_fderivL`). This is
the counterpart on open sets of `TauCeti.CkHolderSpace.fderivL` on the whole space.

Conversely the `C^{k+1,α}(Ω)` norm is recovered from the derivative:

`‖f‖_{C^{k+1,α}(Ω)} = sup_Ω ‖f‖ + ‖Df‖_{C^{k,α}(Ω)}`

(`TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`), since the
norm is the sum of the supremum norms of the derivative fields and the Hölder seminorm of the top
one. So for a coefficient `Z` the operator `f ↦ Df + Z f`, such as a connection read in a chart,
controls the `C^{k+1,α}` norm once its lower order part is controlled.

## Main declarations

* `TauCeti.CkHolderSpaceOn.fderivL`: the derivative `C^{k+1,α}(Ω, F) → C^{k,α}(Ω, E →L[ℝ] F)`,
  with `TauCeti.CkHolderSpaceOn.fderivL_apply` and the bound
  `TauCeti.CkHolderSpaceOn.norm_fderivL_le_one`.
* `TauCeti.CkHolderSpaceOn.secondFDerivL`: the second derivative
  `C^{k+2,α}(Ω, F) → C^{k,α}(Ω, E →L[ℝ] E →L[ℝ] F)`, with
  `TauCeti.CkHolderSpaceOn.secondFDerivL_apply` and the bound
  `TauCeti.CkHolderSpaceOn.norm_secondFDerivL_le_one`.
* `TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`: the norm of
  `f` is the supremum norm of `f` plus the norm of its derivative.
* `TauCeti.CkHolderSpaceOn.exists_apply_eq_of_forall_fderiv_eq`: a bounded differentiable function
  whose derivative is in `C^{k,α}(Ω)` is in `C^{k+1,α}(Ω)`.
* `TauCeti.CkHolderSpaceOn.exists_apply_eq_of_norm_fderiv_le`: on a convex open set, a bounded
  function with bounded derivative is in `C^{0,α}(Ω)`, with a bound on its norm.
-/

public section

noncomputable section

namespace TauCeti

open TopologicalSpace
open scoped NNReal

namespace CkHolderSpaceOn

variable {k : ℕ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated derivatives of `Df` are the derivative fields of `f` of one order more, with the
last variable separated. -/
private theorem iteratedFDeriv_fderiv_extend (f : CkHolderSpaceOn (k + 1) α Ω F)
    (i : Fin (k + 1)) (x : Ω) :
    _root_.iteratedFDeriv ℝ i (fderiv ℝ f.extend) x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) := by
  rw [← f.iteratedFDeriv_extend]
  -- `i.succ` is `i + 1` by definition; unfold the top derivative through `fderiv`.
  exact ((continuousMultilinearCurryRightEquiv' ℝ i E F).apply_symm_apply _).symm.trans
    (congrArg _ iteratedFDeriv_succ_eq_comp_right.symm)

/-- The `k`-th derivative of `Df` on `Ω` is the top derivative field of `f`, with the last
variable separated. -/
private theorem iteratedFDeriv_fderiv_extend_last (f : CkHolderSpaceOn (k + 1) α Ω F) :
    (fun x : Ω ↦ _root_.iteratedFDeriv ℝ k (fderiv ℝ f.extend) x) =
      continuousMultilinearCurryRightEquiv' ℝ k E F ∘
        (f.iteratedFDeriv (Fin.last (k + 1)) : Ω → E [×k + 1]→L[ℝ] F) :=
  -- `(Fin.last k).succ` is `Fin.last (k + 1)` by definition.
  funext fun x ↦ iteratedFDeriv_fderiv_extend f (Fin.last k) x

/-- The derivative of `f ∈ C^{k+1,α}(Ω)` as an element of `C^{k,α}(Ω)`; `fderivL` is its bundled
form. -/
private def fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) :
    CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  ofContDiffOn (fderiv ℝ f.extend)
    (f.contDiffOn_extend.fderiv_of_isOpen Ω.isOpen (by norm_cast))
    (fun i hi ↦ ⟨‖f‖, fun x ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact f.norm_iteratedFDeriv_extend_le (by omega) x⟩)
    (by
      rw [iteratedFDeriv_fderiv_extend_last]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.holderWith_comp_iff.mpr
        f.memHolder_iteratedFDeriv.holderWith).memHolder)

private theorem fderivAux_apply (f : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    fderivAux f x = fderiv ℝ f.extend x := by
  rw [fderivAux, ofContDiffOn_apply]

private theorem iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) (i : Fin (k + 1))
    (x : Ω) :
    (fderivAux f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) := by
  rw [fderivAux, iteratedFDeriv_ofContDiffOn, iteratedFDeriv_fderiv_extend]

/-- The derivative fields of `Df` have the supremum norms of the fields of `f` of one order more. -/
private theorem norm_iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F)
    (i : Fin (k + 1)) :
    ‖(fderivAux f).iteratedFDeriv i‖ = ‖f.iteratedFDeriv i.succ‖ := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,
    BoundedContinuousFunction.norm_eq_iSup_norm (f.iteratedFDeriv i.succ)]
  congr 1 with x
  rw [iteratedFDeriv_fderivAux, LinearIsometryEquiv.norm_map]

/-- The top derivative field of `Df` has the Hölder seminorm of the top field of `f`. -/
private theorem nnHolderNorm_iteratedFDeriv_fderivAux (f : CkHolderSpaceOn (k + 1) α Ω F) :
    nnHolderNorm α ((fderivAux f).iteratedFDeriv (Fin.last k) :
        Ω → E [×k]→L[ℝ] (E →L[ℝ] F)) =
      nnHolderNorm α (f.iteratedFDeriv (Fin.last (k + 1)) : Ω → E [×k + 1]→L[ℝ] F) := by
  have h : ((fderivAux f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] (E →L[ℝ] F)) =
      fun x : Ω ↦ _root_.iteratedFDeriv ℝ k (fderiv ℝ f.extend) x := by
    ext1 x
    -- The order `Fin.last k` of the field is `k` by definition.
    exact iteratedFDeriv_ofContDiffOn _ _ _ _ (Fin.last k) x
  rw [h, iteratedFDeriv_fderiv_extend_last, nnHolderNorm, nnHolderNorm,
    (continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.eHolderNorm_comp]

/-- The norm of `f` is the supremum norm of its order-zero field plus the norm of `Df`. -/
private theorem norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    ‖f‖ = ‖f.iteratedFDeriv 0‖ + ‖fderivAux f‖ := by
  rw [norm_eq f, norm_eq (fderivAux f), nnHolderNorm_iteratedFDeriv_fderivAux,
    Fin.sum_univ_succ (f := fun i ↦ ‖f.iteratedFDeriv i‖)]
  simp only [norm_iteratedFDeriv_fderivAux]
  ring

variable (k α Ω F) in
/-- **The derivative** `f ↦ Df` from `C^{k+1,α}(Ω, F)` to `C^{k,α}(Ω, E →L[ℝ] F)` on an open set
`Ω`, a continuous linear map of norm at most one: the derivative fields of `Df` are those of `f` of
positive order. -/
def fderivL : CkHolderSpaceOn (k + 1) α Ω F →L[ℝ] CkHolderSpaceOn k α Ω (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fderivAux
      map_add' f g := ext fun x ↦ by
        rw [fderivAux_apply, coe_add, Pi.add_apply, fderivAux_apply, fderivAux_apply,
          extend_add]
        exact fderiv_add (f.differentiableAt_extend x.property)
          (g.differentiableAt_extend x.property)
      map_smul' c f := ext fun x ↦ by
        rw [fderivAux_apply, coe_smul, Pi.smul_apply, fderivAux_apply, extend_smul,
          RingHom.id_apply]
        exact fderiv_const_smul (f.differentiableAt_extend x.property) c }
    1 fun f ↦ by
      rw [one_mul, norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux f]
      exact le_add_of_nonneg_left (norm_nonneg (f.iteratedFDeriv 0))

/-- The values of `fderivL f` are the Fréchet derivatives of the extension by zero `f.extend`; see
`fderivL_apply_eq_fderiv` for any function agreeing with `f` on `Ω`. -/
@[simp]
theorem fderivL_apply (f : CkHolderSpaceOn (k + 1) α Ω F) (x : Ω) :
    fderivL k α Ω F f x = fderiv ℝ f.extend x :=
  fderivAux_apply f x

/-- The values of `fderivL f` are the Fréchet derivatives of every function `g` on `E` agreeing
with `f` on `Ω`. -/
theorem fderivL_apply_eq_fderiv (f : CkHolderSpaceOn (k + 1) α Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x = f x) (x : Ω) : fderivL k α Ω F f x = fderiv ℝ g x := by
  rw [fderivL_apply]
  refine (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds x.property) fun y hy ↦ ?_).fderiv_eq
  rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩]

variable (k α Ω F) in
/-- The second Fréchet derivative, with values in curried continuous bilinear maps. -/
def secondFDerivL : CkHolderSpaceOn (k + 2) α Ω F →L[ℝ]
    CkHolderSpaceOn k α Ω (E →L[ℝ] E →L[ℝ] F) :=
  fderivL k α Ω (E →L[ℝ] F) ∘L fderivL (k + 1) α Ω F

/-- In the domain, the second derivative agrees with the second derivative of the extension. -/
@[simp]
theorem secondFDerivL_apply (u : CkHolderSpaceOn (k + 2) α Ω F) (x : Ω) :
    secondFDerivL k α Ω F u x = fderiv ℝ (fderiv ℝ u.extend) x := by
  rw [secondFDerivL, ContinuousLinearMap.comp_apply]
  exact fderivL_apply_eq_fderiv _ (fun y ↦ (fderivL_apply u y).symm) x

/-- The derivative fields of `fderivL f` are those of `f` of one order more, with the last
variable separated. -/
@[simp]
theorem iteratedFDeriv_fderivL (f : CkHolderSpaceOn (k + 1) α Ω F) (i : Fin (k + 1)) (x : Ω) :
    (fderivL k α Ω F f).iteratedFDeriv i x =
      continuousMultilinearCurryRightEquiv' ℝ i E F (f.iteratedFDeriv i.succ x) :=
  iteratedFDeriv_fderivAux f i x

/-- The derivative has operator norm at most one. -/
theorem norm_fderivL_le_one : ‖fderivL k α Ω F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The second derivative has operator norm at most one. -/
theorem norm_secondFDerivL_le_one : ‖secondFDerivL k α Ω F‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_fderivL_le_one).trans norm_fderivL_le_one)

/-- **The norm through the derivative.** The `C^{k+1,α}(Ω)` norm of `f` is the supremum norm of
`f` plus the `C^{k,α}(Ω)` norm of its derivative `Df`. -/
theorem norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL
    (f : CkHolderSpaceOn (k + 1) α Ω F) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + ‖fderivL k α Ω F f‖ := by
  rw [norm_toBoundedContinuousFunction]
  exact norm_eq_norm_iteratedFDeriv_zero_add_norm_fderivAux f

/-- **Regularity from the derivative.** A bounded differentiable function on `Ω` whose derivative
agrees with an element of `C^{k,α}(Ω, E →L[ℝ] F)` agrees with an element of `C^{k+1,α}(Ω, F)`. -/
theorem exists_apply_eq_of_forall_fderiv_eq {g : E → F} (hg : DifferentiableOn ℝ g Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖g x‖ ≤ C) (f' : CkHolderSpaceOn k α Ω (E →L[ℝ] F))
    (hf' : ∀ x : Ω, fderiv ℝ g x = f' x) :
    ∃ f : CkHolderSpaceOn (k + 1) α Ω F, ∀ x : Ω, f x = g x := by
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) g Ω := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
    exact ⟨hg, by simp, f'.contDiffOn hf'⟩
  refine ⟨ofContDiffOn g hcd (fun i hi ↦ ?_) ?_, ofContDiffOn_apply g hcd _ _⟩
  · cases i with
    | zero => exact ⟨C, fun x ↦ by simpa using hC x x.property⟩
    | succ i =>
      exact ⟨‖f'‖, fun x ↦ by
        rw [← norm_iteratedFDeriv_fderiv]
        exact f'.norm_iteratedFDeriv_apply_le hf' (by omega) x⟩
  · refine ⟨nnHolderNorm α (f'.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] (E →L[ℝ] F)),
      fun x y ↦ ?_⟩
    have h (z : Ω) : continuousMultilinearCurryRightEquiv' ℝ k E F
        (_root_.iteratedFDeriv ℝ (k + 1) g z) = _root_.iteratedFDeriv ℝ k (fderiv ℝ g) z :=
      ((continuousMultilinearCurryRightEquiv' ℝ k E F).apply_symm_apply _).symm.trans
        (congrArg _ iteratedFDeriv_succ_eq_comp_right.symm) |>.symm
    rw [← (continuousMultilinearCurryRightEquiv' ℝ k E F).isometry.edist_eq, h, h]
    exact f'.holderOnWith_iteratedFDeriv hf' x x.property y y.property

/-- **Hölder regularity from bounds on the function and its derivative.** On a convex open set and
for `α ≤ 1`, a differentiable function bounded by `N₀`, with derivative bounded by `N₁`, agrees with
an element of `C^{0,α}(Ω)` of norm at most `3 N₀ + N₁`. -/
theorem exists_apply_eq_of_norm_fderiv_le (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)
    {g : E → F} (hg : DifferentiableOn ℝ g Ω) {N₀ N₁ : ℝ≥0} (h₀ : ∀ x ∈ Ω, ‖g x‖ ≤ N₀)
    (h₁ : ∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ N₁) :
    ∃ f : CkHolderSpaceOn 0 α Ω F, (∀ x : Ω, f x = g x) ∧ ‖f‖ ≤ 3 * N₀ + N₁ := by
  have hL : LipschitzOnWith N₁ g Ω := hconv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ hg.differentiableAt (Ω.isOpen.mem_nhds hx)) h₁
  have hH := holderOnWith_iteratedFDeriv_zero_iff.2 (hL.holderOnWith_of_norm_le h₀ hα)
  have hH' : HolderWith (N₁ + 2 * N₀) α fun x : Ω ↦ _root_.iteratedFDeriv ℝ 0 g x :=
    fun x y ↦ hH x x.property y y.property
  have hb (i) (hi : i ≤ 0) (x : Ω) : ‖_root_.iteratedFDeriv ℝ i g x‖ ≤ N₀ := by
    obtain rfl := Nat.le_zero.1 hi
    simpa using h₀ x x.property
  refine ⟨ofContDiffOn g (by exact_mod_cast contDiffOn_zero.2 hg.continuousOn)
    (fun i hi ↦ ⟨N₀, hb i hi⟩) hH'.memHolder, ofContDiffOn_apply _ _ _ _, ?_⟩
  refine (norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith (M := fun _ ↦ N₀)
    (fun _ ↦ N₀.coe_nonneg) (fun i x ↦ ?_) (K := N₁ + 2 * N₀) fun x y ↦ ?_).trans_eq ?_
  · rw [iteratedFDeriv_ofContDiffOn]
    exact hb i (Nat.lt_succ_iff.1 i.isLt) x
  · rw [iteratedFDeriv_ofContDiffOn, iteratedFDeriv_ofContDiffOn]
    exact hH' x y
  · push_cast [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring

end CkHolderSpaceOn

end TauCeti
