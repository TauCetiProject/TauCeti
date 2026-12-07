/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier

/-!
# Laurent operators on circle `L²`

A *Laurent operator* is multiplication by an essentially bounded symbol on `L²` of the circle;
in the Fourier basis `e_n = exp (2πinx/T)` it has the bi-infinite Toeplitz matrix of the Fourier
coefficients of its symbol. Concretely, `⟪e_m, e_n b⟫ = b̂(m - n)` for every `b ∈ L²`
(`TauCeti.inner_fourierBasis_multiplicationOperator_fourierLp`). This file characterizes Laurent
operators in two ways.

* `TauCeti.eLpNorm_top_le_of_forall_mem_span_fourier`: the **multiplier criterion**. If a
  function `a` satisfies `‖a q‖_p ≤ C ‖q‖_p` for every trigonometric polynomial `q`, for some
  `1 ≤ p ≤ ∞`, then `a` is essentially bounded with `‖a‖∞ ≤ C`. No integrability or measurability
  of `a` is assumed.
* `TauCeti.commute_multiplicationOperator_fourierLp_one_iff`: a bounded operator on circle `L²`
  commutes with the bilateral shift, multiplication by `e_1`, if and only if it is the
  multiplication operator of an essentially bounded symbol.

For the second statement, an operator `W` commuting with the bilateral shift sends `e_n` to
`e_n b` with `b = W e_0` (`TauCeti.apply_fourierBasis_of_commute`), hence sends every
trigonometric polynomial `q` to `b q` (`TauCeti.coeFn_apply_toLp_of_commute`). Since
`‖b q‖₂ ≤ ‖W‖ ‖q‖₂`, the multiplier criterion makes `b` essentially bounded, and `W` agrees
with multiplication by `b` on the dense span of the Fourier basis.

These are the characterizations of bounded Laurent matrices through which Toeplitz operators on
the Hardy space are recognized, as in the Brown–Halmos theorem. See A. Brown and P. R. Halmos,
*Algebraic properties of Toeplitz operators*, J. Reine Angew. Math. 213 (1964), and
A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, second edition, §2.
-/

public section

open MeasureTheory AddCircle Set Submodule
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- **Multiplier criterion on the circle.** If multiplication by a function `a` on the circle
satisfies `‖a q‖_p ≤ C ‖q‖_p` for every trigonometric polynomial `q`, for some exponent
`1 ≤ p ≤ ∞`, then `a` is essentially bounded by `C`. -/
theorem eLpNorm_top_le_of_forall_mem_span_fourier {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : AddCircle T → ℂ} {C : ℝ≥0∞}
    (h : ∀ q ∈ span ℂ (range (AddCircle.fourier (T := T))),
      eLpNorm (a * ⇑q) p haarAddCircle ≤ C * eLpNorm (⇑q) p haarAddCircle) :
    eLpNorm a ∞ haarAddCircle ≤ C := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- For `p = ∞` the constant trigonometric polynomial `e_0 = 1` already gives the bound.
    have h1 : ⇑(AddCircle.fourier (T := T) 0) = 1 := funext fun _ ↦ AddCircle.fourier_zero
    have h0 := h _ (subset_span ⟨0, rfl⟩)
    rw [h1, mul_one] at h0
    simpa [Pi.one_def, eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne _)] using h0
  refine eLpNorm_top_le_of_dense_of_eLpNorm_mul_le (p := p)
    (D := span ℂ (range (AddCircle.fourierLp (T := T) p)))
    (dense_iff_topologicalClosure_eq_top.2 (AddCircle.span_fourierLp_closure_eq_top hp)) fun f hf ↦
        ?_
  -- The Fourier monomials in `Lᵖ` are the images of the continuous ones; `fourierLp` is an
  -- abbreviation for `ContinuousMap.toLp` applied to `fourier`, which closes the goal by `rfl`.
  have hspan : span ℂ (range (AddCircle.fourierLp (T := T) p)) =
      (span ℂ (range (AddCircle.fourier (T := T)))).map
        (ContinuousMap.toLp (E := ℂ) (α := AddCircle T) p haarAddCircle ℂ).toLinearMap := by
    rw [map_span, ← range_comp]
    rfl
  rw [hspan] at hf
  obtain ⟨q, hq, rfl⟩ := hf
  have hae := ContinuousMap.coeFn_toLp (E := ℂ) (p := p) (𝕜 := ℂ) haarAddCircle q
  rw [ContinuousLinearMap.coe_coe, eLpNorm_congr_ae hae,
    eLpNorm_congr_ae (Filter.EventuallyEq.rfl.mul hae)]
  exact h q hq

/-- The matrix coefficient `⟪e_m, e_n b⟫` of multiplication by the Fourier monomial `e_n` is the
Fourier coefficient `b̂(m - n)`. -/
theorem inner_fourierBasis_multiplicationOperator_fourierLp (b : Lp ℂ 2 (haarAddCircle (T := T)))
    (m n : ℤ) :
    ⟪AddCircle.fourierBasis (T := T) m,
        Lp.multiplicationOperator (AddCircle.fourierLp (T := T) ∞ n) b⟫_ℂ =
      AddCircle.fourierCoeff b (m - n) := by
  rw [inner_fourierBasis_left, Lp.multiplicationOperator_apply,
    fourierCoeff_fourierLp_smul]

/-- An operator on circle `L²` commuting with the bilateral shift, multiplication by `e_1`, sends
each Fourier mode `e_n` to `e_n b`, where `b = W e_0`. -/
theorem apply_fourierBasis_of_commute
    {W : Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T))}
    (hW : Commute W (Lp.multiplicationOperator (AddCircle.fourierLp (T := T) ∞ 1))) (n : ℤ) :
    W (AddCircle.fourierBasis n) =
      AddCircle.fourierLp (T := T) ∞ n • W (AddCircle.fourierBasis 0) := by
  set U := Lp.multiplicationOperator (E := ℂ) (p := 2) (AddCircle.fourierLp (T := T) ∞ 1)
  have hU (f : Lp ℂ 2 (haarAddCircle (T := T))) : U f = AddCircle.fourierLp (T := T) ∞ 1 • f :=
    Lp.multiplicationOperator_apply _ f
  have hU_inj : Function.Injective U :=
    (AddMonoidHomClass.isometry_of_norm U
      (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        (ae_norm_fourierLp_eq_one ∞ 1))).injective
  -- `W` commutes with the shift `U`, which raises Fourier indices by one.
  have hWU (f : Lp ℂ 2 (haarAddCircle (T := T))) : W (U f) = U (W f) :=
    DFunLike.congr_fun hW.eq f
  have hU_basis (n : ℤ) : U (AddCircle.fourierBasis n) = AddCircle.fourierBasis (n + 1) := by
    rw [hU, fourierLp_smul_fourierBasis, add_comm]
  have hU_smul (n : ℤ) (f : Lp ℂ 2 (haarAddCircle (T := T))) :
      U (AddCircle.fourierLp (T := T) ∞ n • f) = AddCircle.fourierLp (T := T) ∞ (n + 1) • f := by
    rw [hU, fourierLp_smul_fourierLp_smul, add_comm]
  induction n using Int.induction_on with
  | zero =>
    apply Lp.ext
    filter_upwards [coeFn_fourierLp_smul 0 (W (AddCircle.fourierBasis 0))] with x h
    rw [h, AddCircle.fourier_zero, one_mul]
  | succ n ih =>
    calc W (AddCircle.fourierBasis (n + 1)) = U (W (AddCircle.fourierBasis n)) := by rw [←
        hU_basis, hWU]
      _ = AddCircle.fourierLp (T := T) ∞ (n + 1) • W (AddCircle.fourierBasis 0) := by rw [ih,
          hU_smul]
  | pred n ih =>
    apply hU_inj
    calc U (W (AddCircle.fourierBasis (-n - 1))) = W (AddCircle.fourierBasis (-n)) := by
          rw [← hWU, hU_basis, sub_add_cancel]
      _ = U (AddCircle.fourierLp (T := T) ∞ (-n - 1) • W (AddCircle.fourierBasis 0)) := by
          rw [ih, hU_smul, sub_add_cancel]

/-- An operator on circle `L²` commuting with the bilateral shift, multiplication by `e_1`,
multiplies every trigonometric polynomial `q` by `b = W e_0`. -/
theorem coeFn_apply_toLp_of_commute
    {W : Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T))}
    (hW : Commute W (Lp.multiplicationOperator (AddCircle.fourierLp (T := T) ∞ 1)))
    {q : C(AddCircle T, ℂ)} (hq : q ∈ span ℂ (range (AddCircle.fourier (T := T)))) :
    ⇑(W (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ q)) =ᵐ[haarAddCircle]
      ⇑(W (AddCircle.fourierBasis 0)) * ⇑q := by
  induction hq using span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    have hn : ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (AddCircle.fourier (T := T) n) =
        AddCircle.fourierBasis n := by
      rw [AddCircle.coe_fourierBasis]
    rw [hn, apply_fourierBasis_of_commute hW]
    filter_upwards [coeFn_fourierLp_smul n (W (AddCircle.fourierBasis 0))] with x h
    rw [h, Pi.mul_apply, mul_comm]
  | zero =>
    rw [map_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (haarAddCircle (T := T))] with x hx
    rw [hx, Pi.zero_apply, Pi.mul_apply, zero_apply, mul_zero]
  | add q r _ _ hq hr =>
    rw [map_add, map_add]
    filter_upwards [Lp.coeFn_add (W (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ q))
      (W (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ r)), hq, hr] with x h hqx hrx
    rw [h, Pi.add_apply, hqx, hrx]
    simp only [Pi.mul_apply, add_apply, mul_add]
  | smul c q _ hq =>
    rw [map_smul, map_smul]
    filter_upwards [Lp.coeFn_smul c (W (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ q)),
      hq] with x h hqx
    rw [h, Pi.smul_apply, hqx]
    simp only [Pi.mul_apply, smul_apply, smul_eq_mul, mul_left_comm]

/-- **Commutant of the bilateral shift.** A bounded operator on circle `L²` commutes with the
bilateral shift, multiplication by the Fourier monomial `e_1`, if and only if it is
multiplication by an essentially bounded symbol. -/
theorem commute_multiplicationOperator_fourierLp_one_iff
    {W : Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T))} :
    Commute W (Lp.multiplicationOperator (AddCircle.fourierLp (T := T) ∞ 1)) ↔
      ∃ a : Lp ℂ ∞ (haarAddCircle (T := T)), W = Lp.multiplicationOperator a := by
  refine ⟨fun hW ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ Lp.commute_multiplicationOperator a _⟩
  set b := W (AddCircle.fourierBasis 0)
  -- The multiplier criterion makes `b` essentially bounded by `‖W‖`.
  have hb : eLpNorm (⇑b) ∞ haarAddCircle ≤ ‖W‖ₑ := by
    refine eLpNorm_top_le_of_forall_mem_span_fourier (p := 2) fun q hq ↦ ?_
    rw [← eLpNorm_congr_ae (coeFn_apply_toLp_of_commute hW hq), ← Lp.eNorm_def,
      ← eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) haarAddCircle q),
      ← Lp.eNorm_def]
    exact W.le_opENorm _
  have hb_mem : MemLp (⇑b) ∞ haarAddCircle :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2 (hb.trans_lt eNorm_lt_top)
  -- `W` agrees with multiplication by `b` on the Fourier basis, whose span is dense.
  refine ⟨hb_mem.toLp b, ContinuousLinearMap.ext_on
    (dense_iff_topologicalClosure_eq_top.2 (AddCircle.fourierBasis (T := T)).dense_span) ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [apply_fourierBasis_of_commute hW, Lp.multiplicationOperator_apply]
  apply Lp.ext
  filter_upwards [coeFn_fourierLp_smul n b,
    Lp.coeFn_lpSMul (r := 2) (hb_mem.toLp b) (AddCircle.fourierBasis n), hb_mem.coeFn_toLp,
    AddCircle.coeFn_fourierLp (T := T) 2 n] with x h₁ h₂ hbx hn
  rw [h₁, h₂, Pi.smul_apply', hbx, AddCircle.coe_fourierBasis, hn, smul_eq_mul, mul_comm]

end TauCeti
