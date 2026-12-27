/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Marginals of a density of `N` variables over its first `s` variables

For a density `W : (Fin N → α) → ℝ≥0∞` and `s ≤ N`, the marginal of order `s` is the function

`W^{(s)}(x_1, …, x_s) = ∫ W(x_1, …, x_s, y_1, …, y_{N − s}) dμ(y_1) ⋯ dμ(y_{N − s})`

of the first `s` variables (`TauCeti.finMarginal`). It differs from Mathlib's marginal
`∫⋯∫⁻_s, W ∂μ` (`MeasureTheory.lmarginal`) in its type: that one is again a function on
`Fin N → α`, which does not depend on the integrated variables, while the marginals of the
`N`-particle densities of kinetic theory are densities of `s` particles.

## Main definitions

* `TauCeti.finMarginal`: the marginal of order `s`.

## Main results

* `TauCeti.finMarginal_mono`, `TauCeti.finMarginal_const_mul`: monotonicity and constant factors.
* `TauCeti.finMarginal_self`, `TauCeti.finMarginal_zero`: the marginal of order `N` is `W`, and
  the marginal of order `0` is `∫ W`.
* `TauCeti.finMarginal_eq_lintegral_finMarginal_succ`: the marginal of order `s < N` is the integral
  of the marginal of order `s + 1` over its last variable.
* `TauCeti.lintegral_finMarginal_mul`: `∫ W^{(s)} h = ∫ W(x) h(x_1, …, x_s) dx`; in particular
  every marginal has the integral of `W`.
* `TauCeti.finMarginal_comp_perm`: the marginals of a symmetric density are symmetric.
* `TauCeti.finMarginal_prod`: the marginals of a product density.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.2, (4.2.2) and (4.2.3).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {N s m : ℕ}

/-- The **marginal of order `s`** of a density `W` of `N` variables: the integral of
`W(x_1, …, x_s, y_1, …, y_{N − s})` over `y_1, …, y_{N − s}`. -/
noncomputable def finMarginal (μ : Measure α) (hs : s ≤ N) (W : (Fin N → α) → ℝ≥0∞)
    (x : Fin s → α) : ℝ≥0∞ :=
  ∫⁻ y : Fin (N - s) → α, W (Fin.append x y ∘ Fin.cast (Nat.add_sub_of_le hs).symm)
    ∂Measure.pi fun _ ↦ μ

/-- The marginal of order `s` of a density of `N = s + m` variables, as an integral over `m`
variables. -/
theorem finMarginal_eq_lintegral (μ : Measure α) (hs : s ≤ N) (W : (Fin N → α) → ℝ≥0∞)
    (h : N = s + m) (x : Fin s → α) :
    finMarginal μ hs W x =
      ∫⁻ y : Fin m → α, W (Fin.append x y ∘ Fin.cast h) ∂Measure.pi fun _ ↦ μ := by
  obtain rfl : m = N - s := by omega
  rw [finMarginal]

/-- For `N = s + m` the marginal of order `s` is the integral of `W(x_1, …, x_s, y_1, …, y_m)` over
`y_1, …, y_m`. -/
theorem finMarginal_eq_lintegral_append (μ : Measure α) (hs : s ≤ s + m)
    (W : (Fin (s + m) → α) → ℝ≥0∞) (x : Fin s → α) :
    finMarginal μ hs W x = ∫⁻ y : Fin m → α, W (Fin.append x y) ∂Measure.pi fun _ ↦ μ := by
  simp only [finMarginal_eq_lintegral μ hs W rfl, Fin.cast_refl, Function.comp_id]

variable {μ : Measure α} {W W' : (Fin N → α) → ℝ≥0∞}

/-- The marginals are monotone in the density. -/
@[gcongr]
theorem finMarginal_mono {hs : s ≤ N} (h : W ≤ W') : finMarginal μ hs W ≤ finMarginal μ hs W' :=
  fun _ ↦ lintegral_mono fun _ ↦ h _

/-- A constant factor of a measurable density is a factor of its marginals. -/
theorem finMarginal_const_mul (c : ℝ≥0∞) (hW : Measurable W) (hs : s ≤ N) (x : Fin s → α) :
    finMarginal μ hs (fun z ↦ c * W z) x = c * finMarginal μ hs W x :=
  lintegral_const_mul c (hW.comp (.of_eval fun i ↦ by
    simp only [Function.comp_apply]
    generalize Fin.cast (Nat.add_sub_of_le hs).symm i = k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · simp
    · simpa using measurable_pi_apply j))

/-- A finite constant factor of a density is a factor of its marginals. -/
theorem finMarginal_const_mul' {c : ℝ≥0∞} (hc : c ≠ ∞) (hs : s ≤ N) (x : Fin s → α) :
    finMarginal μ hs (fun z ↦ c * W z) x = c * finMarginal μ hs W x :=
  lintegral_const_mul' c _ hc

/-- The marginal of order `N` is the density itself. -/
@[simp]
theorem finMarginal_self (x : Fin N → α) : finMarginal μ le_rfl W x = W x := by
  rw [finMarginal_eq_lintegral μ le_rfl W (Nat.add_zero N).symm, Measure.pi_of_empty _ Fin.elim0,
    lintegral_dirac]
  congr 1
  funext i
  simp [Fin.append_elim0]

/-- The marginal of order `0` is the integral of the density. -/
@[simp]
theorem finMarginal_zero (x : Fin 0 → α) :
    finMarginal μ N.zero_le W x = ∫⁻ y, W y ∂Measure.pi fun _ ↦ μ := by
  rw [finMarginal_eq_lintegral μ N.zero_le W (Nat.zero_add N).symm]
  refine lintegral_congr fun y ↦ congrArg W ?_
  funext i
  simp [Fin.append_left_nil x y rfl]

/-- A marginal vanishes at `x` when the density vanishes at every point extending `x`. -/
theorem finMarginal_eq_zero {hs : s ≤ N} {x : Fin s → α}
    (h : ∀ z : Fin N → α, z ∘ Fin.castLE hs = x → W z = 0) : finMarginal μ hs W x = 0 := by
  rw [finMarginal]
  refine (lintegral_congr fun y ↦ h _ ?_).trans lintegral_zero
  funext i
  have hi : Fin.cast (Nat.add_sub_of_le hs).symm (Fin.castLE hs i) = Fin.castAdd (N - s) i :=
    Fin.ext (by simp)
  rw [Function.comp_apply, Function.comp_apply, hi, Fin.append_left]

section SigmaFinite

variable [SigmaFinite μ]

/-- The marginals of a measurable density are measurable. -/
theorem measurable_finMarginal (hW : Measurable W) (hs : s ≤ N) :
    Measurable (finMarginal μ hs W) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [funext (finMarginal_eq_lintegral_append μ hs W)]
  have he := (measurePreserving_finAppend fun _ : Fin (s + m) ↦ μ).measurable
  exact (hW.comp he).lintegral_prod_right'

/-- **The marginals form a hierarchy**: the marginal of order `s < N` is the integral of the
marginal of order `s + 1` over its last variable. -/
theorem finMarginal_eq_lintegral_finMarginal_succ (hW : Measurable W) (hs : s < N)
    (x : Fin s → α) :
    finMarginal μ hs.le W x =
      ∫⁻ y, finMarginal μ (Nat.succ_le_of_lt hs) W (Fin.snoc x y) ∂μ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = s + (m + 1) := ⟨N - s - 1, by omega⟩
  have h : s + (m + 1) = s + 1 + m := by omega
  have hF : Measurable fun y : Fin (m + 1) → α ↦ W (Fin.append x y) :=
    (hW.comp (measurePreserving_finAppend fun _ : Fin (s + (m + 1)) ↦ μ).measurable).comp
      measurable_prodMk_left
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  rw [finMarginal_eq_lintegral_append μ hs.le W]
  simp only [finMarginal_eq_lintegral μ (Nat.succ_le_of_lt hs) W h]
  refine (he.lintegral_comp hF).symm.trans
    ((lintegral_prod _ (hF.comp he.measurable).aemeasurable).trans ?_)
  refine lintegral_congr fun y ↦ lintegral_congr fun z ↦ congrArg W ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero']
  exact Fin.append_right_cons x y z

/-- **Integrals against a marginal**: `∫ W^{(s)} h = ∫ W(x) h(x_1, …, x_s) dx`. -/
theorem lintegral_finMarginal_mul (hW : Measurable W) (hs : s ≤ N) {h : (Fin s → α) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x, finMarginal μ hs W x * h x ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ z, W z * h (z ∘ Fin.castLE hs) ∂(Measure.pi fun _ ↦ μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  have he := measurePreserving_finAppend fun _ : Fin (s + m) ↦ μ
  have hF : Measurable fun z ↦ W z * h (z ∘ Fin.castLE hs) :=
    hW.mul (hh.comp (.of_eval fun i ↦ measurable_pi_apply _))
  refine Eq.trans ?_ ((lintegral_prod _ (hF.comp he.measurable).aemeasurable).symm.trans
    (he.lintegral_comp hF))
  refine lintegral_congr fun x ↦ ?_
  have hx (y : Fin m → α) : Fin.append x y ∘ Fin.castLE hs = x := funext (Fin.append_left' x y)
  simp only [Function.comp_apply, hx]
  have hWx : Measurable fun y : Fin m → α ↦ W (Fin.append x y) :=
    (hW.comp he.measurable).comp measurable_prodMk_left
  rw [lintegral_mul_const _ hWx, finMarginal_eq_lintegral_append]

/-- Every marginal has the same integral as the density. -/
theorem lintegral_finMarginal (hW : Measurable W) (hs : s ≤ N) :
    ∫⁻ x, finMarginal μ hs W x ∂(Measure.pi fun _ ↦ μ) = ∫⁻ z, W z ∂(Measure.pi fun _ ↦ μ) := by
  simpa using lintegral_finMarginal_mul hW hs (measurable_const (a := (1 : ℝ≥0∞)))

/-- The marginals of a product density `∏ i, g (x i)` are product densities, multiplied by one
factor `∫ g` for each integrated variable. -/
theorem finMarginal_prod {g : α → ℝ≥0∞} (hg : Measurable g) (hs : s ≤ N) (x : Fin s → α) :
    finMarginal μ hs (fun z ↦ ∏ i, g (z i)) x = (∏ i, g (x i)) * (∫⁻ y, g y ∂μ) ^ (N - s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [finMarginal_eq_lintegral_append, Nat.add_sub_cancel_left]
  simp only [Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_fintype_prod_eq_prod _ fun _ ↦ hg,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SigmaFinite

/-- **The marginals of a symmetric density are symmetric.** -/
theorem finMarginal_comp_perm (hW : ∀ (τ : Equiv.Perm (Fin N)) (z : Fin N → α), W (z ∘ τ) = W z)
    (hs : s ≤ N) (σ : Equiv.Perm (Fin s)) (x : Fin s → α) :
    finMarginal μ hs W (x ∘ σ) = finMarginal μ hs W x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  simp only [finMarginal_eq_lintegral_append]
  refine lintegral_congr fun y ↦ ?_
  rw [← hW (Equiv.Perm.finSumPerm σ 1) (Fin.append x y), Fin.append_comp_finSumPerm,
    Equiv.Perm.coe_one, Function.comp_id]

end TauCeti
