/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.NumberTheory.ModularForms.OrderAtInfty
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Order and leading coefficient at `i∞` of functions meromorphic at the cusp

Mathlib's `UpperHalfPlane.orderAtInfty f` is the exponential rate of a function `f` on the upper
half-plane as `Im τ → ∞`: it is `v` when `f` has the size of `exp (-2 π v Im τ)`. Its definition
does not mention a period, so for an `h`-periodic function it is the order normalised by the width
`h` of the cusp. Mathlib computes it for periodic functions that are holomorphic on `ℍ` and at the
cusp. This file treats functions with a pole at the cusp, and defines their leading coefficient.

A function *meromorphic at the cusp* is given here, unbundled, by a width `h > 0`, the periodicity
`Function.Periodic (f ∘ ofComplex) h`, and the meromorphy at `0` of the cusp function
`UpperHalfPlane.cuspFunction h f`. If this cusp function has order `n` at `0`, then `f` has order
`n / h` at infinity, and the first nonzero term of its expansion is
`a exp (2 π i (n / h) τ)`. The number `a` is `TauCeti.UpperHalfPlane.leadingCoeffAtInfty f`. Its
definition, like that of the order, does not mention `h`, so neither changes when the width is
replaced by a multiple.

## Main definitions

* `TauCeti.UpperHalfPlane.leadingCoeffAtInfty`: the limit of `exp (-2 π i v τ) f τ` at `i∞`, for `v`
  the order of `f` at infinity.

## Main results

* `orderAtInfty_eq_of_tendsto_cexp_mul`, `leadingCoeffAtInfty_eq_of_tendsto_cexp_mul`: a nonzero
  limit of `exp (-2 π i v τ) f τ` determines both the order and the leading coefficient of `f`,
  without any periodicity.
* `orderAtInfty_eq_coe_div_iff`: the order at infinity is `n / h` exactly when the cusp function in
  width `h` has order `n`; `orderAtInfty_eq_top_iff_eventuallyEq_zero`: it is `⊤` exactly when `f`
  vanishes high in the upper half-plane.
* `exists_orderAtInfty_eq_coe_div`: a finite order at infinity lies in `h⁻¹ ℤ`.
* `leadingCoeffAtInfty_eq_meromorphicTrailingCoeffAt` and
  `leadingCoeffAtInfty_eq_leadingCoeff_laurentQExpansion`: the leading coefficient is that of the
  cusp function and of the Laurent `q`-expansion, in any width.
* `isBigO_cexp_mul_sub_leadingCoeffAtInfty`: the uniform remainder
  `exp (-2 π i v τ) f τ = a + O(exp (-2 π Im τ / h))`.
* `isBigO_exp_iff_le_orderAtInfty`: for a function meromorphic at the cusp, the supremum defining
  the order is attained.
* `orderAtInfty_mul`, `leadingCoeffAtInfty_mul`: orders add and leading coefficients multiply when
  one factor is meromorphic at the cusp and, for the order, the other one does not have order `⊥`.
  `orderAtInfty_mul_of_leadingCoeffAtInfty_ne_zero` and
  `leadingCoeffAtInfty_mul_of_ne_zero` need only that one leading coefficient is not `0`.
* `orderAtInfty_inv`, `leadingCoeffAtInfty_inv`: the order of a function with nonzero leading
  coefficient changes sign under inversion. The leading coefficient of any function is inverted.
* `min_orderAtInfty_le_orderAtInfty_add`, `orderAtInfty_add_eq_left_of_lt`,
  `leadingCoeffAtInfty_add_eq_left_of_lt`, `orderAtInfty_add_eq_of_eq`,
  `leadingCoeffAtInfty_add_eq_add`: sums, where the order can only increase by cancellation.
* `leadingCoeffAtInfty_vadd`: translating by a real number `x` multiplies the leading coefficient by
  `exp (2 π i v x)`.

## References

* S. Garoufalidis, D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021),
  §7, (50)–(54); arXiv:1812.07690.
* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.3; arXiv:1712.04887.
-/

public section

open UpperHalfPlane Filter Function Asymptotics Complex Topology
open scoped Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti.UpperHalfPlane

variable {f g : ℍ → ℂ} {h v : ℝ} {a : ℂ}

/-! ### The leading coefficient of an arbitrary function -/

open scoped Classical in
/-- The **leading coefficient at `i∞`** of a function `f` on the upper half-plane: the limit at `i∞`
of `exp (-2 π i v τ) f τ`, where `v` is the order of `f` at infinity, and `0` if this limit does not
exist. If the order is `⊤` or `⊥`, then `v` is read as `0`, and the leading coefficient is `0`. Like
`UpperHalfPlane.orderAtInfty`, it does not refer to a period of `f`. -/
noncomputable def leadingCoeffAtInfty (f : ℍ → ℂ) : ℂ :=
  if ∃ a, Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ) atImInfty
    (𝓝 a) then valueAtInfty fun τ ↦ cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ else 0

/-- If the limit defining the leading coefficient exists, it is the leading coefficient. -/
theorem leadingCoeffAtInfty_eq_of_tendsto (hf : Tendsto (fun τ : ℍ ↦
      cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ) atImInfty (𝓝 a)) :
    leadingCoeffAtInfty f = a := by
  rw [leadingCoeffAtInfty, ite_eq_left ⟨a, hf⟩]
  exact hf.limUnder_eq

/-- If the limit defining the leading coefficient does not exist, the leading coefficient is `0`. -/
theorem leadingCoeffAtInfty_eq_zero_of_not_tendsto (hf : ¬∃ a, Tendsto (fun τ : ℍ ↦
      cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ) atImInfty (𝓝 a)) :
    leadingCoeffAtInfty f = 0 := by
  rw [leadingCoeffAtInfty, ite_eq_right hf]

/-- If the leading coefficient is not `0`, it is the limit in its definition. -/
theorem tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero (hf : leadingCoeffAtInfty f ≠ 0) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ) atImInfty
      (𝓝 (leadingCoeffAtInfty f)) := by
  obtain ⟨a, ha⟩ := not_imp_comm.mp leadingCoeffAtInfty_eq_zero_of_not_tendsto hf
  rwa [leadingCoeffAtInfty_eq_of_tendsto ha]

/-- The zero function has leading coefficient `0` at `i∞`. -/
@[simp]
theorem leadingCoeffAtInfty_zero : leadingCoeffAtInfty (0 : ℍ → ℂ) = 0 :=
  leadingCoeffAtInfty_eq_of_tendsto (by simp)

private theorem norm_cexp_neg_two_pi_I_mul (v : ℝ) (τ : ℍ) :
    ‖cexp (-(2 * π * I * v * τ))‖ = Real.exp (2 * π * τ.im * v) := by
  simp [Complex.norm_exp, mul_right_comm]

/-- If `exp (-2 π i v τ) f τ` has a nonzero limit along a filter, for instance at `i∞`, then `f` has
the exact exponential rate `v` along it. -/
theorem isTheta_exp_of_tendsto_cexp_mul {l : Filter ℍ} (ha : a ≠ 0)
    (hf : Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)) * f τ) l (𝓝 a)) :
    f =Θ[l] fun τ ↦ Real.exp (-(2 * π * τ.im * v)) := by
  have hexp : (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)))⁻¹ =Θ[l]
      fun τ ↦ Real.exp (-(2 * π * τ.im * v)) :=
    .of_norm_eventuallyEq_norm <| .of_forall fun τ ↦ by
      simp [norm_cexp_neg_two_pi_I_mul, Real.exp_neg]
  simpa [← mul_assoc, exp_ne_zero] using
    hexp.mul (((isEquivalent_const_iff_tendsto ha).mpr hf).isTheta.trans
      (isTheta_const_const ha (one_ne_zero (α := ℝ))))

/-- If `exp (-2 π i v τ) f τ` has a nonzero limit at `i∞`, then `f` has order `v` at infinity. -/
theorem orderAtInfty_eq_of_tendsto_cexp_mul (ha : a ≠ 0)
    (hf : Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)) * f τ) atImInfty (𝓝 a)) :
    orderAtInfty f = v :=
  orderAtInfty_eq_of_isTheta (isTheta_exp_of_tendsto_cexp_mul ha hf)

/-- If `exp (-2 π i v τ) f τ` has a nonzero limit at `i∞`, then that limit is the leading
coefficient of `f`. -/
theorem leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (ha : a ≠ 0)
    (hf : Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)) * f τ) atImInfty (𝓝 a)) :
    leadingCoeffAtInfty f = a := by
  refine leadingCoeffAtInfty_eq_of_tendsto ?_
  rwa [orderAtInfty_eq_of_tendsto_cexp_mul ha hf, EReal.toReal_coe]

/-- The leading coefficient at `i∞` only depends on the values high in the upper half-plane. -/
theorem leadingCoeffAtInfty_congr (hfg : f =ᶠ[atImInfty] g) :
    leadingCoeffAtInfty f = leadingCoeffAtInfty g := by
  have key {f g : ℍ → ℂ} (hfg : f =ᶠ[atImInfty] g) (hf : leadingCoeffAtInfty f ≠ 0) :
      leadingCoeffAtInfty g = leadingCoeffAtInfty f :=
    leadingCoeffAtInfty_eq_of_tendsto_cexp_mul hf
      ((tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).congr' (hfg.mono fun τ hτ ↦ by
        rw [hτ]))
  rcases eq_or_ne (leadingCoeffAtInfty g) 0 with hg | hg
  · by_contra hne
    exact hne (key hfg (hg ▸ hne)).symm
  · exact key hfg.symm hg

/-- A function with nonzero leading coefficient has finite order at infinity. -/
theorem coe_toReal_orderAtInfty (hf : leadingCoeffAtInfty f ≠ 0) :
    ((orderAtInfty f).toReal : EReal) = orderAtInfty f :=
  (orderAtInfty_eq_of_tendsto_cexp_mul hf
    (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf)).symm

/-- A function is `O(exp (-2 π t Im τ))` for every `t` below its order at infinity. -/
theorem isBigO_exp_of_lt_orderAtInfty {E : Type*} [Norm E] {f : ℍ → E} {t : ℝ}
    (ht : t < orderAtInfty f) : f =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * t)) :=
  have ⟨_, hs, hfs⟩ := lt_orderAtInfty_iff.mp ht
  le_orderAtInfty_iff.mp (le_orderAtInfty_of_isBigO hfs) t hs

/-! ### The order of a sum -/

section Add

variable {E : Type*} [SeminormedAddCommGroup E] {f g : ℍ → E}

/-- The order at infinity of a sum is at least the smaller of the two orders. Cancellation can make
the inequality strict. -/
theorem min_orderAtInfty_le_orderAtInfty_add (f g : ℍ → E) :
    min (orderAtInfty f) (orderAtInfty g) ≤ orderAtInfty (f + g) := by
  refine EReal.ge_of_forall_gt_iff_ge.mp fun t ht ↦ ?_
  exact le_orderAtInfty_of_isBigO ((isBigO_exp_of_lt_orderAtInfty (lt_min_iff.mp ht).1).add
    (isBigO_exp_of_lt_orderAtInfty (lt_min_iff.mp ht).2))

/-- Negation preserves the order at infinity. -/
@[simp]
theorem orderAtInfty_neg (f : ℍ → E) : orderAtInfty (-f) = orderAtInfty f :=
  IsTheta.orderAtInfty_eq ⟨(isBigO_refl f _).neg_left, (isBigO_refl f _).neg_right⟩

/-- If `f` has smaller order at infinity than `g`, then `f + g` has the order of `f`. -/
theorem orderAtInfty_add_eq_left_of_lt (hfg : orderAtInfty f < orderAtInfty g) :
    orderAtInfty (f + g) = orderAtInfty f := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_)
    ((min_eq_left hfg.le).ge.trans (min_orderAtInfty_le_orderAtInfty_add f g))
  have := (lt_min h (hfg.trans_eq (orderAtInfty_neg g).symm)).trans_le
    (min_orderAtInfty_le_orderAtInfty_add (f + g) (-g))
  simp at this

/-- If `g` has smaller order at infinity than `f`, then `f + g` has the order of `g`. -/
theorem orderAtInfty_add_eq_right_of_lt (hgf : orderAtInfty g < orderAtInfty f) :
    orderAtInfty (f + g) = orderAtInfty g := by
  rw [add_comm, orderAtInfty_add_eq_left_of_lt hgf]

end Add

/-! ### Constants, inverses and products -/

/-- A nonzero constant function has order `0` at infinity. -/
@[simp]
theorem orderAtInfty_const {E : Type*} [NormedAddCommGroup E] {c : E} (hc : c ≠ 0) :
    orderAtInfty (fun _ : ℍ ↦ c) = 0 :=
  orderAtInfty_eq_of_isTheta (t := 0) <| by
    simpa [-isTheta_const_const_iff] using isTheta_const_const hc (one_ne_zero (α := ℝ))

/-- A constant function has itself as leading coefficient at `i∞`. -/
@[simp]
theorem leadingCoeffAtInfty_const (c : ℂ) : leadingCoeffAtInfty (fun _ ↦ c) = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact leadingCoeffAtInfty_zero
  · exact leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (v := 0) hc (by simp)

/-- The leading coefficient at `i∞` of the inverse is the inverse of the leading coefficient. -/
@[simp]
theorem leadingCoeffAtInfty_inv (f : ℍ → ℂ) :
    leadingCoeffAtInfty f⁻¹ = (leadingCoeffAtInfty f)⁻¹ := by
  have key {f : ℍ → ℂ} (hf : leadingCoeffAtInfty f ≠ 0) :
      leadingCoeffAtInfty f⁻¹ = (leadingCoeffAtInfty f)⁻¹ :=
    leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (v := -(orderAtInfty f).toReal) (inv_ne_zero hf)
      (((tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).inv₀ hf).congr fun τ ↦ by
        simp [← Complex.exp_neg, mul_comm])
  rcases eq_or_ne (leadingCoeffAtInfty f) 0 with hf | hf
  · by_contra hne
    rw [hf, inv_zero] at hne
    exact inv_ne_zero hne (by rw [← key hne, inv_inv, hf])
  · exact key hf

/-- If `f` has a nonzero leading coefficient, then the order at infinity of `f⁻¹` is the opposite of
the order of `f`. -/
theorem orderAtInfty_inv (hf : leadingCoeffAtInfty f ≠ 0) : orderAtInfty f⁻¹ = -orderAtInfty f := by
  have := (isTheta_exp_of_tendsto_cexp_mul hf
    (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf)).inv
  simp only [← Real.exp_neg, ← mul_neg _ (orderAtInfty f).toReal] at this
  rw [Pi.inv_def, orderAtInfty_eq_of_isTheta this, EReal.coe_neg, coe_toReal_orderAtInfty hf]

/-- The order at infinity of a product is at least the sum of the two orders. The inequality can be
strict: a product of two functions with disjoint supports is `0`. -/
theorem orderAtInfty_add_le_orderAtInfty_mul {A : Type*} [SeminormedRing A] (f g : ℍ → A) :
    orderAtInfty f + orderAtInfty g ≤ orderAtInfty (f * g) := by
  refine EReal.add_le_of_forall_lt fun s hs t ht ↦ ?_
  induction s with
  | bot => simp
  | top => simp at hs
  | coe s =>
    induction t with
    | bot => simp
    | top => simp at ht
    | coe t =>
      rw [← EReal.coe_add]
      refine le_orderAtInfty_of_isBigO (((isBigO_exp_of_lt_orderAtInfty hs).mul
        (isBigO_exp_of_lt_orderAtInfty ht)).congr_right fun τ ↦ ?_)
      rw [← Real.exp_add]
      ring_nf

private theorem mul_mul_inv_eventuallyEq (f : ℍ → ℂ) (hg : leadingCoeffAtInfty g ≠ 0) :
    f * g * g⁻¹ =ᶠ[atImInfty] f := by
  filter_upwards [(tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hg).eventually_ne hg] with τ hτ
  simp [right_ne_zero_of_mul hτ]

/-- If `g` has a nonzero leading coefficient, then the order at infinity of `f * g` is the sum of
the orders, for any function `f`. -/
theorem orderAtInfty_mul_of_leadingCoeffAtInfty_ne_zero (f : ℍ → ℂ)
    (hg : leadingCoeffAtInfty g ≠ 0) :
    orderAtInfty (f * g) = orderAtInfty f + orderAtInfty g := by
  refine le_antisymm ?_ (orderAtInfty_add_le_orderAtInfty_mul f g)
  have hle := orderAtInfty_add_le_orderAtInfty_mul (f * g) g⁻¹
  rw [(mul_mul_inv_eventuallyEq f hg).isTheta.orderAtInfty_eq, orderAtInfty_inv hg,
    ← coe_toReal_orderAtInfty hg] at hle
  rw [← coe_toReal_orderAtInfty hg]
  exact EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.mp hle

/-- If `g` has a nonzero leading coefficient, then the leading coefficient of `f * g` is the product
of the leading coefficients, for any function `f`. -/
theorem leadingCoeffAtInfty_mul_of_ne_zero (f : ℍ → ℂ) (hg : leadingCoeffAtInfty g ≠ 0) :
    leadingCoeffAtInfty (f * g) = leadingCoeffAtInfty f * leadingCoeffAtInfty g := by
  have key {f g : ℍ → ℂ} (hf : leadingCoeffAtInfty f ≠ 0) (hg : leadingCoeffAtInfty g ≠ 0) :
      leadingCoeffAtInfty (f * g) = leadingCoeffAtInfty f * leadingCoeffAtInfty g := by
    refine leadingCoeffAtInfty_eq_of_tendsto_cexp_mul
      (v := (orderAtInfty f).toReal + (orderAtInfty g).toReal) (mul_ne_zero hf hg)
      (((tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).mul
        (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hg)).congr fun τ ↦ ?_)
    rw [mul_mul_mul_comm, ← Complex.exp_add, Pi.mul_apply]
    push_cast
    ring_nf
  rcases eq_or_ne (leadingCoeffAtInfty f) 0 with hf | hf
  · -- Otherwise `f = (f g) g⁻¹` would have a nonzero leading coefficient.
    by_contra hne
    rw [hf, zero_mul] at hne
    have hinv := key hne (g := g⁻¹) (by simpa using hg)
    rw [leadingCoeffAtInfty_congr (mul_mul_inv_eventuallyEq f hg), hf,
      leadingCoeffAtInfty_inv] at hinv
    exact mul_ne_zero hne (inv_ne_zero hg) hinv.symm
  · exact key hf hg

/-- Multiplying by a constant multiplies the leading coefficient at `i∞` by that constant. -/
@[simp]
theorem leadingCoeffAtInfty_const_mul (c : ℂ) (f : ℍ → ℂ) :
    leadingCoeffAtInfty (fun τ ↦ c * f τ) = c * leadingCoeffAtInfty f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simpa only [Pi.mul_def, leadingCoeffAtInfty_const, mul_comm _ c] using
      leadingCoeffAtInfty_mul_of_ne_zero f (g := fun _ ↦ c) (by simpa using hc)

/-- Negation negates the leading coefficient at `i∞`. -/
@[simp]
theorem leadingCoeffAtInfty_neg (f : ℍ → ℂ) :
    leadingCoeffAtInfty (-f) = -leadingCoeffAtInfty f := by
  simpa [Pi.neg_def] using leadingCoeffAtInfty_const_mul (-1) f

/-! ### The leading coefficient of translates and sums -/

/-- **Leading coefficient of a translate.** Translating a function of order `v` at infinity by a
real number `x` multiplies its leading coefficient by `exp (2 π i v x)`, where `v` is read as `0` if
the order is infinite. By
`UpperHalfPlane.orderAtInfty_vadd` the order does not change. -/
theorem leadingCoeffAtInfty_vadd (f : ℍ → ℂ) (x : ℝ) :
    leadingCoeffAtInfty (fun τ ↦ f (x +ᵥ τ)) =
      cexp (2 * π * I * (orderAtInfty f).toReal * x) * leadingCoeffAtInfty f := by
  have key {f : ℍ → ℂ} (hf : leadingCoeffAtInfty f ≠ 0) (x : ℝ) :
      leadingCoeffAtInfty (fun τ ↦ f (x +ᵥ τ)) =
        cexp (2 * π * I * (orderAtInfty f).toReal * x) * leadingCoeffAtInfty f := by
    have hshift : Tendsto (fun τ : ℍ ↦ x +ᵥ τ) atImInfty atImInfty := by
      simpa [atImInfty, comp_def] using tendsto_comap
    refine leadingCoeffAtInfty_eq_of_tendsto (Tendsto.congr (fun τ ↦ ?_)
      (((tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).comp hshift).const_mul
        (cexp (2 * π * I * (orderAtInfty f).toReal * x))))
    rw [comp_apply, ← mul_assoc, ← Complex.exp_add, coe_vadd, orderAtInfty_vadd]
    ring_nf
  rcases eq_or_ne (leadingCoeffAtInfty f) 0 with hf | hf
  · by_contra hne
    rw [hf, mul_zero] at hne
    refine mul_ne_zero (exp_ne_zero _) hne ((key hne (-x)).symm.trans ?_)
    simpa using hf
  · exact key hf x

/-- If the order of `f` at infinity exceeds `v`, then `exp (-2 π i v τ) f τ` tends to `0` at
`i∞`. -/
theorem tendsto_cexp_mul_zero_of_lt_orderAtInfty (hv : v < orderAtInfty f) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ)) * f τ) atImInfty (𝓝 0) := by
  obtain ⟨s, hs, hfs⟩ := lt_orderAtInfty_iff.mp hv
  have hO : (fun τ : ℍ ↦ cexp (-(2 * π * I * v * τ))) =O[atImInfty]
      fun τ ↦ Real.exp (2 * π * τ.im * v) :=
    .of_norm_eventuallyLE (.of_forall fun τ ↦ (norm_cexp_neg_two_pi_I_mul v τ).le)
  refine (hO.mul hfs).trans_tendsto ?_
  simp only [← Real.exp_add]
  have him : Tendsto (fun τ : ℍ ↦ 2 * π * (v - s) * τ.im) atImInfty atBot :=
    tendsto_comap.const_mul_atTop_of_neg
      (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hs))
  exact Real.tendsto_exp_atBot.comp (him.congr fun τ ↦ by ring)

/-- If `f` has smaller order at infinity than `g`, then `f + g` has the leading coefficient of
`f`. -/
theorem leadingCoeffAtInfty_add_eq_left_of_lt (hfg : orderAtInfty f < orderAtInfty g) :
    leadingCoeffAtInfty (f + g) = leadingCoeffAtInfty f := by
  have key {f g : ℍ → ℂ} (hf : leadingCoeffAtInfty f ≠ 0) (hfg : orderAtInfty f < orderAtInfty g) :
      leadingCoeffAtInfty (f + g) = leadingCoeffAtInfty f := by
    rw [← coe_toReal_orderAtInfty hf] at hfg
    refine leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (v := (orderAtInfty f).toReal) hf ?_
    simpa only [Pi.add_apply, mul_add, add_zero] using
      (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).add
        (tendsto_cexp_mul_zero_of_lt_orderAtInfty hfg)
  rcases eq_or_ne (leadingCoeffAtInfty f) 0 with hf | hf
  · by_contra hne
    rw [hf] at hne
    have := key hne (g := -g) (by rwa [orderAtInfty_add_eq_left_of_lt hfg, orderAtInfty_neg])
    rw [add_neg_cancel_right, hf] at this
    exact hne this.symm
  · exact key hf hfg

/-- If `g` has smaller order at infinity than `f`, then `f + g` has the leading coefficient of
`g`. -/
theorem leadingCoeffAtInfty_add_eq_right_of_lt (hgf : orderAtInfty g < orderAtInfty f) :
    leadingCoeffAtInfty (f + g) = leadingCoeffAtInfty g := by
  rw [add_comm, leadingCoeffAtInfty_add_eq_left_of_lt hgf]

/-- If `f` and `g` have the same order at infinity and their leading coefficients do not cancel,
then `f + g` has that order too. -/
theorem orderAtInfty_add_eq_of_eq (hfg : orderAtInfty f = orderAtInfty g)
    (hne : leadingCoeffAtInfty f + leadingCoeffAtInfty g ≠ 0) :
    orderAtInfty (f + g) = orderAtInfty f := by
  -- If the order of the sum were larger, the leading terms of `f` and `g` would cancel.
  have key {f g : ℍ → ℂ} (hf : leadingCoeffAtInfty f ≠ 0)
      (hlt : orderAtInfty f < orderAtInfty (f + g)) :
      leadingCoeffAtInfty f + leadingCoeffAtInfty g = 0 := by
    rw [← coe_toReal_orderAtInfty hf] at hlt
    have hg := (tendsto_cexp_mul_zero_of_lt_orderAtInfty hlt).sub
      (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf)
    simp only [Pi.add_apply, mul_add, add_sub_cancel_left, zero_sub] at hg
    rw [leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (neg_ne_zero.mpr hf) hg, add_neg_cancel]
  refine le_antisymm (le_of_not_gt fun hlt ↦ hne ?_)
    ((le_min le_rfl hfg.le).trans (min_orderAtInfty_le_orderAtInfty_add f g))
  rcases eq_or_ne (leadingCoeffAtInfty f) 0 with hf | hf
  · rcases eq_or_ne (leadingCoeffAtInfty g) 0 with hg | hg
    · rw [hf, hg, add_zero]
    · rw [add_comm]
      exact key hg (by rwa [add_comm, ← hfg])
  · exact key hf hlt

/-- If `f` and `g` have the same order at infinity and nonzero leading coefficients, which do not
cancel, then the leading coefficient of `f + g` is the sum of the leading coefficients. -/
theorem leadingCoeffAtInfty_add_eq_add (hf : leadingCoeffAtInfty f ≠ 0)
    (hg : leadingCoeffAtInfty g ≠ 0) (hfg : orderAtInfty f = orderAtInfty g)
    (hne : leadingCoeffAtInfty f + leadingCoeffAtInfty g ≠ 0) :
    leadingCoeffAtInfty (f + g) = leadingCoeffAtInfty f + leadingCoeffAtInfty g := by
  have hlim := tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hg
  rw [← hfg] at hlim
  refine leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (v := (orderAtInfty f).toReal) hne ?_
  simpa only [Pi.add_apply, mul_add] using
    (tendsto_cexp_mul_of_leadingCoeffAtInfty_ne_zero hf).add hlim

/-! ### Functions meromorphic at the cusp -/

/-- The normalising factor `exp (-2 π i (n / h) τ)` is `q ^ (-n)` for the local parameter
`q = exp (2 π i τ / h)`. -/
theorem cexp_neg_two_pi_I_div_mul (h : ℝ) (n : ℤ) (τ : ℍ) :
    cexp (-(2 * π * I * (n / h : ℝ) * τ)) = 𝕢 h τ ^ (-n) := by
  rw [Periodic.qParam_zpow]
  push_cast
  ring_nf

private theorem tendsto_of_isBigO_sub (hh : 0 < h)
    (hf : (fun τ ↦ f τ - a) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im / h))) :
    Tendsto f atImInfty (𝓝 a) := by
  refine tendsto_sub_nhds_zero_iff.mp (hf.trans_tendsto ?_)
  simpa [Periodic.norm_qParam, neg_div] using (qParam_tendsto_atImInfty hh).norm

private theorem isBigO_cexp_mul_sub_trailingCoeff (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) {n : ℤ}
    (hn : meromorphicOrderAt (cuspFunction h f) 0 = n) :
    (fun τ : ℍ ↦ cexp (-(2 * π * I * (n / h : ℝ) * τ)) * f τ -
      meromorphicTrailingCoeffAt (cuspFunction h f) 0) =O[atImInfty]
        fun τ ↦ Real.exp (-(2 * π * τ.im / h)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn
  rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg0 hfg]
  refine .congr' (hg.differentiableAt.isBigO_sub.comp_tendsto
    (qParam_tendsto_atImInfty hh)).norm_right ?_ (.of_forall fun τ ↦ ?_)
  · filter_upwards [(tendsto_qParam_atImInfty hh).eventually hfg] with τ hτ
    rw [eq_cuspFunction τ hh.ne' hper, sub_zero, smul_eq_mul] at hτ
    simp only [comp_apply, cexp_neg_two_pi_I_div_mul, hτ, zpow_neg]
    rw [inv_mul_cancel_left₀ (zpow_ne_zero n (Periodic.qParam_ne_zero _))]
  · simp [Periodic.norm_qParam, neg_div]

private theorem tendsto_cexp_mul_trailingCoeff (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) {n : ℤ}
    (hn : meromorphicOrderAt (cuspFunction h f) 0 = n) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (n / h : ℝ) * τ)) * f τ) atImInfty
      (𝓝 (meromorphicTrailingCoeffAt (cuspFunction h f) 0)) :=
  tendsto_of_isBigO_sub hh (isBigO_cexp_mul_sub_trailingCoeff hh hper hf hn)

/-- If the cusp function of `f` in width `h` has order `n` at `0`, then `f` has order `n / h` at
infinity. -/
private theorem orderAtInfty_eq_of_meromorphicOrderAt_eq (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) {n : ℤ}
    (hn : meromorphicOrderAt (cuspFunction h f) 0 = n) :
    orderAtInfty f = ((n / h : ℝ) : EReal) :=
  orderAtInfty_eq_of_tendsto_cexp_mul (hf.meromorphicTrailingCoeffAt_ne_zero (by simp [hn]))
    (tendsto_cexp_mul_trailingCoeff hh hper hf hn)

/-- A function meromorphic at the cusp vanishes high in the upper half-plane exactly when its cusp
function has order `⊤` at `0`. -/
private theorem eventuallyEq_zero_iff_meromorphicOrderAt_eq_top (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    f =ᶠ[atImInfty] 0 ↔ meromorphicOrderAt (cuspFunction h f) 0 = ⊤ := by
  rw [← orderTop_laurentQExpansion hf, HahnSeries.orderTop_eq_top, ← laurentQExpansion_zero h]
  exact (laurentQExpansion_eq_laurentQExpansion_iff hh hper (fun _ ↦ rfl) hf
    (meromorphicAt_cuspFunction_const 0)).symm

/-- The order at infinity of a function meromorphic at the cusp is `⊤` exactly when its cusp
function has order `⊤` at `0`. -/
theorem orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    orderAtInfty f = ⊤ ↔ meromorphicOrderAt (cuspFunction h f) 0 = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    lift meromorphicOrderAt (cuspFunction h f) 0 to ℤ using hne with n hn
    simp [orderAtInfty_eq_of_meromorphicOrderAt_eq hh hper hf hn.symm] at htop
  · rw [← eventuallyEq_zero_iff_meromorphicOrderAt_eq_top hh hper hf] at htop
    exact htop.isTheta.orderAtInfty_eq.trans orderAtInfty_zero

/-- The order at infinity of a function meromorphic at the cusp is `⊤` exactly when the function
vanishes high in the upper half-plane. -/
theorem orderAtInfty_eq_top_iff_eventuallyEq_zero (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    orderAtInfty f = ⊤ ↔ f =ᶠ[atImInfty] 0 := by
  rw [orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf,
    eventuallyEq_zero_iff_meromorphicOrderAt_eq_top hh hper hf]

/-- **The order at infinity is the order of the cusp function divided by the width.** -/
theorem orderAtInfty_eq_coe_div_iff (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) {n : ℤ} :
    orderAtInfty f = ((n / h : ℝ) : EReal) ↔ meromorphicOrderAt (cuspFunction h f) 0 = n := by
  refine ⟨fun hn ↦ ?_, orderAtInfty_eq_of_meromorphicOrderAt_eq hh hper hf⟩
  have hne : meromorphicOrderAt (cuspFunction h f) 0 ≠ ⊤ := fun htop ↦ by
    simp [(orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf).mpr htop] at hn
  lift meromorphicOrderAt (cuspFunction h f) 0 to ℤ using hne with m hm
  rw [orderAtInfty_eq_of_meromorphicOrderAt_eq hh hper hf hm.symm, EReal.coe_eq_coe_iff,
    div_left_inj₀ hh.ne'] at hn
  exact_mod_cast hn

/-- If a function meromorphic at the cusp in width `h` does not vanish near the cusp, its order at
infinity is an integer divided by `h`. -/
theorem exists_orderAtInfty_eq_coe_div (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (hne : orderAtInfty f ≠ ⊤) :
    ∃ n : ℤ, orderAtInfty f = ((n / h : ℝ) : EReal) := by
  rw [ne_eq, orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf] at hne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  exact ⟨n, (orderAtInfty_eq_coe_div_iff hh hper hf).mpr hn.symm⟩

/-- A function meromorphic at the cusp does not have order `⊥` at infinity. -/
theorem orderAtInfty_ne_bot (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) : orderAtInfty f ≠ ⊥ := by
  rcases eq_or_ne (meromorphicOrderAt (cuspFunction h f) 0) ⊤ with htop | hne
  · simp [(orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf).mpr htop]
  · lift meromorphicOrderAt (cuspFunction h f) 0 to ℤ using hne with n hn
    simp [orderAtInfty_eq_of_meromorphicOrderAt_eq hh hper hf hn.symm]

/-- The leading coefficient at `i∞` of a function meromorphic at the cusp is the trailing
coefficient at `0` of its cusp function, in any width. -/
theorem leadingCoeffAtInfty_eq_meromorphicTrailingCoeffAt (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    leadingCoeffAtInfty f = meromorphicTrailingCoeffAt (cuspFunction h f) 0 := by
  rcases eq_or_ne (meromorphicOrderAt (cuspFunction h f) 0) ⊤ with htop | hne
  · rw [MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top htop, leadingCoeffAtInfty_congr
      ((orderAtInfty_eq_top_iff_eventuallyEq_zero hh hper hf).mp
        ((orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf).mpr htop)),
      leadingCoeffAtInfty_zero]
  · have ha := hf.meromorphicTrailingCoeffAt_ne_zero hne
    lift meromorphicOrderAt (cuspFunction h f) 0 to ℤ using hne with n hn
    exact leadingCoeffAtInfty_eq_of_tendsto_cexp_mul ha
      (tendsto_cexp_mul_trailingCoeff hh hper hf hn.symm)

/-- **Uniform remainder at the cusp.** Let `f` be `h`-periodic and meromorphic at the cusp, of order
`v` at infinity, read as `0` if the order is `⊤`, and with leading coefficient `a`. Then
`exp (-2 π i v τ) f τ = a + O(exp (-2 π Im τ / h))` as `Im τ → ∞`, uniformly in `Re τ`. -/
theorem isBigO_cexp_mul_sub_leadingCoeffAtInfty (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    (fun τ : ℍ ↦ cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ -
      leadingCoeffAtInfty f) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im / h)) := by
  rcases eq_or_ne (meromorphicOrderAt (cuspFunction h f) 0) ⊤ with htop | hne
  · have h0 := (orderAtInfty_eq_top_iff_eventuallyEq_zero hh hper hf).mp
      ((orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf).mpr htop)
    refine (isBigO_zero _ _).congr' (h0.mono fun τ hτ ↦ ?_) .rfl
    simp [hτ, leadingCoeffAtInfty_congr h0]
  · rw [leadingCoeffAtInfty_eq_meromorphicTrailingCoeffAt hh hper hf]
    lift meromorphicOrderAt (cuspFunction h f) 0 to ℤ using hne with n hn
    simpa only [orderAtInfty_eq_of_meromorphicOrderAt_eq hh hper hf hn.symm, EReal.toReal_coe]
      using isBigO_cexp_mul_sub_trailingCoeff hh hper hf hn.symm

/-- For a function meromorphic at the cusp, the limit defining the leading coefficient exists. -/
theorem tendsto_cexp_mul_leadingCoeffAtInfty (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    Tendsto (fun τ : ℍ ↦ cexp (-(2 * π * I * (orderAtInfty f).toReal * τ)) * f τ) atImInfty
      (𝓝 (leadingCoeffAtInfty f)) :=
  tendsto_of_isBigO_sub hh (isBigO_cexp_mul_sub_leadingCoeffAtInfty hh hper hf)

/-- The leading coefficient at `i∞` of a function meromorphic at the cusp vanishes exactly when the
order at infinity is `⊤`. -/
theorem leadingCoeffAtInfty_eq_zero_iff (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    leadingCoeffAtInfty f = 0 ↔ orderAtInfty f = ⊤ := by
  rw [leadingCoeffAtInfty_eq_meromorphicTrailingCoeffAt hh hper hf,
    orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf]
  refine ⟨fun h0 ↦ ?_, MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top⟩
  by_contra hne
  exact hf.meromorphicTrailingCoeffAt_ne_zero hne h0

/-- The leading coefficient at `i∞` is the leading coefficient of the Laurent `q`-expansion, in any
width. -/
theorem leadingCoeffAtInfty_eq_leadingCoeff_laurentQExpansion (hh : 0 < h)
    (hper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    leadingCoeffAtInfty f = (laurentQExpansion h f).leadingCoeff := by
  rcases eq_or_ne (laurentQExpansion h f) 0 with h0 | hne
  · rw [h0, HahnSeries.leadingCoeff_zero, leadingCoeffAtInfty_eq_zero_iff hh hper hf,
      orderAtInfty_eq_top_iff_meromorphicOrderAt_eq_top hh hper hf,
      ← orderTop_laurentQExpansion hf, h0, HahnSeries.orderTop_zero]
  set n := (laurentQExpansion h f).order
  have hlim := tendsto_laurentQExpansion_coeff_zero (f := fun τ ↦ 𝕢 h τ ^ (-n) * f τ) hh ?_
    (meromorphicAt_cuspFunction_qParam_zpow_mul hf (-n)) ?_
  · rw [laurentQExpansion_qParam_zpow_mul hh hf, HahnSeries.coeff_single_mul, one_mul, zero_sub,
      neg_neg, ← HahnSeries.leadingCoeff_eq] at hlim
    refine leadingCoeffAtInfty_eq_of_tendsto_cexp_mul (v := n / h)
      (HahnSeries.leadingCoeff_ne_zero.mpr hne) ?_
    simpa only [cexp_neg_two_pi_I_div_mul] using hlim
  · exact fun z ↦ by
      simpa using congrArg₂ (fun a b ↦ a ^ (-n) * b) (periodic_qParam_comp_ofComplex z) (hper z)
  · rw [laurentQExpansion_qParam_zpow_mul hh hf, HahnSeries.zero_le_orderTop_iff,
      HahnSeries.order_single_mul_of_isRegular isRegular_one hne, neg_add_cancel]

/-- A function meromorphic at the cusp whose order at infinity is finite has that order as its exact
exponential rate. -/
theorem isTheta_exp_toReal_orderAtInfty (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (hne : orderAtInfty f ≠ ⊤) :
    f =Θ[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * (orderAtInfty f).toReal)) :=
  isTheta_exp_of_tendsto_cexp_mul ((leadingCoeffAtInfty_eq_zero_iff hh hper hf).not.mpr hne)
    (tendsto_cexp_mul_leadingCoeffAtInfty hh hper hf)

/-- For a function meromorphic at the cusp, the supremum defining the order at infinity is attained:
`f` is `O(exp (-2 π t Im τ))` exactly when its order is at least `t`. -/
theorem isBigO_exp_iff_le_orderAtInfty (hh : 0 < h) (hper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (t : ℝ) :
    f =O[atImInfty] (fun τ ↦ Real.exp (-(2 * π * τ.im * t))) ↔ t ≤ orderAtInfty f := by
  refine ⟨le_orderAtInfty_of_isBigO, fun ht ↦ ?_⟩
  rcases eq_or_ne (orderAtInfty f) ⊤ with htop | hne
  · exact orderAtInfty_eq_top_iff.mp htop t
  refine (isTheta_exp_toReal_orderAtInfty hh hper hf hne).isBigO.trans (.of_bound' (.of_forall
    fun τ ↦ ?_))
  rw [← EReal.coe_toReal hne (orderAtInfty_ne_bot hh hper hf), EReal.coe_le_coe_iff] at ht
  simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, neg_le_neg_iff]
  gcongr

/-! ### Products with a function meromorphic at the cusp -/

/-- The order at infinity of a product is the sum of the orders, as soon as one factor is
meromorphic at the cusp and the other does not have order `⊥`. -/
theorem orderAtInfty_mul (hf : orderAtInfty f ≠ ⊥) (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    orderAtInfty (f * g) = orderAtInfty f + orderAtInfty g := by
  rcases eq_or_ne (orderAtInfty g) ⊤ with hg0 | hg0
  · have h0 := (orderAtInfty_eq_top_iff_eventuallyEq_zero hh hper hg).mp hg0
    rw [hg0, EReal.add_top_iff_ne_bot.mpr hf, ← orderAtInfty_zero (E := ℂ)]
    exact EventuallyEq.isTheta (h0.mono fun τ hτ ↦ by simp [hτ]) |>.orderAtInfty_eq
  · exact orderAtInfty_mul_of_leadingCoeffAtInfty_ne_zero f
      ((leadingCoeffAtInfty_eq_zero_iff hh hper hg).not.mpr hg0)

/-- The leading coefficient at `i∞` of a product is the product of the leading coefficients, as soon
as one factor is meromorphic at the cusp. -/
theorem leadingCoeffAtInfty_mul (f : ℍ → ℂ) (hh : 0 < h) (hper : Periodic (g ∘ ofComplex) h)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    leadingCoeffAtInfty (f * g) = leadingCoeffAtInfty f * leadingCoeffAtInfty g := by
  rcases eq_or_ne (leadingCoeffAtInfty g) 0 with hg0 | hg0
  · have h0 := (orderAtInfty_eq_top_iff_eventuallyEq_zero hh hper hg).mp
      ((leadingCoeffAtInfty_eq_zero_iff hh hper hg).mp hg0)
    rw [hg0, mul_zero, ← leadingCoeffAtInfty_zero]
    exact leadingCoeffAtInfty_congr (h0.mono fun τ hτ ↦ by simp [hτ])
  · exact leadingCoeffAtInfty_mul_of_ne_zero f hg0

end TauCeti.UpperHalfPlane
