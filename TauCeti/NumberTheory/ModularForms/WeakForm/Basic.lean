/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.StrictLevel
public import TauCeti.NumberTheory.ModularForms.MulDiscriminant
public import TauCeti.NumberTheory.ModularForms.QExpansion.CuspAlgebra
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Wohlfahrt

/-!
# Weak forms on subgroups of `SL₂(ℤ)`

A **weak form** of integral weight `k` on a subgroup `Γ ≤ SL₂(ℤ)` (`TauCeti.IsWeakForm Γ k f`) is
a holomorphic function `f` on the upper half-plane with `f ∣[k] γ = f` for every `γ ∈ Γ`, such that
for every `g ∈ SL₂(ℤ)` the translate `f ∣[k] g` grows at most exponentially,
`O(exp (C · Im τ))` for some real `C`, as `Im τ → ∞`. Unlike a modular form, a weak form may have
poles at the cusps, but it has no poles in the upper half-plane. A weak form of weight `0` is a
weakly holomorphic modular function. These are the objects of the unbounded denominators theorem of
Calegari, Dimitrov and Tang, which concerns arbitrary finite-index subgroups `Γ`, congruence or
not.

For finite-index `Γ`, the growth condition is the familiar condition that each cusp germ is
meromorphic: every `f ∣[k] g` is periodic with period the strict level of `Γ`
(`TauCeti.periodic_slash_comp_ofComplex`), and a weak form is a holomorphic `Γ`-invariant
function such that for every `g` the cusp function of `f ∣[k] g` in `exp (2 π i τ / h)`, for some
period `h ≥ 1`, is meromorphic at `0` (`TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction`). So
its Laurent expansion at every cusp has finite principal part.

Weak forms are stable under restriction to a subgroup, sums, scalar multiples, products (adding
the weights) and powers, and slashing by `g ∈ SL₂(ℤ)` takes a weak form on `Γ` to one on
`g⁻¹ Γ g`. On a finite-index `Γ`, the inverse of a weak form without zeros on `ℍ` is a weak form of
the opposite weight, since its cusp germs are meromorphic, so weak forms are also stable under
quotients by weak forms without zeros on `ℍ`. For finite-index `Γ` the modular forms are exactly
the weak forms bounded at every cusp (`TauCeti.exists_modularForm_coe_eq_iff`). The inverse `Δ⁻¹`
of the discriminant is a weak form of weight `-12` on `SL₂(ℤ)` that is unbounded at `i∞`, hence not
a modular form. In odd weight a weak form on a subgroup containing `-1` vanishes.

Conversely, the poles of a weak form at the cusps can be cleared with a power of `Δ`: on a
finite-index `Γ`, `f` is a weak form of weight `k` exactly when `f Δᵐ` is a modular form of weight
`k + 12 m` for some `m` (`TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow`),
and then every sufficiently large `m` works. Since `Δ` vanishes nowhere on `ℍ`, `f` is recovered as
`f Δᵐ · Δ⁻ᵐ`. The exponent is uniform over the cusps because the growth rates of a weak form at the
cusps are bounded by a single constant (`TauCeti.IsWeakForm.exists_forall_isBigO_exp`): the
translate `f ∣[k] g` depends only on the coset `Γ g`, of which there are finitely many. No
hypothesis on `-1 ∈ Γ` or on the regularity of the cusps is needed.

## Main declarations

* `TauCeti.IsWeakForm`: the predicate.
* `TauCeti.IsWeakForm.mono`, `TauCeti.IsWeakForm.add`, `TauCeti.IsWeakForm.smul`,
  `TauCeti.IsWeakForm.mul`, `TauCeti.IsWeakForm.pow`, `TauCeti.IsWeakForm.aeval`: closure
  properties.
* `TauCeti.IsWeakForm.of_slash_eq`: a weak form on one subgroup that is invariant under another is
  a weak form on the other; `TauCeti.IsWeakForm.closure`: invariance under a set of generators
  suffices; `TauCeti.IsWeakForm.adjoinNegOne`: in even weight, a weak form on `Γ` is one on `±Γ`.
* `TauCeti.IsWeakForm.slash`: slashing by `g` gives a weak form on the conjugate `g⁻¹ Γ g`;
  `TauCeti.IsWeakForm.slash_of_normal`: on a normal subgroup, a weak form on `Γ` itself.
* `TauCeti.IsWeakForm.Gamma_of_isCongruenceSubgroup`: a weak form on a congruence subgroup and on a
  subgroup containing every conjugate of `T ^ N` is a weak form on `Γ(N)`.
* `ModularFormClass.isWeakForm`, `TauCeti.exists_modularForm_coe_eq_iff`: modular forms are the
  weak forms bounded at every cusp; `TauCeti.exists_cuspForm_coe_eq_iff`: cusp forms are those
  vanishing at every cusp.
* `TauCeti.IsWeakForm.meromorphicAt_cuspFunction`: a weak form is meromorphic at `i∞`, at every
  period.
* `TauCeti.IsWeakForm.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem`: meromorphy at any
  natural period for which the conjugated translation belongs to `Γ` (the corresponding general
  periodicity lemma is in `ModularForms.Cusps.Basic`).
* `TauCeti.IsWeakForm.periodic_of_strictLevel_dvd`: every multiple of the strict level of `Γ` is a
  period.
* `TauCeti.IsWeakForm.meromorphicAt_cuspFunction_slash`,
  `TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction`: weak forms are the holomorphic invariant
  functions with meromorphic cusp germs;
  `TauCeti.IsWeakForm.meromorphicAt_cuspFunction_nat_mul_level`: on `Γ(N)`, the cusp function at
  every period `d N` is meromorphic at `0`.
* `TauCeti.isWeakForm_of_norm_le_exp_div_im`: for positive strict level, a holomorphic invariant
  function that is `O(exp (M / Im τ))` near the real line is a weak form.
* `TauCeti.IsWeakForm.mem_periodicCuspMeromorphicSubalgebra`: a weak form of period `h` lies in the
  algebra of holomorphic functions of period `h` whose cusp function is meromorphic at `0`;
  `TauCeti.IsWeakForm.mem_periodicCuspMeromorphicSubalgebra_level`: on `Γ(N)` this holds at period
  `N`.
* `TauCeti.IsWeakForm.eq_of_laurentQExpansion_eq`: a weak form on `Γ(N)`, `N ≠ 0`, is determined by
  its Laurent expansion at `i∞`.
* `TauCeti.IsWeakForm.inv`, `TauCeti.IsWeakForm.div`, `TauCeti.IsWeakForm.zpow`: inverses of,
  quotients by and integer powers of weak forms without zeros on `ℍ`.
* `TauCeti.IsWeakForm.eq_zero_of_neg_one_mem`: in odd weight, a weak form on a subgroup containing
  `-1` vanishes.
* `TauCeti.isWeakForm_inv_discriminant`, `TauCeti.not_exists_modularForm_coe_eq_inv_discriminant`:
  `Δ⁻¹` is a weak form and not a modular form.
* `TauCeti.IsWeakForm.tendsto_slash_atImInfty`, `ModularFormClass.analyticAt_cuspFunction_slash`:
  regularity at the cusps when the Laurent expansion has no negative powers of `q`, and for
  modular forms.
* `TauCeti.IsWeakForm.isBoundedAtImInfty_slash_iff`, `TauCeti.IsWeakForm.isZeroAtImInfty_slash_iff`:
  boundedness and vanishing at the cusps in terms of the Laurent expansions.
* `TauCeti.isWeakForm_discriminant_pow`, `TauCeti.isWeakForm_discriminant_zpow`: every natural
  power `Δ ^ m` is a weak form of weight `12 m` on every subgroup, and every integer power on
  `SL₂(ℤ)`.
* `TauCeti.IsWeakForm.exists_forall_isBigO_exp`: on a finite-index subgroup, one exponential
  growth rate bounds a weak form at every cusp.
* `TauCeti.IsWeakForm.eventually_exists_modularForm_coe_eq_mul_discriminant_pow`,
  `TauCeti.isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow`: multiplying by a
  power of `Δ` clears the poles of a weak form at the cusps, and the weak forms are exactly the
  quotients of modular forms by powers of `Δ`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Theorem 1.0.1, Lemma 4.2.2, Definition 7.4.3 and Lemma 7.4.4.
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §1.2 and §2.4.
-/

public section

open UpperHalfPlane ModularForm Filter Asymptotics Function Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Pointwise

namespace TauCeti

variable {Γ Γ' : Subgroup SL(2, ℤ)} {k l : ℤ} {f f' : ℍ → ℂ}

/-- A **weak form** of weight `k` on a subgroup `Γ` of `SL₂(ℤ)`: a holomorphic function on the
upper half-plane, invariant under the weight-`k` slash action of `Γ`, such that its slash by every
`g ∈ SL₂(ℤ)` grows at most exponentially, `O(exp (C · Im τ))` for some real `C`, as
`Im τ → ∞`. For finite-index `Γ` this says that every cusp germ is meromorphic
(`TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction`); poles at the cusps are allowed, poles in
the upper half-plane are not. -/
structure IsWeakForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- A weak form is holomorphic on the upper half-plane. -/
  mdifferentiable : MDiff f
  /-- A weak form is invariant under the weight-`k` slash action of `Γ`. -/
  slash_eq : ∀ γ ∈ Γ, f ∣[k] γ = f
  /-- A weak form grows at most exponentially at every cusp. -/
  exists_isBigO_exp : ∀ g : SL(2, ℤ), ∃ C : ℝ,
    (f ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)

/-! ### Closure properties -/

namespace IsWeakForm

/-- A weak form on `Γ` is a weak form on every subgroup of `Γ`, in the same weight. -/
theorem mono (hf : IsWeakForm Γ k f) (h : Γ' ≤ Γ) : IsWeakForm Γ' k f :=
  ⟨hf.mdifferentiable, fun γ hγ ↦ hf.slash_eq γ (h hγ), hf.exists_isBigO_exp⟩

/-- A scalar weak form satisfies the pointwise weight transformation law on its subgroup. -/
theorem apply_smul (hf : IsWeakForm Γ k f) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    f (γ • τ) = denom γ τ ^ k * f τ := by
  rw [ModularGroup.denom_apply]
  exact (ModularForm.slash_action_eq'_iff k f γ τ).mp (congrFun (hf.slash_eq γ hγ) τ)

/-- A weak form on `Γ'` that is invariant under the weight-`k` slash action of `Γ` is a weak form
on `Γ`: holomorphy and the growth at the cusps do not depend on the group. -/
theorem of_slash_eq (hf : IsWeakForm Γ' k f) (h : ∀ γ ∈ Γ, f ∣[k] γ = f) : IsWeakForm Γ k f :=
  ⟨hf.mdifferentiable, h, hf.exists_isBigO_exp⟩

/-- A weak form on `Γ'` that is invariant under every element of a set `s` is a weak form on the
subgroup generated by `s`: invariance under the generators propagates to products and inverses. -/
theorem closure (hf : IsWeakForm Γ' k f) {s : Set SL(2, ℤ)} (h : ∀ γ ∈ s, f ∣[k] γ = f) :
    IsWeakForm (Subgroup.closure s) k f :=
  -- `SL(2, ℤ)` acts through `mapGL ℝ`, which carries `closure s` to the closure of the image of `s`
  hf.of_slash_eq fun γ hγ ↦ by
    rw [SL_slash]
    exact (SlashInvariantForm.slash_action_generators ((mapGL ℝ).map_closure s)).mpr
      (Set.forall_mem_image.mpr fun γ hγ ↦ (SL_slash ..).symm.trans (h γ hγ)) _
      (Subgroup.mem_map_of_mem _ hγ)

/-- In even weight, a weak form on `Γ` is a weak form on `±Γ`, since `-1` acts trivially. In odd
weight this fails: there a weak form on a subgroup containing `-1` vanishes
(`TauCeti.IsWeakForm.eq_zero_of_neg_one_mem`). -/
theorem adjoinNegOne (hf : IsWeakForm Γ k f) (hk : Even k) : IsWeakForm Γ.adjoinNegOne k f :=
  hf.of_slash_eq fun γ hγ ↦ by
    rcases Subgroup.mem_adjoinNegOne_iff.mp hγ with h | h
    · exact hf.slash_eq γ h
    · simpa [ModularForm.SL_slash_neg, hk.neg_one_zpow] using hf.slash_eq _ h

/-- The sum of two weak forms of the same weight is a weak form. -/
theorem add (hf : IsWeakForm Γ k f) (hf' : IsWeakForm Γ k f') : IsWeakForm Γ k (f + f') where
  mdifferentiable := hf.mdifferentiable.add hf'.mdifferentiable
  slash_eq γ hγ := by rw [SlashAction.add_slash, hf.slash_eq γ hγ, hf'.slash_eq γ hγ]
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
    obtain ⟨C', hC'⟩ := hf'.exists_isBigO_exp g
    refine ⟨max C C', ?_⟩
    rw [SlashAction.add_slash]
    exact (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C C') hC).add
      (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C C') hC')

/-- A scalar multiple of a weak form is a weak form. -/
theorem smul (hf : IsWeakForm Γ k f) (c : ℂ) : IsWeakForm Γ k (c • f) where
  mdifferentiable := hf.mdifferentiable.const_smul c
  slash_eq γ hγ := by rw [SL_smul_slash, hf.slash_eq γ hγ]
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
    exact ⟨C, by rw [SL_smul_slash]; exact hC.const_smul_left c⟩

/-- The negative of a weak form is a weak form. -/
theorem neg (hf : IsWeakForm Γ k f) : IsWeakForm Γ k (-f) := by
  simpa using hf.smul (-1)

/-- The difference of two weak forms of the same weight is a weak form. -/
theorem sub (hf : IsWeakForm Γ k f) (hf' : IsWeakForm Γ k f') : IsWeakForm Γ k (f - f') := by
  simpa [sub_eq_add_neg] using hf.add hf'.neg

/-- The product of weak forms of weights `k` and `l` is a weak form of weight `k + l`. -/
theorem mul (hf : IsWeakForm Γ k f) (hf' : IsWeakForm Γ l f') : IsWeakForm Γ (k + l) (f * f')
    where
  mdifferentiable := hf.mdifferentiable.mul hf'.mdifferentiable
  slash_eq γ hγ := by rw [mul_slash_SL2, hf.slash_eq γ hγ, hf'.slash_eq γ hγ]
  exists_isBigO_exp g := by
    obtain ⟨C, hC⟩ := hf.exists_isBigO_exp g
    obtain ⟨C', hC'⟩ := hf'.exists_isBigO_exp g
    refine ⟨C + C', ?_⟩
    rw [mul_slash_SL2]
    exact (hC.mul hC').congr_right fun τ ↦ by rw [← Real.exp_add, add_mul]

end IsWeakForm

/-- A constant function is a weak form of weight `0`. -/
theorem isWeakForm_const (c : ℂ) : IsWeakForm Γ 0 (fun _ ↦ c) where
  mdifferentiable := mdifferentiable_const
  slash_eq γ _ := is_invariant_const γ c
  exists_isBigO_exp g := ⟨0, by
    -- `is_invariant_const` is stated for `Function.const ℍ c`, which is `fun _ ↦ c`
    rw [show (fun _ : ℍ ↦ c) = Function.const ℍ c from rfl, is_invariant_const]
    exact (isBigO_const_const c (one_ne_zero (α := ℝ)) atImInfty).congr_right fun τ ↦ by simp⟩

/-- The zero function is a weak form of every weight. -/
theorem isWeakForm_zero : IsWeakForm Γ k 0 where
  mdifferentiable := mdifferentiable_const
  slash_eq _ _ := SlashAction.zero_slash _ _
  exists_isBigO_exp _ := ⟨0, by rw [SlashAction.zero_slash]; exact isBigO_zero _ _⟩

namespace IsWeakForm

/-- The `n`-th power of a weak form of weight `k` is a weak form of weight `n * k`. -/
theorem pow (hf : IsWeakForm Γ k f) (n : ℕ) : IsWeakForm Γ (n * k) (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact isWeakForm_const 1
  | succ n ih =>
    rw [pow_succ]
    convert ih.mul hf using 1
    push_cast
    ring

open Polynomial in
/-- A polynomial in a weak form of weight `0` is a weak form of weight `0`. -/
theorem aeval {R : Type*} [CommSemiring R] [Algebra R ℂ] (hf : IsWeakForm Γ 0 f) (P : R[X]) :
    IsWeakForm Γ 0 (Polynomial.aeval f P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    simpa [Pi.algebraMap_def] using (isWeakForm_const (algebraMap R ℂ a)).mul (hf.pow n)

end IsWeakForm

/-! ### Translates by `SL₂(ℤ)` and periodicity -/

/-- If `f` is invariant under the weight-`k` slash action of `Γ`, then every translate
`f ∣[k] g` is periodic with period the strict level of `Γ`. -/
theorem periodic_slash_comp_ofComplex (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) (g : SL(2, ℤ)) :
    Periodic ((f ∣[k] g) ∘ ofComplex) Γ.strictLevel :=
  periodic_slash_of_conj_T_pow_mem hf (Γ.conj_T_pow_strictLevel_mem g)

namespace IsWeakForm

/-- Slashing a weak form on `Γ` by `g ∈ SL₂(ℤ)` gives a weak form on the conjugate
`g⁻¹ Γ g`, in the same weight. -/
theorem slash (hf : IsWeakForm Γ k f) (g : SL(2, ℤ)) :
    IsWeakForm (ConjAct.toConjAct g⁻¹ • Γ) k (f ∣[k] g) where
  mdifferentiable := by
    rw [SL_slash]
    exact hf.mdifferentiable.slash k _
  slash_eq γ hγ := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
      ConjAct.toConjAct_smul] at hγ
    rw [← SlashAction.slash_mul, show g * γ = g * γ * g⁻¹ * g by group, SlashAction.slash_mul,
      hf.slash_eq _ hγ]
  exists_isBigO_exp g' := by
    rw [← SlashAction.slash_mul]
    exact hf.exists_isBigO_exp (g * g')

/-- Slashing a weak form on a normal subgroup `Γ` by `g ∈ SL₂(ℤ)` gives a weak form on `Γ`. -/
theorem slash_of_normal [Γ.Normal] (hf : IsWeakForm Γ k f) (g : SL(2, ℤ)) :
    IsWeakForm Γ k (f ∣[k] g) := by
  simpa only [Subgroup.Normal.conjAct ‹Γ.Normal›] using hf.slash g

/-- **Lowering the level of a weak form on a congruence subgroup.** Let `f` be a weak form both on
a congruence subgroup `Γ` and on a subgroup `Γ'` that contains every `SL(2, ℤ)`-conjugate of
`T ^ N`, and need not be a congruence subgroup. Then `f` is a weak form on `Γ(N)`: the congruence
subgroup generated by `Γ'` and some `Γ(M) ≤ Γ` contains `Γ(N)` by Wohlfahrt's theorem. -/
theorem Gamma_of_isCongruenceSubgroup (hf : IsWeakForm Γ k f)
    (hΓ : CongruenceSubgroup.IsCongruenceSubgroup Γ) (hf' : IsWeakForm Γ' k f) {N : ℕ}
    (hN : Γ'.strictLevel ∣ N) : IsWeakForm (CongruenceSubgroup.Gamma N) k f := by
  obtain ⟨M, hM, hle⟩ := hΓ
  have hcong : CongruenceSubgroup.IsCongruenceSubgroup (Γ' ⊔ CongruenceSubgroup.Gamma M) :=
    ⟨M, hM, le_sup_right⟩
  refine IsWeakForm.mono (hf.of_slash_eq (Γ := Γ' ⊔ CongruenceSubgroup.Gamma M) fun γ hγ ↦ ?_)
    (hcong.Gamma_le_iff_strictLevel_dvd.mpr ((Subgroup.strictLevel_dvd_of_le le_sup_left).trans hN))
  obtain ⟨α, hα, β, hβ, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hγ
  rw [SlashAction.slash_mul, hf'.slash_eq α hα, hf.slash_eq β (hle hβ)]

/-- The cusp function at `i∞` of a weak form is meromorphic at `0`, at every period of the weak
form. -/
theorem meromorphicAt_cuspFunction (hf : IsWeakForm Γ k f) {h : ℝ}
    (hper : Periodic (f ∘ ofComplex) h) : MeromorphicAt (cuspFunction h f) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact (analyticAt_const.congr
      (UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos hh f).symm).meromorphicAt
  obtain ⟨C, hC⟩ := hf.exists_isBigO_exp 1
  rw [SlashAction.slash_one] at hC
  exact UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp hh hper
    (.of_forall hf.mdifferentiable) hC

/-- If `g Tᵖ g⁻¹ ∈ Γ`, the cusp function of the weak form `f ∣[k] g` at period `p`
is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem (hf : IsWeakForm Γ k f)
    {g : SL(2, ℤ)} {p : ℕ} (hΓ : g * ModularGroup.T ^ p * g⁻¹ ∈ Γ) :
    MeromorphicAt (cuspFunction p (f ∣[k] g)) 0 :=
  (hf.slash g).meromorphicAt_cuspFunction (periodic_slash_of_conj_T_pow_mem hf.slash_eq hΓ)

/-- For every `g`, the cusp function of `f ∣[k] g` in `exp (2 π i τ / N)`, for `N` the strict level
of `Γ`, is meromorphic at `0`. When `N ≠ 0`, for instance when `Γ` has finite index, this says that
the cusp germ of the weak form at every cusp is meromorphic; at `N = 0` it holds for every function
(`TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zero_period`). -/
theorem meromorphicAt_cuspFunction_slash (hf : IsWeakForm Γ k f) (g : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction Γ.strictLevel (f ∣[k] g)) 0 :=
  hf.meromorphicAt_cuspFunction_slash_of_conj_T_pow_mem (Γ.conj_T_pow_strictLevel_mem g)

/-- A weak form on `Γ` has every multiple of the strict level of `Γ` as a period. -/
theorem periodic_of_strictLevel_dvd (hf : IsWeakForm Γ k f) {n : ℕ} (hn : Γ.strictLevel ∣ n) :
    Periodic (f ∘ ofComplex) n := by
  obtain ⟨c, rfl⟩ := hn
  rw [mul_comm, Nat.cast_mul]
  simpa only [SlashAction.slash_one] using
    (periodic_slash_comp_ofComplex hf.slash_eq 1).nat_mul c

/-- A weak form on `Γ(N)` has period `N`. -/
theorem periodic_level {N : ℕ} (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) :
    Function.Periodic (f ∘ ofComplex) N :=
  hf.periodic_of_strictLevel_dvd (CongruenceSubgroup.strictLevel_Gamma N).dvd

/-- The cusp function of a weak form on `Γ(N)` at period `N` is meromorphic at `0`. At the
degenerate period `N = 0` this holds for every function
(`TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_zero_period`). -/
theorem meromorphicAt_cuspFunction_level {N : ℕ}
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) :
    _root_.MeromorphicAt (cuspFunction N f) 0 :=
  hf.meromorphicAt_cuspFunction hf.periodic_level

/-- A weak form of period `h`, of any weight, lies in the algebra of holomorphic functions of period
`h` whose cusp function at period `h` is meromorphic at `0`. -/
theorem mem_periodicCuspMeromorphicSubalgebra (hf : IsWeakForm Γ k f) {h : ℝ}
    (hper : Periodic (f ∘ ofComplex) h) : f ∈ UpperHalfPlane.periodicCuspMeromorphicSubalgebra h :=
  UpperHalfPlane.mem_periodicCuspMeromorphicSubalgebra.mpr
    ⟨hf.mdifferentiable, hper, hf.meromorphicAt_cuspFunction hper⟩

/-- A weak form on `Γ(N)`, of any weight, lies in the algebra of holomorphic functions of period `N`
whose cusp function at period `N` is meromorphic at `0`. -/
theorem mem_periodicCuspMeromorphicSubalgebra_level {N : ℕ}
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) :
    f ∈ UpperHalfPlane.periodicCuspMeromorphicSubalgebra N :=
  hf.mem_periodicCuspMeromorphicSubalgebra hf.periodic_level

/-- **The `q`-expansion principle**: a weak form on `Γ(N)`, `N ≠ 0`, is determined by its Laurent
expansion at `i∞` in `exp (2 π i τ / N)`. The weights of the two weak forms need not be assumed
equal. -/
theorem eq_of_laurentQExpansion_eq {N : ℕ} [NeZero N]
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f)
    (hf' : IsWeakForm (CongruenceSubgroup.Gamma N) l f')
    (h : UpperHalfPlane.laurentQExpansion N f = UpperHalfPlane.laurentQExpansion N f') :
    f = f' :=
  UpperHalfPlane.eq_of_laurentQExpansion_eq (Nat.cast_pos.mpr (NeZero.pos N))
    hf.mdifferentiable hf'.mdifferentiable
    hf.meromorphicAt_cuspFunction_level hf'.meromorphicAt_cuspFunction_level h

/-- The cusp function of a weak form on `Γ(N)` at any multiple `d N` of the period `N` is
meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_nat_mul_level {N : ℕ}
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) (d : ℕ) :
    _root_.MeromorphicAt (cuspFunction (d * N) f) 0 :=
  hf.meromorphicAt_cuspFunction (by simpa using hf.periodic_level.nat_mul d)

/-- On a finite-index subgroup, a translate `f ∣[k] g` of a weak form whose Laurent expansion at
`∞` in `exp (2 π i τ / N)`, for `N` the strict level of `Γ`, has no negative powers of `q` tends
at `i∞` to the constant coefficient of that expansion. -/
theorem tendsto_slash_atImInfty [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (g : SL(2, ℤ))
    (h0 : 0 ≤ (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[k] g)).orderTop) :
    Tendsto (f ∣[k] g) atImInfty
      (nhds ((UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[k] g)).coeff 0)) :=
  UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero (by exact_mod_cast Γ.strictLevel_pos)
    (periodic_slash_comp_ofComplex hf.slash_eq g) (hf.meromorphicAt_cuspFunction_slash g) h0

/-- On a finite-index subgroup, a translate `f ∣[k] g` of a weak form is bounded at `i∞` exactly
when its Laurent expansion in `exp (2 π i τ / N)`, for `N` the strict level of `Γ`, has no negative
powers. -/
theorem isBoundedAtImInfty_slash_iff [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty (f ∣[k] g) ↔
      0 ≤ (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[k] g)).orderTop :=
  UpperHalfPlane.isBoundedAtImInfty_iff_orderTop_laurentQExpansion_nonneg
    (by exact_mod_cast Γ.strictLevel_pos) (periodic_slash_comp_ofComplex hf.slash_eq g)
    (hf.meromorphicAt_cuspFunction_slash g)

/-- On a finite-index subgroup, a translate `f ∣[k] g` of a weak form tends to `0` at `i∞` exactly
when its Laurent expansion in `exp (2 π i τ / N)`, for `N` the strict level of `Γ`, has only
positive powers. -/
theorem isZeroAtImInfty_slash_iff [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (g : SL(2, ℤ)) :
    IsZeroAtImInfty (f ∣[k] g) ↔
      0 < (UpperHalfPlane.laurentQExpansion Γ.strictLevel (f ∣[k] g)).orderTop :=
  UpperHalfPlane.isZeroAtImInfty_iff_orderTop_laurentQExpansion_pos
    (by exact_mod_cast Γ.strictLevel_pos) (periodic_slash_comp_ofComplex hf.slash_eq g)
    (hf.meromorphicAt_cuspFunction_slash g)

end IsWeakForm

/-- **Weak forms have meromorphic cusp germs.** On a finite-index subgroup `Γ`, a function `f` is a
weak form of weight `k` exactly when it is holomorphic and `Γ`-invariant in weight `k`, and for
every `g ∈ SL₂(ℤ)` the translate `f ∣[k] g` has a period `h ≥ 1` for which its cusp function in
`exp (2 π i τ / h)` is meromorphic at `0`. -/
theorem isWeakForm_iff_meromorphicAt_cuspFunction [Γ.FiniteIndex] :
    IsWeakForm Γ k f ↔ MDiff f ∧ (∀ γ ∈ Γ, f ∣[k] γ = f) ∧
      ∀ g : SL(2, ℤ), ∃ h : ℕ, 0 < h ∧ Periodic ((f ∣[k] g) ∘ ofComplex) h ∧
        MeromorphicAt (cuspFunction h (f ∣[k] g)) 0 := by
  refine ⟨fun hf ↦ ⟨hf.mdifferentiable, hf.slash_eq, fun g ↦ ⟨Γ.strictLevel, Γ.strictLevel_pos,
    periodic_slash_comp_ofComplex hf.slash_eq g, hf.meromorphicAt_cuspFunction_slash g⟩⟩,
    fun ⟨hhol, hinv, hmero⟩ ↦ ⟨hhol, hinv, fun g ↦ ?_⟩⟩
  obtain ⟨h, hh, hper, hm⟩ := hmero g
  exact UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction (by exact_mod_cast hh)
    hper hm

/-- Package a holomorphic scalar with full-group slash invariance and a meromorphic cusp. -/
theorem isWeakForm_top_of_meromorphicAt_cuspFunction {k : ℤ} {H : ℍ → ℂ} (hhol : MDiff H)
    (hinv : ∀ γ : SL(2, ℤ), H ∣[k] γ = H)
    (hmero : MeromorphicAt (UpperHalfPlane.cuspFunction 1 H) 0) :
    IsWeakForm (⊤ : Subgroup SL(2, ℤ)) k H := by
  apply TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
  refine ⟨hhol, fun γ _ ↦ hinv γ, fun γ ↦ ?_⟩
  refine ⟨1, by omega, ?_, ?_⟩
  · simpa only [Subgroup.strictLevel_top, Nat.cast_one] using
      TauCeti.periodic_slash_comp_ofComplex (Γ := ⊤) (fun g _ ↦ hinv g) γ
  · simpa only [hinv γ, Nat.cast_one] using hmero

/-- **Growth near the real line controls every cusp.** Let `f` be a holomorphic function on the
upper half-plane, invariant in weight `k` under a subgroup `Γ` of positive strict level. If
`‖f τ‖ ≤ C exp (M / Im τ)` for small `Im τ`, uniformly in `Re τ`, then `f` is a weak form. No
condition at the cusp `∞` is needed, since `∞` is `Γ`-equivalent to a finite cusp. -/
theorem isWeakForm_of_norm_le_exp_div_im [NeZero Γ.strictLevel] (hhol : MDiff f)
    (hinv : ∀ γ ∈ Γ, f ∣[k] γ = f) {C M δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ τ : ℍ, τ.im < δ → ‖f τ‖ ≤ C * Real.exp (M / τ.im)) : IsWeakForm Γ k f := by
  refine ⟨hhol, hinv, fun g ↦ ?_⟩
  -- replace `g` by a matrix `σ = γ g` that sends `∞` to a finite cusp
  obtain ⟨γ, hγ, hc⟩ := Γ.exists_mem_mul_lowerLeft_ne_zero g
  rw [← hinv γ hγ, ← SlashAction.slash_mul]
  set σ := γ * g
  have hN : (0 : ℝ) < Γ.strictLevel := Nat.cast_pos.2 (NeZero.pos _)
  set A : ℝ := |(σ 1 0 : ℝ)| * (Γ.strictLevel + 1) + |(σ 1 1 : ℝ)|
  refine ⟨|M| * A ^ 2 + k.natAbs * A, UpperHalfPlane.isBigO_exp_of_periodic_of_strip_bound
    (A := |C|) (C := max 1 (δ⁻¹ + 1)) hN (periodic_slash_comp_ofComplex hinv σ)
    fun τ h₀ h₁ hτ ↦ ?_⟩
  have hτ₁ : 1 ≤ τ.im := (le_max_left _ _).trans hτ
  obtain ⟨hlow, hup⟩ := UpperHalfPlane.norm_denom_mem_Icc hc h₀ h₁ hτ₁
  have hdn : 1 ≤ ‖denom σ τ‖ := hτ₁.trans hlow
  have hpow : ‖denom σ τ ^ (-k)‖ ≤ Real.exp (k.natAbs * A * τ.im) := by
    rw [norm_zpow, mul_assoc, Real.exp_natCast_mul]
    calc ‖denom σ τ‖ ^ (-k) ≤ ‖denom σ τ‖ ^ (k.natAbs : ℤ) :=
          zpow_le_zpow_right₀ hdn (by omega)
      _ ≤ _ := by
        rw [zpow_natCast]
        gcongr
        exact hup.trans ((lt_add_one _).le.trans (Real.add_one_le_exp _))
  rw [ModularForm.SL_slash_apply, norm_mul, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (UpperHalfPlane.norm_smul_le_exp_of_norm_le_exp_div_im hδ hf hc h₀ h₁ hτ) hpow
    (norm_nonneg _) (by positivity)

/-! ### Inverses and quotients -/

namespace IsWeakForm

/-- On a finite-index subgroup, the inverse of a weak form without zeros on `ℍ` is a weak form of
the opposite weight: its cusp germs are the inverses of the meromorphic cusp germs of `f`. -/
theorem inv [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (hf₀ : ∀ τ, f τ ≠ 0) :
    IsWeakForm Γ (-k) f⁻¹ := by
  have hslash (g : SL(2, ℤ)) : f⁻¹ ∣[-k] g = (f ∣[k] g)⁻¹ := by
    simpa only [neg_neg] using ModularForm.inv_slash_SL2 (-k) g f
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr ⟨hf.mdifferentiable.inv hf₀,
    fun γ hγ ↦ by rw [hslash, hf.slash_eq γ hγ], fun g ↦
      ⟨Γ.strictLevel, Γ.strictLevel_pos, ?_, ?_⟩⟩
  · rw [hslash]
    exact (periodic_slash_comp_ofComplex hf.slash_eq g).comp (·⁻¹)
  · rw [hslash]
    exact UpperHalfPlane.meromorphicAt_cuspFunction_inv (hf.meromorphicAt_cuspFunction_slash g)

/-- On a finite-index subgroup, the quotient of a weak form by a weak form without zeros on `ℍ` is
a weak form, of the difference of the weights. -/
theorem div [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (hf' : IsWeakForm Γ l f')
    (hf'₀ : ∀ τ, f' τ ≠ 0) : IsWeakForm Γ (k - l) (f / f') := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hf.mul (hf'.inv hf'₀)

/-- On a finite-index subgroup, the integer power `f ^ n` of a weak form of weight `k` without
zeros on `ℍ` is a weak form of weight `n * k`. -/
theorem zpow [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) (hf₀ : ∀ τ, f τ ≠ 0) (n : ℤ) :
    IsWeakForm Γ (n * k) (f ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa only [zpow_natCast] using hf.pow m
  · simpa only [zpow_neg, zpow_natCast, inv_pow, mul_neg, neg_mul] using (hf.inv hf₀).pow m

end IsWeakForm

/-! ### Odd weight -/

/-- In odd weight, a weak form on a subgroup containing `-1` vanishes. -/
theorem IsWeakForm.eq_zero_of_neg_one_mem (hf : IsWeakForm Γ k f) (hΓ : -1 ∈ Γ) (hk : Odd k) :
    f = 0 :=
  ModularForm.eq_zero_of_slash_neg_one_eq (hf.slash_eq _ hΓ) hk

/-! ### Modular forms -/

/-- The function underlying a modular form on a finite-index subgroup `Γ`, or more generally an
element of any `ModularFormClass` such as a cusp form, is a weak form on `Γ` of the same weight. -/
theorem _root_.ModularFormClass.isWeakForm {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (Γ.map (mapGL ℝ)) k] [Γ.FiniteIndex] (f : F) : IsWeakForm Γ k f where
  mdifferentiable := ModularFormClass.holo f
  slash_eq γ hγ := by
    rw [SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  exists_isBigO_exp g :=
    ⟨0, (ModularFormClass.bdd_at_infty_slash f g).trans (isBigO_of_le _ fun _ ↦ by simp)⟩

/-- A level-one modular form is a weak form of the same weight on the full modular group. -/
theorem _root_.ModularForm.isWeakForm_top (f : ModularForm 𝒮ℒ k) : IsWeakForm ⊤ k f :=
  ModularFormClass.isWeakForm (Γ := ⊤)
    (f.restrict (𝒢 := (⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) (Subgroup.map_le_range _ _))

/-- On a finite-index subgroup `Γ`, every translate `f ∣[k] g`, `g ∈ SL₂(ℤ)`, of a modular form
`f` has a cusp function in `exp (2 π i τ / N)`, for `N` the strict level of `Γ`, analytic at
`0`. -/
theorem _root_.ModularFormClass.analyticAt_cuspFunction_slash {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (Γ.map (mapGL ℝ)) k] [Γ.FiniteIndex] (f : F) (g : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction Γ.strictLevel (f ∣[k] g)) 0 := by
  have hf := ModularFormClass.isWeakForm (Γ := Γ) f
  exact analyticAt_cuspFunction_zero (by exact_mod_cast Γ.strictLevel_pos)
    (periodic_slash_comp_ofComplex hf.slash_eq g) (hf.slash g).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f g)

/-- **Modular forms are the weak forms bounded at every cusp.** On a finite-index subgroup `Γ`, a
function is the function of a modular form of weight `k` on `Γ` exactly when it is a weak form of
weight `k` on `Γ` whose translates `f ∣[k] g`, `g ∈ SL₂(ℤ)`, are all bounded at `i∞`. The modular
form is then unique, since a modular form is determined by its function. -/
theorem exists_modularForm_coe_eq_iff [Γ.FiniteIndex] :
    (∃ F : ModularForm Γ k, ⇑F = f) ↔
      IsWeakForm Γ k f ∧ ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] g) := by
  refine ⟨?_, fun ⟨hf, hbdd⟩ ↦ ?_⟩
  · rintro ⟨F, rfl⟩
    exact ⟨ModularFormClass.isWeakForm F, fun g ↦ ModularFormClass.bdd_at_infty_slash F g⟩
  refine ⟨{ toFun := f
            slash_action_eq' := ?_
            holo' := hf.mdifferentiable
            bdd_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hf.slash_eq γ hγ
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hbdd γ

/-- **Cusp forms are the weak forms vanishing at every cusp.** On a finite-index subgroup `Γ`, a
function is the function of a cusp form of weight `k` on `Γ` exactly when it is a weak form of
weight `k` on `Γ` whose translates `f ∣[k] g`, `g ∈ SL₂(ℤ)`, all tend to `0` at `i∞`. -/
theorem exists_cuspForm_coe_eq_iff [Γ.FiniteIndex] :
    (∃ F : CuspForm Γ k, ⇑F = f) ↔
      IsWeakForm Γ k f ∧ ∀ g : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] g) := by
  refine ⟨?_, fun ⟨hf, hzero⟩ ↦ ?_⟩
  · rintro ⟨F, rfl⟩
    exact ⟨ModularFormClass.isWeakForm F, fun g ↦ CuspFormClass.zero_at_infty_slash F g⟩
  obtain ⟨F, rfl⟩ := exists_modularForm_coe_eq_iff.mpr
    ⟨hf, fun g ↦ (hzero g).isBoundedAtImInfty⟩
  obtain ⟨G, rfl⟩ := (ModularForm.isCuspForm_iff F).mpr fun {c} hc ↦ by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hzero γ
  exact ⟨G, funext fun z ↦ (CuspForm.toModularFormₗ_apply G z).symm⟩

/-! ### The discriminant and its inverse -/

/-- The discriminant `Δ` is a weak form of weight `12` on `SL₂(ℤ)`. -/
theorem isWeakForm_discriminant : IsWeakForm ⊤ 12 discriminant where
  mdifferentiable := CuspForm.discriminant.holo'
  slash_eq γ _ := discriminant_slash γ
  exists_isBigO_exp g := ⟨0, by
    rw [discriminant_slash]
    exact discriminant_isZeroAtImInfty.isBoundedAtImInfty.trans
      (isBigO_of_le _ fun _ ↦ by simp)⟩

/-- The inverse `Δ⁻¹` of the discriminant is a weak form of weight `-12` on `SL₂(ℤ)`, since `Δ`
has no zeros on `ℍ`. -/
theorem isWeakForm_inv_discriminant : IsWeakForm ⊤ (-12) discriminant⁻¹ :=
  isWeakForm_discriminant.inv discriminant_ne_zero

/-- The inverse `Δ⁻¹` of the discriminant is unbounded at `i∞`, since `Δ` tends to `0` there. -/
theorem not_isBoundedAtImInfty_inv_discriminant : ¬ IsBoundedAtImInfty discriminant⁻¹ := by
  intro h
  have h0 : Tendsto (discriminant * discriminant⁻¹) atImInfty (nhds 0) :=
    discriminant_isZeroAtImInfty.mul_boundedAtFilter h
  have h1 : discriminant * discriminant⁻¹ = 1 := by
    funext τ
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    exact mul_inv_cancel₀ (discriminant_ne_zero τ)
  rw [h1] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- The inverse `Δ⁻¹` of the discriminant, a weak form of weight `-12` on `SL₂(ℤ)`, is not the
function of a modular form. -/
theorem not_exists_modularForm_coe_eq_inv_discriminant :
    ¬ ∃ F : ModularForm (⊤ : Subgroup SL(2, ℤ)) (-12), ⇑F = discriminant⁻¹ := by
  intro h
  have := (exists_modularForm_coe_eq_iff.mp h).2 1
  rw [SlashAction.slash_one] at this
  exact not_isBoundedAtImInfty_inv_discriminant this

/-! ### Clearing the poles at the cusps with `Δ` -/

/-- Every natural power `Δ ^ m` of the discriminant is a weak form of weight `12 m` on every
subgroup `Γ`. -/
theorem isWeakForm_discriminant_pow (Γ : Subgroup SL(2, ℤ)) (m : ℕ) :
    IsWeakForm Γ (12 * m) (discriminant ^ m) := by
  rw [mul_comm]
  exact (isWeakForm_discriminant.pow m).mono le_top

/-- Every integer power `Δ ^ m` of the discriminant is a weak form of weight `12 m` on
`SL₂(ℤ)`. -/
theorem isWeakForm_discriminant_zpow (m : ℤ) :
    IsWeakForm ⊤ (12 * m) (fun τ ↦ discriminant τ ^ m) := by
  rw [mul_comm, ← Pi.pow_def]
  exact isWeakForm_discriminant.zpow discriminant_ne_zero m

/-- **Uniform growth at the cusps.** On a finite-index subgroup `Γ`, a single real `C` bounds the
growth of a weak form at every cusp: `f ∣[k] g = O(exp (C · Im τ))` as `Im τ → ∞` for every
`g ∈ SL₂(ℤ)`. Indeed `f ∣[k] g` depends only on the coset `Γ g`, and there are finitely many. -/
theorem IsWeakForm.exists_forall_isBigO_exp [Γ.FiniteIndex] (hf : IsWeakForm Γ k f) :
    ∃ C : ℝ, ∀ g : SL(2, ℤ), (f ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose C hC using hf.exists_isBigO_exp
  obtain ⟨M, hM⟩ := (Set.finite_range fun q : SL(2, ℤ) ⧸ Γ ↦ C q.out⁻¹).bddAbove
  refine ⟨M, fun g ↦ ?_⟩
  -- the representative `r` of the coset `g⁻¹ Γ` has `r⁻¹ = γ g` with `γ ∈ Γ`
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ g⁻¹
  have hg : f ∣[k] g = f ∣[k] (QuotientGroup.mk g⁻¹ : SL(2, ℤ) ⧸ Γ).out⁻¹ := by
    rw [hγ, mul_inv_rev, inv_inv, SlashAction.slash_mul, hf.slash_eq _ (inv_mem γ.property)]
  rw [hg]
  exact UpperHalfPlane.isBigO_exp_mul_im_of_le (hM ⟨_, rfl⟩) (hC _)

/-- **Clearing the poles at the cusps with `Δ`.** If `f` is a weak form of weight `k` on a
finite-index subgroup `Γ`, then for every sufficiently large `m` the product `f Δᵐ` is the function
of a modular form of weight `k + 12 m` on `Γ`. This needs neither `-1 ∈ Γ` nor regularity of the
cusps. -/
theorem IsWeakForm.eventually_exists_modularForm_coe_eq_mul_discriminant_pow [Γ.FiniteIndex]
    (hf : IsWeakForm Γ k f) :
    ∀ᶠ m : ℕ in atTop, ∃ F : ModularForm Γ (k + 12 * m), ⇑F = f * discriminant ^ m := by
  obtain ⟨C, hC⟩ := hf.exists_forall_isBigO_exp
  have hΔ : discriminant =O[atImInfty] fun τ ↦ Real.exp (-(2 * Real.pi) * τ.im) := by
    simpa [neg_mul] using CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant
      one_pos one_mem_strictPeriods_SL
  filter_upwards [eventually_ge_atTop ⌈C / (2 * Real.pi)⌉₊] with m hm
  have hCm : C ≤ 2 * Real.pi * m :=
    (div_le_iff₀' Real.two_pi_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast hm))
  refine exists_modularForm_coe_eq_iff.mpr
    ⟨hf.mul (isWeakForm_discriminant_pow Γ m), fun g ↦ ?_⟩
  rw [mul_slash_SL2, (isWeakForm_discriminant_pow ⊤ m).slash_eq g (Subgroup.mem_top g)]
  refine ((hC g).mul (hΔ.pow m)).trans (isBigO_of_le _ fun τ ↦ ?_)
  simp [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [τ.im_pos]

/-- **Weak forms are quotients of modular forms by powers of `Δ`.** On a finite-index subgroup
`Γ`, a function `f` is a weak form of weight `k` exactly when `f Δᵐ` is the function of a modular
form of weight `k + 12 m` on `Γ` for some `m`. -/
theorem isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow [Γ.FiniteIndex] :
    IsWeakForm Γ k f ↔ ∃ m : ℕ, ∃ F : ModularForm Γ (k + 12 * m), ⇑F = f * discriminant ^ m := by
  refine ⟨fun hf ↦ hf.eventually_exists_modularForm_coe_eq_mul_discriminant_pow.exists, ?_⟩
  rintro ⟨m, F, hF⟩
  have hfF : f = ⇑F * discriminant⁻¹ ^ m := by
    funext τ
    simp [hF, discriminant_ne_zero τ]
  rw [hfF]
  convert (ModularFormClass.isWeakForm F).mul
    ((isWeakForm_inv_discriminant.mono (le_top : Γ ≤ ⊤)).pow m) using 1
  ring

end TauCeti
