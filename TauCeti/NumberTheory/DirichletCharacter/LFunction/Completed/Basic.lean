/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Even
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.Analysis.Meromorphic.Conj
public import TauCeti.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Completed Dirichlet L-functions

These results supplement Mathlib's continued Dirichlet functions with meromorphy, conjugation, and
positive-half-plane zero-multiplicity comparisons. For a nonprincipal character the two polar terms
of Mathlib's Hurwitz decomposition cancel, so the completed function is Mathlib's entire periodic
completion `ZMod.completedLFunction₀`. The functions themselves are Mathlib's, without any change
of representative. The conjugation comparison is asserted only away from the possible poles at zero
and one. A character and its primitive character have the same gamma factor
(`DirichletCharacter.gammaFactor_primitiveCharacter`). The reciprocal of the gamma factor is
entire, so along a differentiable map the gamma factor vanishes only at isolated points,
provided the composed gamma factor is nonzero at some point
(`DirichletCharacter.eventually_gammaFactor_comp_ne_zero`). For a primitive nonprincipal character,
Mathlib's completed functional equation also gives the functional equation of the uncompleted
`L`-function on `Re s < 1` (`DirichletCharacter.IsPrimitive.LFunction_eq_rootNumber_mul_cpow_mul`).

The analytic input is David Loeffler and Michael Stoll's development in
`Mathlib.NumberTheory.LSeries.DirichletContinuation`.
-/

public section

open Complex ComplexConjugate
open scoped Topology

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- The reciprocal of a Dirichlet archimedean factor is entire, including at its poles. -/
@[fun_prop]
theorem differentiable_inv_gammaFactor :
    Differentiable ℂ (fun s ↦ (χ.gammaFactor s)⁻¹) := by
  classical
  by_cases he : χ.Even
  · simpa only [gammaFactor, ite_eq_left he] using differentiable_Gammaℝ_inv
  · have hi : Differentiable ℂ (fun z : ℂ ↦ z + 1) := differentiable_id.add_const 1
    simpa only [gammaFactor, ite_eq_right he, Function.comp_def] using
      differentiable_Gammaℝ_inv.comp hi

omit [NeZero N] in
/-- The archimedean factor has no zeros on the positive half-plane. -/
theorem gammaFactor_ne_zero_of_re_pos
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)

omit [NeZero N] in
/-- **The archimedean factor along a differentiable map has isolated zeros.** If `e` is
differentiable on `ℂ` and `χ.gammaFactor (e z₀) ≠ 0` at some point `z₀`, then near every point,
off that point, `χ.gammaFactor ∘ e` does not vanish. Its zeros occur when `Gammaℝ (e z)` (for even
`χ`) or `Gammaℝ (e z + 1)` (for odd `χ`) takes Mathlib's total value `0` at a pole. -/
theorem eventually_gammaFactor_comp_ne_zero {e : ℂ → ℂ} (he : Differentiable ℂ e) {z₀ : ℂ}
    (hz₀ : χ.gammaFactor (e z₀) ≠ 0) (s : ℂ) : ∀ᶠ z in 𝓝[≠] s, χ.gammaFactor (e z) ≠ 0 := by
  have hφ : AnalyticOnNhd ℂ (fun z ↦ (χ.gammaFactor (e z))⁻¹) Set.univ := fun z _ ↦
    ((differentiable_inv_gammaFactor χ).comp he).analyticAt z
  filter_upwards [hφ.eventually_ne_zero_nhdsNE_of_preconnected isPreconnected_univ
    (Set.mem_univ z₀) (inv_ne_zero hz₀) (Set.mem_univ s)] with z hz h₀
  exact hz (by rw [h₀, inv_zero])

omit [NeZero N] in
/-- The archimedean factor is analytic on the positive half-plane. -/
@[fun_prop]
theorem analyticAt_gammaFactor_of_re_pos
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ χ.gammaFactor s := by
  have h := (χ.differentiable_inv_gammaFactor.analyticAt s).inv
    (inv_ne_zero (χ.gammaFactor_ne_zero_of_re_pos hs))
  simpa only [Pi.inv_def, inv_inv] using h

/-- The completed L-function is the gamma factor times the L-function on the open right
half-plane, with the same totalized values as Mathlib at `1`. -/
theorem completedLFunction_eq_gammaFactor_mul_LFunction {z : ℂ} (hz : 0 < z.re) :
    χ.completedLFunction z = χ.gammaFactor z * χ.LFunction z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [χ.LFunction_eq_completed_div_gammaFactor z (.inl hz0)]
  exact (mul_div_cancel₀ _ (χ.gammaFactor_ne_zero_of_re_pos hz)).symm

/-- On the half-plane of absolute convergence, the completed Dirichlet function is its
archimedean gamma factor times its Dirichlet series. -/
theorem completedLFunction_eq_gammaFactor_mul_LSeries {s : ℂ} (hs : 1 < s.re) :
    χ.completedLFunction s = χ.gammaFactor s * LSeries (χ ·) s := by
  rw [← χ.LFunction_eq_LSeries hs]
  exact χ.completedLFunction_eq_gammaFactor_mul_LFunction (zero_lt_one.trans hs)

/-- Every Dirichlet character has a meromorphic completed L-function on the whole plane. -/
theorem meromorphic_completedLFunction : Meromorphic χ.completedLFunction := by
  intro z
  have h₀ := (ZMod.differentiable_completedLFunction₀ (χ ·)).analyticAt z
  have hpow := (differentiable_id.neg.const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))).analyticAt z
  unfold completedLFunction
  rw [funext (ZMod.completedLFunction_eq (χ ·))]
  fun_prop

/-- For a nonprincipal character the completed L-function is the entire periodic completion
`ZMod.completedLFunction₀` of the character values. -/
theorem completedLFunction_eq_completedLFunction₀ (hχ : χ ≠ 1) :
    χ.completedLFunction = ZMod.completedLFunction₀ (χ ·) := by
  ext s
  have hN : N ≠ 1 := fun h ↦ hχ (level_one' χ h)
  rw [completedLFunction, ZMod.completedLFunction_eq, χ.map_zero' hN,
    χ.sum_eq_zero_of_ne_one hχ]
  simp

/-- The completed L-function is analytic except possibly at zero at level one, and at one
for the principal character. No primitivity assumption is needed. -/
theorem analyticAt_completedLFunction {s : ℂ} (h0 : s ≠ 0 ∨ N ≠ 1)
    (h1 : s ≠ 1 ∨ χ ≠ 1) : AnalyticAt ℂ χ.completedLFunction s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have he0 : ∀ᶠ z in 𝓝 s, z ≠ 0 ∨ N ≠ 1 := by
    rcases h0 with h0 | h0
    · filter_upwards [eventually_ne_nhds h0] with z hz using Or.inl hz
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inr h0
  have he1 : ∀ᶠ z in 𝓝 s, z ≠ 1 ∨ χ ≠ 1 := by
    rcases h1 with h1 | h1
    · filter_upwards [eventually_ne_nhds h1] with z hz using Or.inl hz
    · exact Filter.Eventually.of_forall fun _ ↦ Or.inr h1
  filter_upwards [he0, he1] with z hz0 hz1
  exact χ.differentiableAt_completedLFunction z hz0 hz1

/-- Near a point of the positive half-plane, the completed L-function is the gamma factor times
`χ.LFunction`. -/
private lemma completedLFunction_eventuallyEq_gammaFactor_mul {s : ℂ} (hs : 0 < s.re) :
    χ.completedLFunction =ᶠ[𝓝 s] χ.gammaFactor * χ.LFunction := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
  simpa only [Pi.mul_apply] using χ.completedLFunction_eq_gammaFactor_mul_LFunction hz

/-- On the positive half-plane away from the possible pole at `s = 1`, Mathlib's completed
Dirichlet L-function and `χ.LFunction` have the same analytic order. No primitivity assumption is
needed. -/
theorem analyticOrderAt_completedLFunction {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1 ∨ χ ≠ 1) :
    analyticOrderAt χ.completedLFunction s = analyticOrderAt χ.LFunction s := by
  have hΓ := χ.analyticAt_gammaFactor_of_re_pos hs
  have hΓ0 := χ.gammaFactor_ne_zero_of_re_pos hs
  have he := χ.completedLFunction_eventuallyEq_gammaFactor_mul hs
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hΓ (χ.analyticAt_LFunction hs₁),
    hΓ.analyticOrderAt_eq_zero.mpr hΓ0, zero_add]

/-- On the positive half-plane away from the possible pole at `s = 1`, Mathlib's completed
Dirichlet L-function and `χ.LFunction` have the same natural zero multiplicity. No primitivity
assumption is needed. -/
theorem analyticOrderNatAt_completedLFunction {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1 ∨ χ ≠ 1) :
    analyticOrderNatAt χ.completedLFunction s = analyticOrderNatAt χ.LFunction s :=
  congrArg ENat.toNat (χ.analyticOrderAt_completedLFunction hs hs₁)

/-- On the positive half-plane, Mathlib's completed Dirichlet L-function and `χ.LFunction` have the
same meromorphic order. Unlike `analyticOrderAt_completedLFunction`, this includes the pole `1`
of the principal character. No primitivity assumption is needed. -/
theorem meromorphicOrderAt_completedLFunction {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt χ.completedLFunction s = meromorphicOrderAt χ.LFunction s := by
  rw [meromorphicOrderAt_congr
      ((χ.completedLFunction_eventuallyEq_gammaFactor_mul hs).filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero
    (χ.analyticAt_gammaFactor_of_re_pos hs) (χ.gammaFactor_ne_zero_of_re_pos hs)]

omit [NeZero N] in
/-- Conjugation exchanges the gamma factors of a character and its inverse. -/
theorem gammaFactor_inv_conj (s : ℂ) :
    χ⁻¹.gammaFactor s = conj (χ.gammaFactor (conj s)) := by
  classical
  simp only [gammaFactor, even_inv_iff]
  split_ifs <;> simp [← Complex.Gammaℝ_conj]

omit [NeZero N] in
/-- Characters, possibly at different levels, with the same value at `-1` have the same
archimedean gamma factor. -/
theorem gammaFactor_eq_of_apply_neg_one_eq {M : ℕ} {χ : DirichletCharacter ℂ N}
    {ψ : DirichletCharacter ℂ M} (h : χ (-1) = ψ (-1)) : χ.gammaFactor = ψ.gammaFactor := by
  ext s
  rcases ψ.even_or_odd with hψ | hψ
  · rw [hψ.gammaFactor_def, Even.gammaFactor_def (h.trans hψ)]
  · rw [hψ.gammaFactor_def, Odd.gammaFactor_def (h.trans hψ)]

omit [NeZero N] in
/-- A character and its primitive character have the same gamma factor, since they have the same
value at `-1`. -/
@[simp] theorem gammaFactor_primitiveCharacter (s : ℂ) :
    χ.primitiveCharacter.gammaFactor s = χ.gammaFactor s :=
  congrFun (gammaFactor_eq_of_apply_neg_one_eq (primitiveCharacter_apply_neg_one χ)) s

/-- Conjugating the completed function gives the inverse character, away from its possible
poles. This compares the actual continued functions, not raw series outside convergence. -/
theorem completedLFunction_inv_conj {s : ℂ}
    (h0 : s ≠ 0 ∨ N ≠ 1) (h1 : s ≠ 1 ∨ χ ≠ 1) :
    χ⁻¹.completedLFunction s = conj (χ.completedLFunction (conj s)) := by
  apply TauCeti.eq_of_meromorphic_of_eqOn_halfPlane
    χ⁻¹.meromorphic_completedLFunction χ.meromorphic_completedLFunction.conj_conj
    (σ := 1) _ (χ⁻¹.analyticAt_completedLFunction h0 (h1.imp_right inv_ne_one.mpr))
    (TauCeti.analyticAt_conj_conj_iff.mpr <|
      χ.analyticAt_completedLFunction
        (h0.imp_left (by simpa using ·))
        (h1.imp_left (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr))
  intro z hz
  have hzc : 1 < (conj z).re := by simpa using hz
  have hL : LSeries (χ⁻¹ ·) z = conj (LSeries (χ ·) (conj z)) := by
    rw [← χ⁻¹.LFunction_eq_LSeries hz, ← χ.LFunction_eq_LSeries hzc]
    simpa only [Complex.conj_conj] using χ.LFunction_inv_conj (s := conj z)
      (.inl fun he ↦ by simp [he] at hzc)
  simp only [Function.comp_apply]
  rw [completedLFunction_eq_gammaFactor_mul_LSeries _ hz,
    completedLFunction_eq_gammaFactor_mul_LSeries _ hzc, map_mul, gammaFactor_inv_conj, hL]

/-- Conjugating the root number gives the root number of the inverse character. -/
theorem rootNumber_inv : χ⁻¹.rootNumber = conj χ.rootNumber := by
  classical
  have hg : conj (gaussSum χ ZMod.stdAddChar) =
      χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    rw [starRingEnd_apply, star_gaussSum_eq, AddChar.inv_mulShift,
      ← Units.coe_neg_one, gaussSum_mulShift_eq, inv_inv]
  have hp : conj ((N : ℂ) ^ (1 / 2 : ℂ)) = (N : ℂ) ^ (1 / 2 : ℂ) := by
    simpa only [map_div₀, map_one, map_ofNat, Complex.ofReal_natCast] using
      (TauCeti.ofReal_cpow_conj (Nat.cast_nonneg N) (1 / 2 : ℂ)).symm
  rw [rootNumber, rootNumber, map_div₀, map_div₀, hg, hp, map_pow, conj_I]
  rcases χ.even_or_odd with he | ho
  · have hneg : χ (-1) = 1 := by simpa only [map_one] using Even.eval_neg χ 1 he
    simp [even_inv_iff, he, hneg]
  · have hneg : χ (-1) = -1 := by simpa only [map_one] using Odd.eval_neg χ 1 ho
    simp [even_inv_iff, ho.not_even, hneg]

variable {χ} in
/-- **Functional equation of the uncompleted `L`-function.** For a primitive nonprincipal
character `χ` of conductor `N` and `Re s < 1`,
`L(s, χ) = ε(χ) N ^ (1/2 - s) (γ_{χ⁻¹}(1 - s) / γ_χ(s)) L(1 - s, χ⁻¹)`, with `ε(χ)` the root
number. At the trivial zeros of `L(s, χ)` both sides vanish, since Mathlib's `Gammaℝ` is `0` at its
poles. Unlike the record form
`AnalyticLFunctionData.HasFunctionalEquation.gammaFactor_mul_continuedL_eq`, it needs no condition
on `γ_χ(s)`. -/
theorem IsPrimitive.LFunction_eq_rootNumber_mul_cpow_mul (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {s : ℂ} (hs : s.re < 1) :
    χ.LFunction s = χ.rootNumber * (N : ℂ) ^ ((1 : ℂ) / 2 - s) *
      (χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s) * χ⁻¹.LFunction (1 - s) := by
  have hN : N ≠ 1 := mt hχ.eq_one_iff.mpr hne
  have hre : 0 < (1 - s).re := by simpa using hs
  have hΓ : χ⁻¹.gammaFactor (1 - s) ≠ 0 := χ⁻¹.gammaFactor_ne_zero_of_re_pos hre
  have hfe := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel] at hfe
  have hinv : χ⁻¹.completedLFunction (1 - s) =
      χ⁻¹.gammaFactor (1 - s) * χ⁻¹.LFunction (1 - s) := by
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (.inr hN), mul_div_cancel₀ _ hΓ]
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inr hN), hfe, hinv,
    show (1 : ℂ) - s - 1 / 2 = 1 / 2 - s by ring]
  ring

end DirichletCharacter
