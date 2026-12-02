/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Averaging.Basic
public import TauCeti.Analysis.Pseudodifferential.Composition.Basic
public import TauCeti.MeasureTheory.Group.Arithmetic
public import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Checks for averaging symbols over a compact group

The Haar average of a symbol over a compact group `G` acting on `ℝⁿ` and on the coefficients
(`TauCeti.Symbol.average`) is computed here for the two smallest groups. Each computation pins down
the normalization of the average: it is taken against the normalized Haar measure
`TauCeti.haarProb G`, so that it is the mean of the transported symbols and not their sum.

* **The trivial group.** For the trivial group `Unit`, acting trivially, normalized Haar averaging
  sends every symbol `a` to itself (`average_unit`), so it sends the quantization `Op(a)` to
  itself and not to `0`.
* **The reflection group.** The group `ℤˣ = {±1}` acts on `ℝⁿ` by `ε ↦ (x ↦ ε x)`
  (`reflection`), and trivially on the coefficients. Since the frequencies move by the inverse
  transpose `ε`, the average of a symbol `a` is

  `avg(a)(x, ξ) = (a(x, ξ) + a(-x, -ξ)) / 2`

  (`coefficient_average_reflection`), and its quantization is the mean of `Op(a)` and of the
  operator `u ↦ Op(a)(u ∘ (-1))(-·)` conjugated by the reflection
  (`quantizeSchwartzValue_average_reflection`). So averaging fixes exactly the symbols that are
  even in `(x, ξ)` (`average_reflection_eq_self_iff`) and kills those that are odd
  (`average_reflection_eq_zero_of_odd`). In particular the average of the symbol `xⱼ` of
  multiplication by a coordinate is `(xⱼ - xⱼ) / 2 = 0` (`average_reflection_coordSubSymbol`),
  and its averaged operator is `0`
  (`quantizeSchwartzValue_average_reflection_coordSubSymbol`), whereas the average of a constant
  symbol, for instance of the identity, is `(1 + 1) / 2 = 1` (`average_reflection_const`).
  On `ℝ` these are the averages `(x - x) / 2 = 0` of multiplication by `x` and `(1 + 1) / 2 = 1`
  of the identity.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace TauCeti.AveragingExample

open Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### The trivial group -/

/-- **Averaging over the trivial group is the identity.** For the trivial group `Unit`, acting
trivially on `ℝⁿ` and on the coefficients, the normalized Haar average of every symbol is the
symbol itself. -/
theorem average_unit [CompleteSpace (V →L[ℂ] W)] (a : Symbol n V W m) :
    average (haarProb Unit) (ρ := 1) (σ := 1) (τ := 1) continuous_of_discreteTopology
      continuous_of_discreteTopology continuous_of_discreteTopology a = a :=
  average_eq_self _ _ _ _ fun _ ↦ transport_one a

/-! ### The reflection group -/

variable (n) in
/-- The action of the reflection group `ℤˣ = {±1}` on `ℝⁿ`: `ε` acts by `x ↦ ε x`. -/
def reflection : ℤˣ →* (CoordinateSpace n ≃L[ℝ] CoordinateSpace n) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ (CoordinateSpace n)).toMonoidHom.comp
    (Units.map (Int.castRingHom (CoordinateSpace n →L[ℝ] CoordinateSpace n)).toMonoidHom)

@[simp]
theorem reflection_apply (ε : ℤˣ) (x : CoordinateSpace n) : reflection n ε x = (ε : ℤ) • x := by
  simp [reflection]

/-- Each reflection is its own inverse. -/
@[simp]
theorem reflection_symm_apply (ε : ℤˣ) (x : CoordinateSpace n) :
    (reflection n ε).symm x = (ε : ℤ) • x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, reflection_apply, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul]

/-- Each reflection is its own adjoint, so frequencies, which move by the inverse transpose, move
by the same sign as positions. -/
@[simp]
theorem adjoint_reflection (ε : ℤˣ) :
    ContinuousLinearMap.adjoint (reflection n ε : CoordinateSpace n →L[ℝ] CoordinateSpace n) =
      reflection n ε :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ by
    simp [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right]).symm

variable [CompleteSpace (V →L[ℂ] W)]

/-- **Averaging over the reflection group.** For `ℤˣ = {±1}` acting on `ℝⁿ` by
`TauCeti.AveragingExample.reflection` and trivially on the coefficients, the normalized Haar
average of a symbol is `avg(a)(x, ξ) = (a(x, ξ) + a(-x, -ξ)) / 2`. -/
theorem coefficient_average_reflection (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a).coefficient p =
      (2 : ℝ)⁻¹ • (a.coefficient p + a.coefficient (-p)) := by
  obtain ⟨x, ξ⟩ := p
  rw [coefficient_average, integral_haarProb, Fintype.sum_eq_add 1 (-1) (by decide)
    fun ε hε ↦ (Int.units_eq_one_or ε).elim (absurd · hε.1) (absurd · hε.2)]
  simp [ContinuousLinearEquiv.one_eq_refl, ContinuousLinearEquiv.adjointEquiv_apply,
    ContinuousLinearMap.adjoint_id]

omit [CompleteSpace (V →L[ℂ] W)] in
/-- **The averaged operator over the reflection group** is the mean of `Op(a)` and of its
conjugate by the reflection: `Op(avg a) u (x) = (Op(a) u (x) + Op(a) (u ∘ (-1)) (-x)) / 2`. -/
theorem quantizeSchwartzValue_average_reflection [CompleteSpace W] (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1)
        continuous_of_discreteTopology continuous_of_discreteTopology
        continuous_of_discreteTopology a).coefficient u x =
      (2 : ℝ)⁻¹ • (quantizeSchwartzValue a.coefficient u x + quantizeSchwartzValue a.coefficient
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflection n (-1)) u) (-x)) := by
  rw [quantizeSchwartzValue_average, integral_haarProb, Fintype.sum_eq_add 1 (-1) (by decide)
    fun ε hε ↦ (Int.units_eq_one_or ε).elim (absurd · hε.1) (absurd · hε.2)]
  have hid (v : 𝓢(CoordinateSpace n, V)) :
      SchwartzMap.postcompCLM (ContinuousLinearMap.id ℂ V) v = v := by
    ext
    simp
  have hrefl :
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (.refl ℝ (CoordinateSpace n)) u = u := by
    ext
    simp
  simp [ContinuousLinearEquiv.one_eq_refl, hid, hrefl]

/-- **Averaging over the reflection group fixes exactly the even symbols**, those with
`a(-x, -ξ) = a(x, ξ)`. -/
theorem average_reflection_eq_self_iff (a : Symbol n V W m) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a = a ↔
      ∀ p, a.coefficient (-p) = a.coefficient p := by
  simp only [Symbol.ext_iff, funext_iff, coefficient_average_reflection,
    inv_smul_eq_iff₀ (two_ne_zero' ℝ), two_smul, add_right_inj]

/-- **Averaging over the reflection group kills the odd symbols**, those with
`a(-x, -ξ) = -a(x, ξ)`. -/
theorem average_reflection_eq_zero_of_odd {a : Symbol n V W m}
    (ha : ∀ p, a.coefficient (-p) = -a.coefficient p) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology a = 0 :=
  Symbol.ext (funext fun p ↦ by
    rw [coefficient_average_reflection, ha, add_neg_cancel, smul_zero, coefficient_zero,
      Pi.zero_apply])

/-- **The average of multiplication by a coordinate** over the reflection group is
`(xⱼ - xⱼ) / 2 = 0`: the symbol `xⱼ` is odd. -/
theorem average_reflection_coordSubSymbol [CompleteSpace (W →L[ℂ] W)] (j : Fin n) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology
        (coordSubSymbol (W := W) 0 j) = 0 :=
  average_reflection_eq_zero_of_odd fun p ↦ by simp [neg_smul]

/-- **The averaged operator of multiplication by a coordinate** over the reflection group is `0`:
`(xⱼ u(x) + (-xⱼ) u(x)) / 2 = 0`. -/
theorem quantizeSchwartzValue_average_reflection_coordSubSymbol [CompleteSpace (W →L[ℂ] W)]
    (j : Fin n)
    (u : 𝓢(CoordinateSpace n, W)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1)
        continuous_of_discreteTopology continuous_of_discreteTopology
        continuous_of_discreteTopology (coordSubSymbol (W := W) 0 j)).coefficient u x = 0 := by
  rw [average_reflection_coordSubSymbol]
  exact quantizeSchwartzValue_zero_left u x

/-- **The average of a constant symbol** over the reflection group is the symbol itself: for the
identity, `(1 + 1) / 2 = 1`. -/
theorem average_reflection_const (T : V →L[ℂ] W) :
    average (haarProb ℤˣ) (ρ := reflection n) (σ := 1) (τ := 1) continuous_of_discreteTopology
        continuous_of_discreteTopology continuous_of_discreteTopology (const T) = const T :=
  (average_reflection_eq_self_iff _).2 fun _ ↦ by simp

end TauCeti.AveragingExample
