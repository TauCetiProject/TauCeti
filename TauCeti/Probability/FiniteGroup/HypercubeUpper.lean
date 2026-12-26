/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.RandomWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.FiniteGroup.UpperBoundLemma

/-!
# Fourier upper bound for the lazy random walk on the hypercube

The lazy random walk `TauCeti.Probability.hypercubeWalk n` on the hypercube `Fin n → Bool` draws a
uniform pair `(j, b)` and sets coordinate `j` to `b`. Under the identification `Bool ≃ ZMod 2`,
this is the additive random walk on `(ℤ/2)ⁿ` driven by the step measure
`μ_n = (1/2) δ_0 + ∑_j (1/(2n)) δ_{e_j}` (`TauCeti.Probability.hypercubeStep`).

The characters of `(ℤ/2)^ι` are the Walsh functions
`χ_S(x) = (-1)^(∑_{j ∈ S} x_j)` (`TauCeti.Probability.hypercubeChar`), indexed by subsets
`S : Finset ι`. Via the isomorphism `(ℤ/2)^ι ≃ (ι → ℤˣ)`, these exhaust the irreducible complex
characters of the group, so Plancherel's identity and the upper bound lemma of Diaconis and
Shahshahani (`MeasureTheory.Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum`,
`MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`) yield, for any probability
measure `μ` on `(ℤ/2)^ι` and every `t`,
`|G| ∑_x (μ^{*t}(x) - 1/|G|)² = ∑_{S ≠ ∅} (∑_x μ(x) χ_S(x))^(2t)` and
`4 ‖μ^{*t} - U‖² ≤ ∑_{S ≠ ∅} (∑_x μ(x) χ_S(x))^(2t)`.

For the lazy step measure `hypercubeStep ι` on a nonempty finite index set `ι`, the Fourier
coefficients are `μ̂(χ_S) = 1 - |S| / |ι|`
(`TauCeti.Probability.sum_measureReal_hypercubeStep_mul_hypercubeChar`). Grouping subsets by size
gives `4 d(t)² ≤ ∑_{k=1}^n (n choose k) (1 - k/n)^(2t) ≤ (1 + exp (-2t/n))^n - 1` for `n ≥ 1`, and
therefore `4 d(t)² ≤ exp (exp (-2c)) - 1` whenever `t ≥ (1/2) n log n + c n`
(`TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le`).

## Main definitions

* `TauCeti.Probability.hypercubeChar`: the Walsh character `χ_S(x) = (-1)^(∑_{j ∈ S} x_j)` on
  `ι → ZMod 2`.
* `TauCeti.Probability.hypercubeStep`: the lazy hypercube step measure on `ι → ZMod 2`.
* `TauCeti.Probability.hypercubeBoolEquivZModTwo`: the measurable equivalence
  `(Fin n → Bool) ≃ᵐ (Fin n → ZMod 2)`.

## Main results

* `TauCeti.Probability.card_mul_sum_sq_convolutionPower_zmodTwo`: Plancherel's identity for the
  convolution powers of any probability measure on `ι → ZMod 2`.
* `TauCeti.Probability.four_mul_sq_tvDist_convolutionPower_zmodTwo_le`: the Fourier upper bound
  for any probability measure on `ι → ZMod 2`.
* `TauCeti.Probability.sum_measureReal_hypercubeStep_mul_hypercubeChar`: the Fourier coefficients
  `μ̂(χ_S) = 1 - |S| / |ι|` of the lazy hypercube step measure.
* `TauCeti.Probability.tvToStationary_hypercubeWalk_eq_tvDist_convolutionPower`: identification of
  the distance to stationarity of `hypercubeWalk n` with `tvDist (μ_n^{*t}) U / 2`.
* `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le_sum` and
  `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le_pow_sub_one`: the Fourier sum
  and exponential bounds for `hypercubeWalk n`.
* `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le`: for `n ≥ 1` and
  `t ≥ (1/2) n log n + c n`, `4 d(t)² ≤ exp (exp (-2c)) - 1`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Example 2.11, Example 12.19, and (12.28).
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346, Section 8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal MeasureTheory

namespace TauCeti.Probability

private theorem zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem zmodTwo_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> decide

private theorem zmodTwo_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### Walsh characters on `(ℤ/2)^ι` -/

section Characters

variable {ι : Type*}

/-- The Walsh character `χ_S(x) = (-1)^(∑_{j ∈ S} x_j)` on `ι → ZMod 2`. -/
def hypercubeChar (S : Finset ι) (x : ι → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ ∑ j ∈ S, (x j).val

/-- The Walsh character as a product of coordinate signs. -/
theorem hypercubeChar_eq_prod (S : Finset ι) (x : ι → ZMod 2) :
    hypercubeChar S x = ∏ j ∈ S, (-1 : ℝ) ^ (x j).val := by
  rw [hypercubeChar, Finset.prod_pow_eq_pow_sum]

/-- Every Walsh character evaluates to `1` at the identity `0`. -/
@[simp]
theorem hypercubeChar_zero (S : Finset ι) : hypercubeChar S 0 = 1 := by
  simp [hypercubeChar]

/-- The empty subset indexes the trivial Walsh character. -/
@[simp]
theorem hypercubeChar_empty (x : ι → ZMod 2) : hypercubeChar ∅ x = 1 := by
  simp [hypercubeChar]

private theorem neg_one_pow_zmodTwo_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
    simp [zmodTwo_add_self, zmodTwo_val_one]

/-- Each Walsh character is a homomorphism from `(ι → ZMod 2, +)` into `(ℝ, *)`. -/
theorem hypercubeChar_add (S : Finset ι) (x y : ι → ZMod 2) :
    hypercubeChar S (x + y) = hypercubeChar S x * hypercubeChar S y := by
  simp only [hypercubeChar_eq_prod, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ neg_one_pow_zmodTwo_add (x j) (y j)

/-- On a single-coordinate vector `Pi.single j d`, `χ_S` evaluates to `(-1)^d` if `j ∈ S` and `1`
otherwise. -/
theorem hypercubeChar_single [DecidableEq ι] (S : Finset ι) (j : ι) (d : ZMod 2) :
    hypercubeChar S (Pi.single j d) = if j ∈ S then (-1 : ℝ) ^ d.val else 1 := by
  rw [hypercubeChar_eq_prod]
  by_cases hj : j ∈ S
  · rw [Finset.prod_eq_single j]
    · simp [hj]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro h
      exact (h hj).elim
  · rw [Finset.prod_eq_one]
    · simp [hj]
    · intro i hi
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [Pi.single_eq_of_ne hij]

/-- Distinct subsets of `ι` define distinct Walsh characters. -/
theorem hypercubeChar_injective : Function.Injective (hypercubeChar (ι := ι)) := by
  classical
  intro S T hST
  ext j
  have h := congrFun hST (Pi.single j 1)
  rw [hypercubeChar_single, hypercubeChar_single] at h
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T
  · simp [hS, hT]
  · simp [hS, hT, zmodTwo_val_one] at h
    norm_num at h
  · simp [hS, hT, zmodTwo_val_one] at h
    norm_num at h
  · simp [hS, hT]

end Characters

/-! ### Multiplicative realization on `ι → ℤˣ` and Plancherel's identity -/

section Plancherel

/-- The bijection `ZMod 2 ≃ ℤˣ` sending `0 ↦ 1` and `1 ↦ -1`. -/
private def zmodTwoEquivUnitsInt : ZMod 2 ≃ ℤˣ where
  toFun a := if a = 0 then 1 else -1
  invFun u := if u = 1 then 0 else 1
  left_inv a := by rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem zmodTwoEquivUnitsInt_coe_real (a : ZMod 2) :
    ((zmodTwoEquivUnitsInt a : ℤ) : ℝ) = (-1 : ℝ) ^ a.val := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    simp [zmodTwoEquivUnitsInt, zmodTwo_val_one]

/-- Measurable equivalence `(ι → ZMod 2) ≃ᵐ (ι → ℤˣ)` turning addition into multiplication. -/
private def piZModTwoMeasEquivUnitsInt (ι : Type*) [Finite ι] :
    (ι → ZMod 2) ≃ᵐ (ι → ℤˣ) :=
  ⟨Equiv.piCongrRight fun _ : ι ↦ zmodTwoEquivUnitsInt, .of_discrete, .of_discrete⟩

/-- The linear character `u ↦ ∏_{j ∈ S} (u j : ℂˣ)` of `ι → ℤˣ`. -/
private def unitsIntCharHom {ι : Type*} (S : Finset ι) : (ι → ℤˣ) →* ℂˣ where
  toFun u := ∏ j ∈ S, Units.map (Int.castRingHom ℂ).toMonoidHom (u j)
  map_one' := by simp
  map_mul' u v := by simp [Finset.prod_mul_distrib]

private theorem unitsIntCharHom_apply_equiv {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) :
    ((unitsIntCharHom S (Equiv.piCongrRight (fun _ : ι ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) : ℂ) =
      (hypercubeChar S x : ℂ) := by
  have hval : ((unitsIntCharHom S
      (Equiv.piCongrRight (fun _ : ι ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) : ℂ) =
      ∏ j ∈ S, ((zmodTwoEquivUnitsInt (x j) : ℤ) : ℂ) := by
    change Units.coeHom ℂ (∏ j ∈ S, Units.map (Int.castRingHom ℂ).toMonoidHom
      (zmodTwoEquivUnitsInt (x j))) = _
    rw [map_prod]
    rfl
  rw [hval, hypercubeChar_eq_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_intCast, zmodTwoEquivUnitsInt_coe_real]

private theorem coe_unitsIntCharHom_injective {ι : Type*} :
    Function.Injective fun S (u : ι → ℤˣ) ↦ ((unitsIntCharHom S u : ℂˣ) : ℂ) := by
  intro S T hST
  apply hypercubeChar_injective
  ext x
  have h : ((unitsIntCharHom S (Equiv.piCongrRight (fun _ : ι ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) :
      ℂ) =
      ((unitsIntCharHom T (Equiv.piCongrRight (fun _ : ι ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) : ℂ) :=
    congrFun hST _
  rw [unitsIntCharHom_apply_equiv, unitsIntCharHom_apply_equiv] at h
  exact Complex.ofReal_injective h

/-- The characters `unitsIntCharHom S` exhaust the irreducible complex characters of `ι → ℤˣ`. -/
private theorem irreducibleCharacters_unitsInt {ι : Type*} [Finite ι] :
    TauCeti.irreducibleCharacters ℂ (ι → ℤˣ) =
      Set.range fun S (u : ι → ℤˣ) ↦ ((unitsIntCharHom S u : ℂˣ) : ℂ) := by
  have hF : Fintype ι := Fintype.ofFinite ι
  classical
  have hsub : (Set.range fun S (u : ι → ℤˣ) ↦ ((unitsIntCharHom S u : ℂˣ) : ℂ)) ⊆
      TauCeti.irreducibleCharacters ℂ (ι → ℤˣ) := by
    rintro _ ⟨S, rfl⟩
    exact (unitsIntCharHom S).coe_mem_irreducibleCharacters
  have hcard2 : Fintype.card ℤˣ = 2 := by
    rw [Fintype.card_congr zmodTwoEquivUnitsInt.symm, ZMod.card]
  have hcl : Nat.card (ConjClasses (ι → ℤˣ)) = 2 ^ Fintype.card ι := by
    rw [← Nat.card_congr (ConjClasses.mkEquiv (α := ι → ℤˣ)), Nat.card_eq_fintype_card,
      Fintype.card_fun, hcard2]
  have : Invertible (Nat.card (ι → ℤˣ) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [← Nat.card_coe_set_eq, TauCeti.card_irreducibleCharacters, hcl,
    Set.ncard_range_of_injective coe_unitsIntCharHom_injective, Nat.card_eq_fintype_card,
    Fintype.card_finset]

/-- Bijection between subsets of `ι` and the row indices of the character table of `ι → ℤˣ`. -/
private def finsetEquivCharIndex (ι : Type*) [Fintype ι] :
    Finset ι ≃ Fin (Nat.card (ConjClasses (ι → ℤˣ))) :=
  ((Equiv.ofInjective _ coe_unitsIntCharHom_injective).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [irreducibleCharacters_unitsInt])).trans
    (TauCeti.finEquivIrreducibleCharacters ℂ (ι → ℤˣ)).symm

private theorem irreducibleCharacter_finsetEquivCharIndex {ι : Type*} [Fintype ι]
    (S : Finset ι) (u : ι → ℤˣ) :
    TauCeti.irreducibleCharacter ℂ (finsetEquivCharIndex ι S) u =
      ((unitsIntCharHom S u : ℂˣ) : ℂ) := by
  have h : TauCeti.irreducibleCharacter ℂ (finsetEquivCharIndex ι S) =
      fun g ↦ ((unitsIntCharHom S g : ℂˣ) : ℂ) := by
    rw [← TauCeti.coe_finEquivIrreducibleCharacters_apply, finsetEquivCharIndex,
      Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  exact congrFun h u

private theorem measureReal_map_piZModTwo_singleton {ι : Type*} [Finite ι]
    (ν : Measure (ι → ZMod 2)) (x : ι → ZMod 2) :
    (ν.map (piZModTwoMeasEquivUnitsInt ι)).real {piZModTwoMeasEquivUnitsInt ι x} = ν.real {x} := by
  set e := piZModTwoMeasEquivUnitsInt ι
  have hpre : e ⁻¹' {e x} = {x} := by
    ext y
    simp
  rw [measureReal_def, measureReal_def, Measure.map_apply e.measurable (measurableSet_singleton _),
    hpre]

private theorem plancherelSum_term_unitsInt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ZMod 2)) (S : Finset ι) :
    TauCeti.irreducibleCharacter ℂ (finsetEquivCharIndex ι S) 1 *
      ∑ h, ∑ k, (((ν.map (piZModTwoMeasEquivUnitsInt ι)).real {h} *
        (ν.map (piZModTwoMeasEquivUnitsInt ι)).real {k} : ℝ) : ℂ) *
        TauCeti.irreducibleCharacter ℂ (finsetEquivCharIndex ι S) (h * k⁻¹) =
      (((∑ x, ν.real {x} * hypercubeChar S x) ^ 2 : ℝ) : ℂ) := by
  set e := piZModTwoMeasEquivUnitsInt ι
  have h1 : TauCeti.irreducibleCharacter ℂ (finsetEquivCharIndex ι S) 1 = 1 := by
    rw [irreducibleCharacter_finsetEquivCharIndex, map_one, Units.val_one]
  have hinv (u : ι → ℤˣ) : u⁻¹ = u := by
    ext j; rcases Int.units_eq_one_or (u j) with h | h <;> simp [h]
  rw [h1, one_mul, sq, Finset.sum_mul_sum, Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  rw [Complex.ofReal_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun y ↦ ?_
  simp only [MeasurableEquiv.coe_toEquiv, e, measureReal_map_piZModTwo_singleton,
    irreducibleCharacter_finsetEquivCharIndex, hinv, map_mul, Units.val_mul]
  change ((ν.real {x} * hypercubeChar S x * (ν.real {y} * hypercubeChar S y) : ℝ) : ℂ) =
    ((ν.real {x} * ν.real {y} : ℝ) : ℂ) *
      (((unitsIntCharHom S (Equiv.piCongrRight (fun _ ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) : ℂ) *
      ((unitsIntCharHom S (Equiv.piCongrRight (fun _ ↦ zmodTwoEquivUnitsInt) y) : ℂˣ) : ℂ))
  rw [unitsIntCharHom_apply_equiv, unitsIntCharHom_apply_equiv]
  push_cast
  ring

private theorem plancherelSum_map_unitsInt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (ι → ZMod 2)) :
    Measure.plancherelSum (ν.map (piZModTwoMeasEquivUnitsInt ι)) =
      ((∑ S : Finset ι with S.Nonempty, (∑ x, ν.real {x} * hypercubeChar S x) ^ 2 : ℝ) : ℂ) := by
  classical
  rw [Measure.plancherelSum_def, Complex.ofReal_sum]
  refine Finset.sum_bij (fun i _ ↦ (finsetEquivCharIndex ι).symm i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hi
    ext u
    have hi' : i = finsetEquivCharIndex ι ∅ := (Equiv.symm_apply_eq _).1 hemp
    rw [hi', irreducibleCharacter_finsetEquivCharIndex]
    simp [unitsIntCharHom]
  · intro i₁ _ i₂ _ h; exact (finsetEquivCharIndex ι).symm.injective h
  · intro S hS
    refine ⟨finsetEquivCharIndex ι S, ?_, (finsetEquivCharIndex ι).symm_apply_apply S⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro h1
    apply hS.ne_empty
    apply hypercubeChar_injective
    ext x
    have h := congrFun h1 (piZModTwoMeasEquivUnitsInt ι x)
    rw [irreducibleCharacter_finsetEquivCharIndex] at h
    change ((unitsIntCharHom S (Equiv.piCongrRight (fun _ ↦ zmodTwoEquivUnitsInt) x) : ℂˣ) : ℂ) =
      1 at h
    rw [unitsIntCharHom_apply_equiv] at h
    simpa using Complex.ofReal_injective h
  · intro i _
    have h := plancherelSum_term_unitsInt ν ((finsetEquivCharIndex ι).symm i)
    rwa [Equiv.apply_symm_apply] at h

/-- **Convolution multiplies Walsh Fourier coefficients on `(ℤ/2)^ι`.** -/
theorem sum_measureReal_conv_mul_hypercubeChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ ν : Measure (ι → ZMod 2)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Finset ι) :
    ∑ x, (μ ∗ ν).real {x} * hypercubeChar S x =
      (∑ x, μ.real {x} * hypercubeChar S x) * (∑ x, ν.real {x} * hypercubeChar S x) := by
  have hint (ρ : Measure (ι → ZMod 2)) [IsFiniteMeasure ρ] :
      ∫ x, hypercubeChar S x ∂ρ = ∑ x, ρ.real {x} * hypercubeChar S x := by
    rw [integral_fintype .of_finite]
    simp [smul_eq_mul]
  rw [← hint (μ ∗ ν), ← hint μ, ← hint ν, Measure.conv,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hypercubeChar_add]
  rw [integral_prod _ .of_finite]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

/-- **Walsh Fourier coefficients of convolution powers on `(ℤ/2)^ι`.** -/
theorem sum_measureReal_convolutionPower_mul_hypercubeChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ZMod 2)) [IsFiniteMeasure μ] (S : Finset ι) (t : ℕ) :
    ∑ x, (μ.convolutionPower t).real {x} * hypercubeChar S x =
      (∑ x, μ.real {x} * hypercubeChar S x) ^ t := by
  induction t with
  | zero =>
    rw [Measure.convolutionPower_zero,
      Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  | succ t ih =>
    rw [Measure.convolutionPower_succ, sum_measureReal_conv_mul_hypercubeChar, ih, pow_succ]

/-- **Plancherel's identity for convolution powers on `(ℤ/2)^ι`.** For every probability measure `μ`
on `ι → ZMod 2` and every `t`,
`|G| ∑_x (μ^{*t}(x) - 1/|G|)² = ∑_{S ≠ ∅} (∑_x μ(x) χ_S(x))^(2t)`. -/
theorem card_mul_sum_sq_convolutionPower_zmodTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ZMod 2)) [IsProbabilityMeasure μ] (t : ℕ) :
    (Fintype.card (ι → ZMod 2) : ℝ) *
        ∑ x, ((μ.convolutionPower t).real {x} - (Fintype.card (ι → ZMod 2) : ℝ)⁻¹) ^ 2 =
      ∑ S : Finset ι with S.Nonempty, (∑ x, μ.real {x} * hypercubeChar S x) ^ (2 * t) := by
  set e := piZModTwoMeasEquivUnitsInt ι
  set ν := (μ.convolutionPower t).map e
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have hcard : Fintype.card (ι → ℤˣ) = Fintype.card (ι → ZMod 2) :=
    Fintype.card_congr e.toEquiv.symm
  have hpl := Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum ν
  rw [plancherelSum_map_unitsInt] at hpl
  have hrealEq := Complex.ofReal_injective hpl
  rw [hcard, ← Fintype.sum_equiv e.toEquiv (fun x ↦ ((μ.convolutionPower t).real {x} -
    (Fintype.card (ι → ZMod 2) : ℝ)⁻¹) ^ 2) _ fun x ↦ by
      simp [ν, e, measureReal_map_piZModTwo_singleton]] at hrealEq
  refine hrealEq.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [sum_measureReal_convolutionPower_mul_hypercubeChar, ← pow_mul, mul_comm t 2]

/-- **Fourier upper bound for convolution powers on `(ℤ/2)^ι`.** For every probability measure `μ`
on `ι → ZMod 2` and every `t`,
`4 (tvDist (μ^{*t}) U / 2)² ≤ ∑_{S ≠ ∅} (∑_x μ(x) χ_S(x))^(2t)`. -/
theorem four_mul_sq_tvDist_convolutionPower_zmodTwo_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → ZMod 2)) [IsProbabilityMeasure μ] (t : ℕ) :
    4 * (tvDist (μ.convolutionPower t) (uniformOn Set.univ) / 2) ^ 2 ≤
      ∑ S : Finset ι with S.Nonempty, (∑ x, μ.real {x} * hypercubeChar S x) ^ (2 * t) := by
  set e := piZModTwoMeasEquivUnitsInt ι
  set ν := (μ.convolutionPower t).map e
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 inferInstance
  have htv : tvDist (μ.convolutionPower t) (uniformOn Set.univ) =
      tvDist ν (Measure.uniformOfFinset Finset.univ) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
      ← e.toEquiv.map_uniformOn_univ]
    exact (MeasurableEquiv.tvDist_map e (μ.convolutionPower t) (uniformOn Set.univ)).symm
  rw [htv]
  have hub := Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum ν
  rw [plancherelSum_map_unitsInt, Complex.ofReal_re] at hub
  refine hub.trans_eq (Finset.sum_congr rfl fun S _ ↦ ?_)
  rw [sum_measureReal_convolutionPower_mul_hypercubeChar, ← pow_mul, mul_comm t 2]

end Plancherel

/-! ### The lazy hypercube step measure and its Fourier coefficients -/

section HypercubeStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The step distribution of the lazy random walk on `ι → ZMod 2`: a uniform coordinate `j` and a
uniform increment `d ∈ ZMod 2` are drawn, giving mass `1/2` to `0` and mass `1/(2|ι|)` to each
standard basis vector `Pi.single j 1`. For empty `ι` this is the zero measure. -/
def hypercubeStep (ι : Type*) [Fintype ι] [DecidableEq ι] : Measure (ι → ZMod 2) :=
  ∑ j : ι, ∑ d : ZMod 2, ((2 * Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single j d)

/-- **Decomposition of the lazy hypercube step measure**:
`μ = (1/2) δ_0 + ∑_j (1/(2|ι|)) δ_{e_j}`. -/
theorem hypercubeStep_eq_add_sum [Nonempty ι] :
    hypercubeStep ι =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 +
        ∑ j : ι, ((2 * Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single j 1) := by
  have hsum2 (f : ZMod 2 → Measure (ι → ZMod 2)) : ∑ d : ZMod 2, f d = f 0 + f 1 :=
    Fin.sum_univ_two f
  rw [hypercubeStep]
  simp_rw [hsum2]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Pi.single_zero, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

/-- For nonempty `ι`, the lazy hypercube step measure is a probability measure. -/
instance isProbabilityMeasure_hypercubeStep [Nonempty ι] :
    IsProbabilityMeasure (hypercubeStep ι) := by
  constructor
  rw [hypercubeStep_eq_add_sum]
  simp only [add_apply, _root_.sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one, ENNReal.inv_two_add_inv_two]

/-- For nonempty `ι`, the lazy hypercube step measure holds at `0` with probability `1/2`. -/
theorem hypercubeStep_apply_zero [Nonempty ι] :
    (hypercubeStep ι).real {0} = 1 / 2 := by
  rw [measureReal_def, hypercubeStep_eq_add_sum]
  have hne (j : ι) : Pi.single (M := fun _ ↦ ZMod 2) j 1 ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  simp [hne, ENNReal.toReal_inv]

/-- For nonempty `ι`, the lazy hypercube step measure moves to each basis vector `e_j` with
probability `1 / (2 |ι|)`. -/
theorem hypercubeStep_apply_single [Nonempty ι] (j : ι) :
    (hypercubeStep ι).real {Pi.single j 1} = 1 / (2 * Fintype.card ι) := by
  rw [measureReal_def, hypercubeStep_eq_add_sum]
  have h0 : Pi.single (M := fun _ ↦ ZMod 2) j 1 ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  have hne (i : ι) (hij : i ≠ j) :
      Pi.single (M := fun _ ↦ ZMod 2) i 1 ≠ Pi.single j 1 := by
    intro h
    have := congrFun h j
    simp [Pi.single_eq_of_ne (Ne.symm hij)] at this
  simp only [add_apply, _root_.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.2 h0.symm), smul_zero, zero_add,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hne i hij]) (by simp)]
  simp [ENNReal.toReal_inv]

private theorem hypercubeStep_real_singleton [Nonempty ι] (x : ι → ZMod 2) :
    (hypercubeStep ι).real {x} =
      ∑ j : ι, ∑ d : ZMod 2,
        (2 * Fintype.card ι : ℝ)⁻¹ * (Measure.dirac (Pi.single j d)).real {x} := by
  have hinv_ne : (((2 * Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by positivity))
  simp only [hypercubeStep, measureReal_def, _root_.sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.2 fun _ _ ↦
    ENNReal.mul_ne_top hinv_ne (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top hinv_ne (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_ofNat]

/-- **Fourier coefficients of the lazy hypercube step measure.** For nonempty finite `ι` and every
`S : Finset ι`, `μ̂(χ_S) = 1 - |S| / |ι|`. -/
theorem sum_measureReal_hypercubeStep_mul_hypercubeChar [Nonempty ι] (S : Finset ι) :
    ∑ x, (hypercubeStep ι).real {x} * hypercubeChar S x =
      1 - (S.card : ℝ) / Fintype.card ι := by
  simp_rw [hypercubeStep_real_singleton, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (j : ι) :
      ∑ x : ι → ZMod 2, ∑ d : ZMod 2,
        (2 * Fintype.card ι : ℝ)⁻¹ * (Measure.dirac (Pi.single j d)).real {x} *
          hypercubeChar S x =
        (2 * Fintype.card ι : ℝ)⁻¹ * (if j ∈ S then 0 else 2) := by
    rw [Finset.sum_comm]
    have hdirac (d : ZMod 2) :
        ∑ x : ι → ZMod 2, (2 * Fintype.card ι : ℝ)⁻¹ *
          (Measure.dirac (Pi.single j d)).real {x} * hypercubeChar S x =
          (2 * Fintype.card ι : ℝ)⁻¹ * hypercubeChar S (Pi.single j d) := by
      rw [Finset.sum_eq_single (Pi.single j d)
        (fun x _ hx ↦ by simp [measureReal_def, Ne.symm hx]) (by simp)]
      simp [measureReal_def]
    simp_rw [hdirac]
    have hsum2 (f : ZMod 2 → ℝ) : ∑ d : ZMod 2, f d = f 0 + f 1 := Fin.sum_univ_two f
    rw [hsum2, hypercubeChar_single, hypercubeChar_single]
    by_cases hj : j ∈ S
    · simp [hj, zmodTwo_val_one]
    · simp [hj]
      ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul]
  have hcompl : (Finset.univ.filter fun j : ι ↦ j ∉ S) = Sᶜ := by ext j; simp
  rw [hcompl, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

private theorem sum_nonempty_pow_eq_sum_choose (ι : Type*) [Fintype ι] (f : ℕ → ℝ) :
    ∑ S : Finset ι with S.Nonempty, f S.card =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι), ((Fintype.card ι).choose k : ℝ) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (Fintype.card ι))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hfilt : (Finset.univ.filter fun S : Finset ι ↦ S.Nonempty).filter
        (fun S ↦ S.card = k) = Finset.univ.powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ, ← Finset.ne_empty_iff_nonempty, and_iff_right_iff_imp]
      intro hcard hS
      subst hS
      simp at hcard
      omega
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.1 hS).2], Finset.sum_const,
      hfilt, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 hS, Finset.card_le_univ S⟩

/-- **Exact `ℓ²` distance for convolution powers of the lazy hypercube step measure.** -/
theorem card_mul_sum_sq_convolutionPower_hypercubeStep [Nonempty ι] (t : ℕ) :
    (Fintype.card (ι → ZMod 2) : ℝ) *
        ∑ x, (((hypercubeStep ι).convolutionPower t).real {x} -
          (Fintype.card (ι → ZMod 2) : ℝ)⁻¹) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) * (1 - (k : ℝ) / Fintype.card ι) ^ (2 * t) := by
  rw [card_mul_sum_sq_convolutionPower_zmodTwo]
  simp_rw [sum_measureReal_hypercubeStep_mul_hypercubeChar]
  exact sum_nonempty_pow_eq_sum_choose ι fun k ↦ (1 - (k : ℝ) / Fintype.card ι) ^ (2 * t)

/-- **Fourier total variation bound for convolution powers of the lazy hypercube step measure.** -/
theorem four_mul_sq_tvDist_convolutionPower_hypercubeStep_le [Nonempty ι] (t : ℕ) :
    4 * (tvDist ((hypercubeStep ι).convolutionPower t) (uniformOn Set.univ) / 2) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        ((Fintype.card ι).choose k : ℝ) * (1 - (k : ℝ) / Fintype.card ι) ^ (2 * t) := by
  refine (four_mul_sq_tvDist_convolutionPower_zmodTwo_le (hypercubeStep ι) t).trans_eq ?_
  simp_rw [sum_measureReal_hypercubeStep_mul_hypercubeChar]
  exact sum_nonempty_pow_eq_sum_choose ι fun k ↦ (1 - (k : ℝ) / Fintype.card ι) ^ (2 * t)

end HypercubeStep

/-! ### Identification of `hypercubeWalk n` with the additive walk on `(ℤ/2)ⁿ` -/

section WalkIdentification

/-- The bijection `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> decide
  right_inv a := by rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;> decide

/-- The measurable equivalence `(Fin n → Bool) ≃ᵐ (Fin n → ZMod 2)` induced by `Bool ≃ ZMod 2`. -/
def hypercubeBoolEquivZModTwo (n : ℕ) : (Fin n → Bool) ≃ᵐ (Fin n → ZMod 2) :=
  ⟨Equiv.piCongrRight fun _ : Fin n ↦ boolEquivZModTwo, .of_discrete, .of_discrete⟩

private theorem hypercubeStep_eq_map_uniformOn (n : ℕ) :
    hypercubeStep (Fin n) =
      (uniformOn (Set.univ : Set (Fin n × ZMod 2))).map fun p ↦ Pi.single p.fst p.snd := by
  ext s hs
  rw [Measure.map_apply .of_discrete hs, ← Finset.coe_univ,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset]
  simp only [hypercubeStep, _root_.sum_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hs.preimage .of_discrete), Fintype.sum_prod_type, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm n 2]
  rfl

/-- Under `Fin n → Bool ≃ᵐ Fin n → ZMod 2`, one step of `hypercubeWalk n` is one step of the
additive random walk driven by `hypercubeStep (Fin n)`. -/
theorem map_hypercubeWalk_eq_additiveWalk (n : ℕ) (x : Fin n → Bool) :
    (hypercubeWalk n x).map (hypercubeBoolEquivZModTwo n) =
      Measure.additiveWalk (hypercubeStep (Fin n)) (hypercubeBoolEquivZModTwo n x) := by
  set e := hypercubeBoolEquivZModTwo n
  -- Re-index the uniform refresh pair `(j, b)` by the additive increment `(j, b + x_j)`.
  let shift : Fin n × Bool ≃ Fin n × ZMod 2 :=
    { toFun p := (p.fst, boolEquivZModTwo p.snd + e x p.fst)
      invFun q := (q.fst, boolEquivZModTwo.symm (q.snd + e x q.fst))
      left_inv p := by
        ext
        · rfl
        · dsimp only
          rw [add_assoc, zmodTwo_add_self, add_zero, boolEquivZModTwo.symm_apply_apply]
      right_inv q := by
        ext
        · rfl
        · dsimp only
          rw [boolEquivZModTwo.apply_symm_apply, add_assoc, zmodTwo_add_self, add_zero] }
  rw [hypercubeWalk_apply, Measure.additiveWalk_apply, hypercubeStep_eq_map_uniformOn,
    Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete,
    ← shift.map_uniformOn_univ, Measure.map_map .of_discrete .of_discrete]
  congr 1
  funext p
  ext i
  change boolEquivZModTwo (Function.update x p.fst p.snd i) =
    e x i + Pi.single (M := fun _ ↦ ZMod 2) p.fst (boolEquivZModTwo p.snd + e x p.fst) i
  by_cases hi : i = p.fst
  · subst hi
    simp only [Function.update_self, Pi.single_eq_same]
    rw [add_comm (boolEquivZModTwo p.snd), ← add_assoc, zmodTwo_add_self, zero_add]
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi, e, hypercubeBoolEquivZModTwo]

/-- The distance to stationarity of `hypercubeWalk n` after `t` steps equals half the total
variation distance between `(hypercubeStep (Fin n)).convolutionPower t` and the uniform law. -/
theorem tvToStationary_hypercubeWalk_eq_tvDist_convolutionPower (n t : ℕ) :
    (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t =
      tvDist ((hypercubeStep (Fin n)).convolutionPower t) (uniformOn Set.univ) / 2 := by
  have hmap : (uniformOn (Set.univ : Set (Fin n → Bool))).map (hypercubeBoolEquivZModTwo n) =
      uniformOn Set.univ :=
    (hypercubeBoolEquivZModTwo n).toEquiv.map_uniformOn_univ
  rw [Kernel.tvToStationary_eq_of_map_apply (hypercubeBoolEquivZModTwo n)
    (map_hypercubeWalk_eq_additiveWalk n), hmap, Measure.tvToStationary_additiveWalk]

end WalkIdentification

/-! ### The Fourier upper bound for the lazy hypercube walk -/

section UpperBound

/-- Elementary exponential upper bound on the hypercube Fourier sum:
`∑_{k=1}^n (n choose k) (1 - k/n)^(2t) ≤ (1 + exp (-2t/n))^n - 1`. -/
theorem sum_choose_mul_one_sub_div_pow_le (n t : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * t) ≤
      (1 + Real.exp (-2 * (t : ℝ) / n)) ^ n - 1 := by
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * t) ≤
        (n.choose k : ℝ) * (Real.exp (-2 * (t : ℝ) / n)) ^ k := by
    have hkn : (k : ℝ) / n ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))).2
          (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2)
    have h1 : (1 - (k : ℝ) / n) ^ (2 * t) ≤ (Real.exp (-((k : ℝ) / n))) ^ (2 * t) :=
      pow_le_pow_left₀ (sub_nonneg.2 hkn) (Real.one_sub_le_exp_neg _) _
    have hexp : (Real.exp (-((k : ℝ) / n))) ^ (2 * t) = (Real.exp (-2 * (t : ℝ) / n)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hexp] at h1
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (Real.exp (-2 * (t : ℝ) / n)) ^ k =
      (1 + Real.exp (-2 * (t : ℝ) / n)) ^ n - 1 := by
    have hbin := add_pow (Real.exp (-2 * (t : ℝ) / n)) 1 n
    rw [add_comm, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hbin
    simp only [Nat.choose_zero_right, pow_zero, one_pow, mul_one, Nat.cast_one] at hbin
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
    rw [hIcc]
    linarith [Finset.sum_congr rfl fun k (_ : k ∈ Finset.Ico 1 (n + 1)) ↦
      mul_comm ((n.choose k : ℝ)) ((Real.exp (-2 * (t : ℝ) / n)) ^ k)]
  exact (Finset.sum_le_sum hterm).trans_eq hsum

/-- **Fourier sum bound for the lazy hypercube walk.** For `n ≥ 1` and every `t`,
`4 d(t)² ≤ ∑_{k=1}^n (n choose k) (1 - k/n)^(2t)`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le_sum (n : ℕ) [NeZero n] (t : ℕ) :
    4 * ((hypercubeWalk n).tvToStationary (uniformOn Set.univ) t) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * t) := by
  rw [tvToStationary_hypercubeWalk_eq_tvDist_convolutionPower]
  simpa only [Fintype.card_fin] using
    four_mul_sq_tvDist_convolutionPower_hypercubeStep_le (ι := Fin n) t

/-- **Exponential Fourier bound for the lazy hypercube walk.** For `n ≥ 1` and every `t`,
`4 d(t)² ≤ (1 + exp (-2t/n))^n - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le_pow_sub_one (n : ℕ) [NeZero n] (t : ℕ) :
    4 * ((hypercubeWalk n).tvToStationary (uniformOn Set.univ) t) ^ 2 ≤
      (1 + Real.exp (-2 * (t : ℝ) / n)) ^ n - 1 :=
  (four_mul_sq_tvToStationary_hypercubeWalk_le_sum n t).trans
    (sum_choose_mul_one_sub_div_pow_le n t)

/-- **Fourier upper bound for the lazy hypercube walk.** For `n ≥ 1`, every real `c`, and every
`t` with `(1/2) n log n + c n ≤ t`, the distance `d(t)` to stationarity satisfies
`4 d(t)² ≤ exp (exp (-2 c)) - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le (n : ℕ) [NeZero n] {t : ℕ} {c : ℝ}
    (ht : (n : ℝ) / 2 * Real.log n + c * n ≤ t) :
    4 * ((hypercubeWalk n).tvToStationary (uniformOn Set.univ) t) ^ 2 ≤
      Real.exp (Real.exp (-2 * c)) - 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hexp_le : Real.exp (-2 * (t : ℝ) / n) ≤ Real.exp (-2 * c) / n := by
    have harg : -2 * (t : ℝ) / n ≤ -Real.log n + -2 * c := by
      rw [div_le_iff₀ hn]
      linarith
    calc Real.exp (-2 * (t : ℝ) / n)
        ≤ Real.exp (-Real.log n + -2 * c) := Real.exp_le_exp.2 harg
      _ = Real.exp (-Real.log n) * Real.exp (-2 * c) := Real.exp_add _ _
      _ = Real.exp (-2 * c) / n := by
          rw [Real.exp_neg, Real.exp_log hn, div_eq_inv_mul]
  have hbase : 1 + Real.exp (-2 * (t : ℝ) / n) ≤ Real.exp (Real.exp (-2 * c) / n) := by
    linarith [hexp_le, Real.add_one_le_exp (Real.exp (-2 * c) / n)]
  have hpow : (1 + Real.exp (-2 * (t : ℝ) / n)) ^ n ≤ Real.exp (Real.exp (-2 * c)) := by
    calc (1 + Real.exp (-2 * (t : ℝ) / n)) ^ n
        ≤ (Real.exp (Real.exp (-2 * c) / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp ((n : ℝ) * (Real.exp (-2 * c) / n)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (Real.exp (-2 * c)) := by rw [mul_div_cancel₀ _ hn.ne']
  exact (four_mul_sq_tvToStationary_hypercubeWalk_le_pow_sub_one n t).trans
    (sub_le_sub_right hpow 1)

/-- For `n ≥ 1` and `t ≥ (1/2) n log n + c n`, the distance to stationarity of the lazy hypercube
walk is at most `(1/2) √(exp (exp (-2 c)) - 1)`. -/
theorem tvToStationary_hypercubeWalk_le_sqrt_exp (n : ℕ) [NeZero n] {t : ℕ} {c : ℝ}
    (ht : (n : ℝ) / 2 * Real.log n + c * n ≤ t) :
    (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ≤
      Real.sqrt (Real.exp (Real.exp (-2 * c)) - 1) / 2 := by
  have h4 := four_mul_sq_tvToStationary_hypercubeWalk_le n ht
  have hsq : (2 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t) ^ 2 ≤
      Real.exp (Real.exp (-2 * c)) - 1 := by linarith
  have hle := Real.le_sqrt_of_sq_le hsq
  linarith

end UpperBound

/-! ### Sharpness and concrete checks -/

section Examples

private theorem exp_exp_neg_two_sub_one_lt_one :
    Real.exp (Real.exp (-2 : ℝ)) - 1 < 1 := by
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hneg : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (by positivity) (by positivity)).2 (by linarith)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hle : Real.exp (Real.exp (-2 : ℝ)) ≤ Real.exp (1 / 2 : ℝ) :=
    Real.exp_le_exp.2 hneg
  exact sub_lt_iff_lt_add.2 (hle.trans_lt (by linarith))

/-- The hypothesis `[NeZero n]` in `four_mul_sq_tvToStationary_hypercubeWalk_le` is necessary:
for `n = 0`, `c = 1`, and `t = 1`, the time condition `(0/2) log 0 + 1 * 0 ≤ 1` holds, yet the
kernel is zero, so `d(1) = 1/2` and `4 d(1)² = 1 > exp (exp (-2)) - 1`. -/
example :
    ((0 : ℕ) : ℝ) / 2 * Real.log (0 : ℕ) + (1 : ℝ) * (0 : ℕ) ≤ (1 : ℕ) ∧
      Real.exp (Real.exp (-2 * (1 : ℝ))) - 1 <
        4 * ((hypercubeWalk 0).tvToStationary (uniformOn Set.univ) 1) ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  have h0 : hypercubeStep (Fin 0) = 0 := by simp [hypercubeStep]
  have hd : (hypercubeWalk 0).tvToStationary (uniformOn Set.univ) 1 = 1 / 2 := by
    rw [tvToStationary_hypercubeWalk_eq_tvDist_convolutionPower, Measure.convolutionPower_one, h0,
      tvDist_zero_left]
    simp [measureReal_def]
  rw [hd]
  norm_num
  exact exp_exp_neg_two_sub_one_lt_one

/-- The time condition `(n/2) log n + c n ≤ t` in `four_mul_sq_tvToStationary_hypercubeWalk_le`
is necessary: for `n = 1`, `c = 1`, and `t = 0`, `4 d(0)² = 1 > exp (exp (-2)) - 1`. -/
example :
    Real.exp (Real.exp (-2 * (1 : ℝ))) - 1 <
      4 * ((hypercubeWalk 1).tvToStationary (uniformOn Set.univ) 0) ^ 2 := by
  have hd : (hypercubeWalk 1).tvToStationary (uniformOn Set.univ) 0 = 1 / 2 := by
    rw [Kernel.tvToStationary_zero]
    have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp
    simp [hcard]
    norm_num
  rw [hd]
  norm_num
  exact exp_exp_neg_two_sub_one_lt_one

/-- The hypothesis `[Nonempty ι]` in `sum_measureReal_hypercubeStep_mul_hypercubeChar` is
necessary: for `ι = Fin 0` and `S = ∅`, the left-hand side vanishes while `1 - 0 / 0 = 1`. -/
example :
    ∑ x : Fin 0 → ZMod 2, (hypercubeStep (Fin 0)).real {x} * hypercubeChar ∅ x ≠
      1 - ((∅ : Finset (Fin 0)).card : ℝ) / Fintype.card (Fin 0) := by
  have h0 : hypercubeStep (Fin 0) = 0 := by simp [hypercubeStep]
  simp [h0]

/-- On the one-dimensional hypercube, the lazy walk is already uniform after one step: `d(t) = 0`
for every `t ≥ 1`. -/
example {t : ℕ} (ht : 1 ≤ t) :
    (hypercubeWalk 1).tvToStationary (uniformOn Set.univ) t = 0 := by
  have h4 := four_mul_sq_tvToStationary_hypercubeWalk_le_sum 1 t
  have h2t : 2 * t ≠ 0 := by omega
  simp [Finset.Icc_self, zero_pow h2t] at h4
  have hd : 0 ≤ (hypercubeWalk 1).tvToStationary (uniformOn Set.univ) t :=
    Kernel.tvToStationary_nonneg
  nlinarith

end Examples

end TauCeti.Probability
