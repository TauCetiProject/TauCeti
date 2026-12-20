/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Rational cuspidal expansions and deficient places

This file formalizes integral-weight vector-valued forms and coefficient-growth witnesses.
`IsVectorValuedForm` includes the two
representation conditions `rho (-1) = 1` and semisimplicity of `rho T`, as well as all three
analytic requirements: componentwise holomorphy, the full representation law, and at-most
exponential growth after every modular translate.  Rational cuspidality is expressed using
the native `UpperHalfPlane.qExpansion`; in particular, it is not a predicate on an unrelated
formal power series.

Finite deficient places use Mathlib's normalized finite absolute values.  Infinite deficient
places use the usual absolute value represented by `NumberField.InfinitePlace`, never its
square.  No congruence-kernel classification or coefficient bound is assumed here.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Filter Function Matrix ModularGroup NumberField Set Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

/-! ## Actual integral-weight vector-valued modular forms -/

/-- A function `F : ℍ → ℂⁿ` is an actual integral-weight vector-valued modular form for
`rho`, following Calegari–Dimitrov–Tang, Definition 7.3.1 (pp. 688–689). Besides the analytic
conditions, the representation is trivial on `-I` and its translation matrix has an eigenbasis,
i.e. is semisimple over `ℂ`. -/
structure IsVectorValuedForm {n : ℕ} (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ)
    (k : ℤ) (F : ℍ → Fin n → ℂ) : Prop where
  /-- The representation factors through `PSL₂(ℤ)`. -/
  neg_one : rho (-1) = 1
  /-- The translation matrix is semisimple over `ℂ`, expressed by an eigenbasis. -/
  semisimple_T : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
    ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i
  /-- Every component is holomorphic on the upper half-plane. -/
  holo : ∀ j, MDiff fun tau ↦ F tau j
  /-- The full-group weight-`k` covariance law for `rho`. -/
  slash_eq : ∀ (gamma : SL(2, ℤ)) (j),
    (fun tau ↦ F tau j) ∣[k] gamma = fun tau ↦ (rho gamma *ᵥ F tau) j
  /-- Every component of every modular translate grows at most exponentially at `i∞`. -/
  growth : ∀ (gamma : SL(2, ℤ)) (j), ∃ C : ℝ,
    (fun tau ↦ ((fun z ↦ F z j) ∣[k] gamma) tau) =O[atImInfty]
      fun tau ↦ Real.exp (C * tau.im)

/-- The zero function is an actual vector-valued modular form for every admissible carrier. -/
theorem isVectorValuedForm_zero {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i) :
    IsVectorValuedForm rho k (fun _ _ ↦ 0) where
  neg_one := hneg
  semisimple_T := hsemi
  holo _ := mdifferentiable_const
  slash_eq gamma _ := by
    rw [← Pi.zero_def, SlashAction.zero_slash]
    funext tau
    simp [Matrix.mulVec]
  growth gamma _ := ⟨0, by
    change ((fun _ : ℍ ↦ (0 : ℂ)) ∣[k] gamma) =O[atImInfty] _
    rw [show (fun _ : ℍ ↦ (0 : ℂ)) = 0 by rfl]
    rw [SlashAction.zero_slash]
    exact Asymptotics.isBigO_zero _ _⟩

/-- Addition preserves every defining condition of an actual vector-valued modular form. -/
theorem IsVectorValuedForm.add {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F G : ℍ → Fin n → ℂ} (hF : IsVectorValuedForm rho k F)
    (hG : IsVectorValuedForm rho k G) :
    IsVectorValuedForm rho k (fun tau j ↦ F tau j + G tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  holo j := (hF.holo j).add (hG.holo j)
  slash_eq gamma j := by
    rw [← Pi.add_def, SlashAction.add_slash, hF.slash_eq, hG.slash_eq]
    funext tau
    exact congrFun (Matrix.mulVec_add (rho gamma) (F tau) (G tau)).symm j
  growth gamma j := by
    obtain ⟨C, hC⟩ := hF.growth gamma j
    obtain ⟨D, hD⟩ := hG.growth gamma j
    refine ⟨max C D, ?_⟩
    rw [show (fun tau ↦ F tau j + G tau j) =
      (fun tau ↦ F tau j) + (fun tau ↦ G tau j) by rfl, SlashAction.add_slash]
    exact (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_left C D) hC).add
      (UpperHalfPlane.isBigO_exp_mul_im_of_le (le_max_right C D) hD)

/-- Scalar multiplication preserves every defining condition of an actual vector-valued modular
form. -/
theorem IsVectorValuedForm.smul {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ} {F : ℍ → Fin n → ℂ}
    (hF : IsVectorValuedForm rho k F) (c : ℂ) :
    IsVectorValuedForm rho k (fun tau j ↦ c • F tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  holo j := (hF.holo j).const_smul c
  slash_eq gamma j := by
    rw [← Pi.smul_def, ModularForm.SL_smul_slash, hF.slash_eq]
    funext tau
    exact congrFun (Matrix.mulVec_smul (rho gamma) c (F tau)).symm j
  growth gamma j := by
    obtain ⟨C, hC⟩ := hF.growth gamma j
    refine ⟨C, ?_⟩
    rw [show (fun tau ↦ c • F tau j) = c • (fun tau ↦ F tau j) by rfl,
      ModularForm.SL_smul_slash]
    exact hC.const_smul_left c

/-- The `j`-th scalar component of a vector-valued function. -/
abbrev vectorComponent {n : ℕ} (F : ℍ → Fin n → ℂ) (j : Fin n) : ℍ → ℂ :=
  fun tau ↦ F tau j

/-- Every component of the zero vector-valued function is the zero function. -/
theorem vectorComponent_zero {n : ℕ} (j : Fin n) :
    vectorComponent (0 : ℍ → Fin n → ℂ) j = 0 := rfl

/-- Components of a pointwise sum are the sums of the components. -/
theorem vectorComponent_add {n : ℕ} (F G : ℍ → Fin n → ℂ) (j : Fin n) :
    vectorComponent (fun tau i ↦ F tau i + G tau i) j =
      vectorComponent F j + vectorComponent G j := rfl

/-- Components of a pointwise scalar multiple are the scalar multiples of the components. -/
theorem vectorComponent_smul {n : ℕ} (c : ℂ) (F : ℍ → Fin n → ℂ) (j : Fin n) :
    vectorComponent (fun tau i ↦ c • F tau i) j = c • vectorComponent F j := rfl

/-- The single component of a one-dimensional carrier built from a scalar function is that
scalar function. -/
theorem vectorComponent_fin_one_const (f : ℍ → ℂ) (j : Fin 1) :
    vectorComponent (fun tau (_ : Fin 1) ↦ f tau) j = f := rfl

/-! ## Native rational cuspidal expansions -/

/-- Moving a positive period `h` to the least common multiple of `h` and `g` multiplies it by a
positive factor. -/
theorem lcm_div_left_pos {h g : ℕ} (hh : 0 < h) (hg : 0 < g) : 0 < Nat.lcm h g / h :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hh.ne' hg.ne'))
    (Nat.dvd_lcm_left h g)) hh

/-- Moving a positive period `g` to the least common multiple of `h` and `g` multiplies it by a
positive factor. -/
theorem lcm_div_right_pos {h g : ℕ} (hh : 0 < h) (hg : 0 < g) : 0 < Nat.lcm h g / g :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hh.ne' hg.ne'))
    (Nat.dvd_lcm_right h g)) hg

/-- `F` has a cuspidal expansion over the embedding `iota` at the positive integral period `h`.
The native `UpperHalfPlane.qExpansion` of each component is the supplied `K`-power series read
through `iota`, and that series has the required zero constant coefficient. -/
structure HasCuspidalExpansionOver {K : Type*} [Field K] {n : ℕ} (iota : K →+* ℂ)
    (F : ℍ → Fin n → ℂ) (h : ℕ) (a : Fin n → PowerSeries K) : Prop where
  /-- The period is positive. -/
  period_pos : 0 < h
  /-- Each component is periodic with period `h`. -/
  periodic : ∀ j, Periodic ((vectorComponent F j) ∘ ofComplex) (h : ℝ)
  /-- Each component is bounded at `i∞`. -/
  bounded : ∀ j, IsBoundedAtImInfty (vectorComponent F j)
  /-- Each native cusp function is analytic at the origin. -/
  analytic : ∀ j, AnalyticAt ℂ (cuspFunction (h : ℝ) (vectorComponent F j)) 0
  /-- The constant coefficient vanishes. -/
  coeff_zero : ∀ j, (a j).coeff 0 = 0
  /-- The native `q`-expansion is the supplied `K`-expansion read through `iota`. -/
  coeff_eq : ∀ j, qExpansion (h : ℝ) (vectorComponent F j) = (a j).map iota

/-- The zero vector-valued function has the zero rational cuspidal expansion at period one. -/
theorem hasCuspidalExpansionOver_zero {K : Type*} [Field K] {n : ℕ} (iota : K →+* ℂ) :
    HasCuspidalExpansionOver iota (0 : ℍ → Fin n → ℂ) 1 0 where
  period_pos := one_pos
  periodic _ := fun _ ↦ rfl
  bounded j := by
    rw [vectorComponent_zero j]
    exact zero_form_isBoundedAtImInfty
  analytic j := by
    rw [vectorComponent_zero j, Nat.cast_one]
    exact analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl) mdifferentiable_const
      zero_form_isBoundedAtImInfty
  coeff_zero _ := by simp
  coeff_eq j := by
    rw [vectorComponent_zero j, Nat.cast_one]
    simp [qExpansion_zero]

/-- For fixed `F` and period, rational cuspidal coefficients are unique. -/
theorem HasCuspidalExpansionOver.coefficients_unique {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a b : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hb : HasCuspidalExpansionOver iota F h b) : a = b := by
  funext j
  exact PowerSeries.map_injective iota iota.injective
    (ha.coeff_eq j ▸ hb.coeff_eq j)

/-- Coefficientwise form of `coeff_eq`: the `m`-th native coefficient is the image of the
`m`-th supplied coefficient. -/
theorem HasCuspidalExpansionOver.coeff_eq_coeff {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a) (j : Fin n) (m : ℕ) :
    (qExpansion (h : ℝ) (vectorComponent F j)).coeff m = iota ((a j).coeff m) := by
  rw [ha.coeff_eq j, PowerSeries.coeff_map]

/-- The native constant coefficient of every rational cuspidal expansion is zero. -/
theorem HasCuspidalExpansionOver.qExpansion_coeff_zero {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a) (j : Fin n) :
    (qExpansion (h : ℝ) (vectorComponent F j)).coeff 0 = 0 := by
  rw [ha.coeff_eq j, PowerSeries.coeff_map, ha.coeff_zero j, map_zero]

/-- Enlarging a positive integral period by `r` replaces the coefficient series by
`PowerSeries.expand r`, which is the expansion read in `q ^ r`.  This is the period-change
operation used below to compare two expansions at their least common multiple. -/
theorem HasCuspidalExpansionOver.nat_mul {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a) {r : ℕ} (hr : 0 < r) :
    HasCuspidalExpansionOver iota F (r * h)
      (fun j ↦ PowerSeries.expand r hr.ne' (a j)) where
  period_pos := Nat.mul_pos hr ha.period_pos
  periodic j := by
    simpa [Nat.cast_mul] using (ha.periodic j).nat_mul r
  bounded := ha.bounded
  analytic j := by
    simpa [Nat.cast_mul] using analyticAt_cuspFunction_nat_mul
      (show (h : ℝ) ≠ 0 by exact_mod_cast ha.period_pos.ne') hr
      (ha.periodic j) (ha.analytic j)
  coeff_zero j := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using ha.coeff_zero j
  coeff_eq j := by
    rw [Nat.cast_mul, qExpansion_nat_mul
      (show (h : ℝ) ≠ 0 by exact_mod_cast ha.period_pos.ne') hr
      (ha.periodic j) (ha.analytic j), ha.coeff_eq j, PowerSeries.map_expand]

/-- Two expansions at the same period add coefficientwise over `K`. -/
theorem HasCuspidalExpansionOver.add {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F G : ℍ → Fin n → ℂ} {h : ℕ}
    {a b : Fin n → PowerSeries K} (ha : HasCuspidalExpansionOver iota F h a)
    (hb : HasCuspidalExpansionOver iota G h b) :
    HasCuspidalExpansionOver iota (fun tau j ↦ F tau j + G tau j) h
      (fun j ↦ a j + b j) where
  period_pos := ha.period_pos
  periodic j := (ha.periodic j).add (hb.periodic j)
  bounded j := (ha.bounded j).add (hb.bounded j)
  analytic j := by
    rw [vectorComponent_add F G j,
      cuspFunction_add (ha.analytic j).continuousAt (hb.analytic j).continuousAt]
    exact (ha.analytic j).add (hb.analytic j)
  coeff_zero j := by simp [map_add, ha.coeff_zero j, hb.coeff_zero j]
  coeff_eq j := by
    rw [vectorComponent_add F G j,
      qExpansion_add (ha.analytic j) (hb.analytic j), ha.coeff_eq j, hb.coeff_eq j, map_add]

/-- Scalar multiplication by an element of `K` preserves a rational cuspidal expansion. -/
theorem HasCuspidalExpansionOver.smul {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a) (c : K) :
    HasCuspidalExpansionOver iota (fun tau j ↦ iota c • F tau j) h
      (fun j ↦ (PowerSeries.C c) * a j) where
  period_pos := ha.period_pos
  periodic j := (ha.periodic j).smul (iota c)
  bounded j := (ha.bounded j).const_smul_left (iota c)
  analytic j := by
    rw [vectorComponent_smul (iota c) F j,
      cuspFunction_smul (ha.analytic j).continuousAt]
    exact (ha.analytic j).const_smul
  coeff_zero j := by simp [ha.coeff_zero j]
  coeff_eq j := by
    rw [vectorComponent_smul (iota c) F j, qExpansion_smul (ha.analytic j), ha.coeff_eq j]
    ext m
    simp [PowerSeries.coeff_C_mul]

/-- Coefficients may be transported along a field embedding when the complex embeddings are
compatible.  The underlying analytic function and native `q`-expansion do not change. -/
theorem HasCuspidalExpansionOver.map {K L : Type*} [Field K] [Field L] {n : ℕ}
    {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} (phi : K →+* L)
    (hcompat : iotaL.comp phi = iotaK) {F : ℍ → Fin n → ℂ} {h : ℕ}
    {a : Fin n → PowerSeries K} (ha : HasCuspidalExpansionOver iotaK F h a) :
    HasCuspidalExpansionOver iotaL F h (fun j ↦ (a j).map phi) where
  period_pos := ha.period_pos
  periodic := ha.periodic
  bounded := ha.bounded
  analytic := ha.analytic
  coeff_zero j := by simp [ha.coeff_zero j]
  coeff_eq j := by
    rw [ha.coeff_eq j, ← hcompat]
    ext m
    simp [PowerSeries.coeff_map]

/-- Expansions with different positive integral periods add after both are moved to their least
common multiple. -/
theorem HasCuspidalExpansionOver.add_lcm {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F G : ℍ → Fin n → ℂ} {h g : ℕ}
    {a b : Fin n → PowerSeries K} (ha : HasCuspidalExpansionOver iota F h a)
    (hb : HasCuspidalExpansionOver iota G g b) :
    HasCuspidalExpansionOver iota (fun tau j ↦ F tau j + G tau j) (Nat.lcm h g)
      (fun j ↦ PowerSeries.expand (Nat.lcm h g / h)
          (lcm_div_left_pos ha.period_pos hb.period_pos).ne' (a j) +
        PowerSeries.expand (Nat.lcm h g / g)
          (lcm_div_right_pos ha.period_pos hb.period_pos).ne' (b j)) := by
  have ha' := ha.nat_mul (lcm_div_left_pos ha.period_pos hb.period_pos)
  have hb' := hb.nat_mul (lcm_div_right_pos ha.period_pos hb.period_pos)
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_left h g)] at ha'
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_right h g)] at hb'
  exact ha'.add hb'

/-- A `K`-linear combination of expansions with unrelated periods is defined at their least
common multiple.  This is the consumer-facing form of `add_lcm`. -/
theorem HasCuspidalExpansionOver.smul_add_smul_lcm {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F G : ℍ → Fin n → ℂ} {h g : ℕ}
    {a b : Fin n → PowerSeries K} (ha : HasCuspidalExpansionOver iota F h a)
    (hb : HasCuspidalExpansionOver iota G g b) (c d : K) :
    HasCuspidalExpansionOver iota
      (fun tau j ↦ iota c • F tau j + iota d • G tau j) (Nat.lcm h g)
      (fun j ↦ PowerSeries.expand (Nat.lcm h g / h)
          (lcm_div_left_pos ha.period_pos hb.period_pos).ne' (PowerSeries.C c * a j) +
        PowerSeries.expand (Nat.lcm h g / g)
          (lcm_div_right_pos ha.period_pos hb.period_pos).ne' (PowerSeries.C d * b j)) :=
  (ha.smul c).add_lcm (hb.smul d)

/-! ## The full space of rational cuspidal vector-valued forms -/

/-- An actual weight-`k` vector-valued form whose native cuspidal expansion is defined over
`K`, at some positive integral period. -/
def IsRationalCuspidalVectorForm {K : Type*} [Field K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ) (k : ℤ)
    (F : ℍ → Fin n → ℂ) : Prop :=
  IsVectorValuedForm rho k F ∧
    ∃ (h : ℕ) (a : Fin n → PowerSeries K), HasCuspidalExpansionOver iota F h a

/-- Build a rational cuspidal vector-valued form from its actual modular-form carrier and one
native cuspidal expansion. -/
theorem IsRationalCuspidalVectorForm.mk {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} (hF : IsVectorValuedForm rho k F) {h : ℕ}
    {a : Fin n → PowerSeries K} (ha : HasCuspidalExpansionOver iota F h a) :
    IsRationalCuspidalVectorForm rho iota k F :=
  ⟨hF, h, a, ha⟩

/-- Defining characterization of `IsRationalCuspidalVectorForm`, so that consumers never have
to unfold the definition. -/
theorem isRationalCuspidalVectorForm_iff {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} :
    IsRationalCuspidalVectorForm rho iota k F ↔
      IsVectorValuedForm rho k F ∧
        ∃ (h : ℕ) (a : Fin n → PowerSeries K), HasCuspidalExpansionOver iota F h a := Iff.rfl

/-- The modular-form carrier of a rational cuspidal vector-valued form. -/
theorem IsRationalCuspidalVectorForm.isVectorValuedForm {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} (hF : IsRationalCuspidalVectorForm rho iota k F) :
    IsVectorValuedForm rho k F := hF.1

/-- The native cuspidal expansion of a rational cuspidal vector-valued form. -/
theorem IsRationalCuspidalVectorForm.exists_hasCuspidalExpansionOver {K : Type*} [Field K]
    {n : ℕ} {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} (hF : IsRationalCuspidalVectorForm rho iota k F) :
    ∃ (h : ℕ) (a : Fin n → PowerSeries K), HasCuspidalExpansionOver iota F h a := hF.2

/-- The `K`-subspace `S_k(rho; K)` of actual vector-valued forms with native rational cuspidal
expansions.  The scalar action on complex values is the one induced by `iota`. -/
def rationalCuspidalFormSubmodule {K : Type*} [Field K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i) :
    letI : Algebra K ℂ := iota.toAlgebra
    Submodule K (ℍ → Fin n → ℂ) := by
  letI : Algebra K ℂ := iota.toAlgebra
  exact
    { carrier := {F | IsRationalCuspidalVectorForm rho iota k F}
      zero_mem' := ⟨isVectorValuedForm_zero rho k hneg hsemi,
        ⟨1, 0, hasCuspidalExpansionOver_zero iota⟩⟩
      add_mem' := by
        rintro F G ⟨hF, h, a, ha⟩ ⟨hG, g, b, hb⟩
        exact ⟨hF.add hG, Nat.lcm h g, _, ha.add_lcm hb⟩
      smul_mem' := by
        rintro c F ⟨hF, h, a, ha⟩
        have hsmul : c • F = fun tau j ↦ iota c • F tau j := by
          funext tau j
          simp [Pi.smul_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        rw [hsmul]
        exact ⟨hF.smul (iota c), h, fun j ↦ PowerSeries.C c * a j, ha.smul c⟩ }

@[simp]
theorem mem_rationalCuspidalFormSubmodule_iff {K : Type*} [Field K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i)
    (F : ℍ → Fin n → ℂ) :
    letI : Algebra K ℂ := iota.toAlgebra
    F ∈ rationalCuspidalFormSubmodule rho iota k hneg hsemi ↔
      IsRationalCuspidalVectorForm rho iota k F := Iff.rfl

/-! ## Vanishing at every cusp and native cusp forms -/

/-- A component with a rational cuspidal expansion tends to zero at `i∞`. -/
theorem HasCuspidalExpansionOver.isZeroAtImInfty {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hF : ∀ j, MDiff (vectorComponent F j)) (j : Fin n) :
    IsZeroAtImInfty (vectorComponent F j) := by
  have ht := tendsto_atImInfty_of_hasSum_qExpansion (show 0 < (h : ℝ) by exact_mod_cast
    ha.period_pos) (fun tau ↦ hasSum_qExpansion (show 0 < (h : ℝ) by exact_mod_cast
      ha.period_pos) (ha.periodic j) (hF j) (ha.bounded j) tau)
  rw [ha.qExpansion_coeff_zero j] at ht
  exact ht

/-- The representation law turns every translated coordinate into a finite linear combination
of coordinates.  Hence a rational cuspidal expansion forces every coordinate to vanish after
every modular translate. -/
theorem HasCuspidalExpansionOver.slash_isZeroAtImInfty {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hF : IsVectorValuedForm rho k F) (gamma : SL(2, ℤ)) (j : Fin n) :
    IsZeroAtImInfty ((vectorComponent F j) ∣[k] gamma) := by
  rw [hF.slash_eq gamma j]
  simpa [IsZeroAtImInfty, Filter.ZeroAtFilter, Matrix.mulVec, dotProduct, vectorComponent] using
    tendsto_finsetSum Finset.univ fun x _ ↦
      (ha.isZeroAtImInfty hF.holo x).const_mul (rho gamma j x)

/-- If a finite-index subgroup is independently supplied inside the kernel of `rho`, then each
coordinate is a genuine native cusp form for that subgroup.  Only triviality of `rho` on the
subgroup is used, so no congruence condition is required. -/
def coordinateCuspForm {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hF : IsVectorValuedForm rho k F) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hkernel : ∀ gamma ∈ Γ, rho gamma = 1) (j : Fin n) :
    CuspForm Γ k where
  toFun := vectorComponent F j
  slash_action_eq' gamma hgamma := by
    obtain ⟨gamma, hgamma, rfl⟩ := hgamma
    -- `vectorComponent F j` is the scalar component; the subgroup coercion is definitional.
    change (vectorComponent F j) ∣[k] gamma = vectorComponent F j
    rw [hF.slash_eq gamma j, hkernel gamma hgamma]
    simp
  holo' := hF.holo j
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro gamma _
    exact ha.slash_isZeroAtImInfty hF gamma j

@[simp]
theorem coordinateCuspForm_apply {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hF : IsVectorValuedForm rho k F) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hkernel : ∀ gamma ∈ Γ, rho gamma = 1)
    (j : Fin n) (tau : ℍ) :
    coordinateCuspForm ha hF Γ hkernel j tau = F tau j := (rfl)

/-- The bundled coordinate cusp form retains the supplied `K`-coefficient sequence. -/
theorem coordinateCuspForm_qExpansion_coeff {K : Type*} [Field K] {n : ℕ}
    {iota : K →+* ℂ} {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {k : ℤ}
    {F : ℍ → Fin n → ℂ} {h : ℕ} {a : Fin n → PowerSeries K}
    (ha : HasCuspidalExpansionOver iota F h a)
    (hF : IsVectorValuedForm rho k F) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hkernel : ∀ gamma ∈ Γ, rho gamma = 1)
    (j : Fin n) (m : ℕ) :
    (qExpansion (h : ℝ) (coordinateCuspForm ha hF Γ hkernel j)).coeff m =
      iota ((a j).coeff m) :=
  ha.coeff_eq_coeff j m

/-- A nonzero native constant coefficient rules out a cuspidal expansion.  This is the boundary
used by the Eisenstein-series test. -/
theorem not_exists_hasCuspidalExpansionOver_of_coeff_zero_ne {K : Type*} [Field K] {n : ℕ}
    (iota : K →+* ℂ) (F : ℍ → Fin n → ℂ) (h : ℕ) (j : Fin n)
    (hj : (qExpansion (h : ℝ) (vectorComponent F j)).coeff 0 ≠ 0) :
    ¬ ∃ a, HasCuspidalExpansionOver iota F h a := by
  rintro ⟨a, ha⟩
  exact hj (ha.qExpansion_coeff_zero j)

/-- Failure of boundedness at `i∞` rules out a cuspidal expansion.  This is the boundary used
by the inverse-discriminant test. -/
theorem not_exists_hasCuspidalExpansionOver_of_not_isBoundedAtImInfty {K : Type*} [Field K] {n : ℕ}
    (iota : K →+* ℂ) (F : ℍ → Fin n → ℂ) (h : ℕ) (j : Fin n)
    (hj : ¬ IsBoundedAtImInfty (vectorComponent F j)) :
    ¬ ∃ a, HasCuspidalExpansionOver iota F h a := by
  rintro ⟨a, ha⟩
  exact hj (ha.bounded j)

/-- A native coefficient outside the image of `iota` rules out an expansion over `K`.  This is
the field-of-definition boundary used by scalar multiples such as `√2 · Delta`. -/
theorem not_exists_hasCuspidalExpansionOver_of_coeff_notMem_range {K : Type*} [Field K] {n : ℕ}
    (iota : K →+* ℂ) (F : ℍ → Fin n → ℂ) (h : ℕ) (j : Fin n) (m : ℕ)
    (hj : (qExpansion (h : ℝ) (vectorComponent F j)).coeff m ∉ Set.range iota) :
    ¬ ∃ a, HasCuspidalExpansionOver iota F h a := by
  rintro ⟨a, ha⟩
  exact hj ⟨(a j).coeff m, (ha.coeff_eq_coeff j m).symm⟩

/-! ### Concrete boundary examples -/

/-- The value of `E₄` at `i∞` is one. -/
theorem valueAtInfty_E4 : valueAtInfty (ModularForm.E₄ : ℍ → ℂ) = 1 := by
  have hanalytic : AnalyticAt ℂ (cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
      one_mem_strictPeriods_SL
  have hper : Periodic ((ModularForm.E₄ : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
  rw [← qExpansion_coeff_zero one_pos hanalytic hper]
  simpa using EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩

/-- The native level-one Eisenstein series `E₄`, viewed as a one-coordinate function, has no
cuspidal expansion over any field, at any period: a cuspidal expansion forces the constant
coefficient to vanish, and at every positive period that coefficient is the value of `E₄` at
`i∞`, which is one. -/
theorem not_exists_hasCuspidalExpansionOver_E4 {K : Type*} [Field K]
    (iota : K →+* ℂ) (h : ℕ) :
    ¬ ∃ a, HasCuspidalExpansionOver iota
      (fun tau (_ : Fin 1) ↦ ModularForm.E₄ tau) h a := by
  rintro ⟨a, ha⟩
  have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast ha.period_pos
  have hzero := ha.qExpansion_coeff_zero 0
  rw [vectorComponent_fin_one_const (ModularForm.E₄ : ℍ → ℂ) 0] at hzero
  rw [qExpansion_coeff_zero hpos
      (by simpa [vectorComponent_fin_one_const] using ha.analytic 0)
      (by simpa [vectorComponent_fin_one_const] using ha.periodic 0),
    valueAtInfty_E4] at hzero
  exact one_ne_zero hzero

/-- The inverse modular discriminant, viewed as a one-coordinate function, has no cuspidal
expansion at any integral period because the actual function is unbounded at `i∞`. -/
theorem not_exists_hasCuspidalExpansionOver_inv_discriminant {K : Type*} [Field K]
    (iota : K →+* ℂ) (h : ℕ) :
    ¬ ∃ a, HasCuspidalExpansionOver iota
      (fun tau (_ : Fin 1) ↦ (ModularForm.discriminant tau)⁻¹) h a := by
  apply not_exists_hasCuspidalExpansionOver_of_not_isBoundedAtImInfty iota _ h 0
  rw [vectorComponent_fin_one_const (fun tau ↦ (ModularForm.discriminant tau)⁻¹) 0,
    ← Pi.inv_def]
  exact not_isBoundedAtImInfty_inv_discriminant

/-- The cusp function of `√2 · Δ` at period one is analytic at the origin. -/
theorem analyticAt_cuspFunction_zero_sqrtTwo_discriminant : AnalyticAt ℂ
    (cuspFunction 1 ((Real.sqrt 2 : ℂ) • (ModularForm.discriminant : ℍ → ℂ))) 0 := by
  have hDelta : AnalyticAt ℂ (cuspFunction 1 (ModularForm.discriminant : ℍ → ℂ)) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero
        CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  rw [cuspFunction_smul hDelta.continuousAt]
  exact hDelta.const_smul

/-- `√2 · Δ` is periodic with period one. -/
theorem periodic_sqrtTwo_discriminant :
    Periodic (((Real.sqrt 2 : ℂ) • (ModularForm.discriminant : ℍ → ℂ)) ∘ ofComplex) 1 := by
  have hper : Periodic ((ModularForm.discriminant : ℍ → ℂ) ∘ ofComplex) 1 := by
    simpa using
      SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
        one_mem_strictPeriods_SL
  intro z
  simpa [Function.comp_apply] using congrArg (fun w ↦ (Real.sqrt 2 : ℂ) * w) (hper z)

/-- At every positive period `h` the coefficient of `q ^ h` in the expansion of `√2 · Δ` is the
period-one coefficient of `q`, namely `√2`. -/
theorem qExpansion_coeff_sqrtTwo_discriminant {h : ℕ} (hh : 0 < h) :
    (qExpansion (h : ℝ) ((Real.sqrt 2 : ℂ) • (ModularForm.discriminant : ℍ → ℂ))).coeff h =
      (Real.sqrt 2 : ℂ) := by
  have hDelta : AnalyticAt ℂ (cuspFunction 1 (ModularForm.discriminant : ℍ → ℂ)) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero
        CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hcast : ((h : ℝ)) = ((h : ℕ) * (1 : ℝ)) := by ring
  rw [hcast, qExpansion_nat_mul one_ne_zero hh periodic_sqrtTwo_discriminant
      analyticAt_cuspFunction_zero_sqrtTwo_discriminant]
  rw [qExpansion_smul hDelta]
  simpa [ModularForm.discriminant_qExpansion_coeff_one] using
    PowerSeries.coeff_expand_mul (p := h) (hp := hh.ne')
      (φ := (Real.sqrt 2 : ℂ) • qExpansion 1 (ModularForm.discriminant : ℍ → ℂ)) 1

/-- The coefficient of `q ^ h` in the period-`h` expansion of `√2 · Δ` is `√2`, so at no period
is this native expansion defined over `ℚ`, even though it is defined over a field containing
`√2`. -/
theorem not_exists_hasCuspidalExpansionOver_rat_sqrtTwo_discriminant (h : ℕ) :
    ¬ ∃ a, HasCuspidalExpansionOver (Rat.castHom ℂ)
      (fun tau (_ : Fin 1) ↦ (Real.sqrt 2 : ℂ) • ModularForm.discriminant tau) h a := by
  rintro ⟨a, ha⟩
  refine not_exists_hasCuspidalExpansionOver_of_coeff_notMem_range (Rat.castHom ℂ) _ h 0 h ?_
    ⟨a, ha⟩
  rw [vectorComponent_fin_one_const
    (fun tau ↦ (Real.sqrt 2 : ℂ) • ModularForm.discriminant tau) 0, ← Pi.smul_def,
    qExpansion_coeff_sqrtTwo_discriminant ha.period_pos]
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  exact ⟨q, by simpa using congrArg Complex.re hq⟩

/-- `E₄` is not a rational cuspidal vector-valued form over any field, at any weight: the
period-existential condition fails at every period. -/
theorem not_isRationalCuspidalVectorForm_E4 {K : Type*} [Field K]
    (rho : SL(2, ℤ) →* Matrix (Fin 1) (Fin 1) ℂ) (iota : K →+* ℂ) (k : ℤ) :
    ¬ IsRationalCuspidalVectorForm rho iota k
      (fun tau (_ : Fin 1) ↦ ModularForm.E₄ tau) := by
  rintro ⟨-, h, a, ha⟩
  exact not_exists_hasCuspidalExpansionOver_E4 iota h ⟨a, ha⟩

/-- `√2 · Δ` is not a rational cuspidal vector-valued form over `ℚ`, at any weight: its
coefficient of `q ^ h` is `√2` at every period `h`. -/
theorem not_isRationalCuspidalVectorForm_rat_sqrtTwo_discriminant
    (rho : SL(2, ℤ) →* Matrix (Fin 1) (Fin 1) ℂ) (k : ℤ) :
    ¬ IsRationalCuspidalVectorForm rho (Rat.castHom ℂ) k
      (fun tau (_ : Fin 1) ↦ (Real.sqrt 2 : ℂ) • ModularForm.discriminant tau) := by
  rintro ⟨-, h, a, ha⟩
  exact not_exists_hasCuspidalExpansionOver_rat_sqrtTwo_discriminant h ⟨a, ha⟩

/-! ### Direct consumers -/

/-- The rational coefficient sequence of the one-coordinate discriminant, obtained from the
public integrality theorem for its native `q`-expansion. -/
def discriminantRationalCoefficients (_ : Fin 1) : PowerSeries ℚ := PowerSeries.mk fun m ↦
  ((ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast m).choose : ℚ)

theorem discriminant_qExpansion_coeff_eq_ratCast (j : Fin 1) (m : ℕ) :
    (qExpansion 1 ModularForm.discriminant).coeff m =
      Rat.castHom ℂ ((discriminantRationalCoefficients j).coeff m) := by
  simpa [discriminantRationalCoefficients] using
    (ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast m).choose_spec

/-- The native modular discriminant supplies a concrete cuspidal-expansion consumer at period
one. -/
theorem hasCuspidalExpansionOver_discriminant :
    HasCuspidalExpansionOver (Rat.castHom ℂ)
      (fun tau (_ : Fin 1) ↦ ModularForm.discriminant tau) 1
      discriminantRationalCoefficients where
  period_pos := one_pos
  periodic j := by
    rw [vectorComponent_fin_one_const (ModularForm.discriminant : ℍ → ℂ) j]
    norm_num only [Nat.cast_one]
    exact SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL
  bounded _ := ModularForm.discriminant_isZeroAtImInfty.isBoundedAtImInfty
  analytic j := by
    rw [vectorComponent_fin_one_const (ModularForm.discriminant : ℍ → ℂ) j]
    norm_num only [Nat.cast_one]
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
  coeff_zero j := by
    apply (Rat.castHom ℂ).injective
    rw [← discriminant_qExpansion_coeff_eq_ratCast j 0,
      ModularForm.discriminant_qExpansion_coeff_zero, map_zero]
  coeff_eq j := by
    rw [vectorComponent_fin_one_const (ModularForm.discriminant : ℍ → ℂ) j]
    norm_num only [Nat.cast_one]
    ext m
    rw [PowerSeries.coeff_map]
    exact discriminant_qExpansion_coeff_eq_ratCast j m

/-- The same discriminant expansion at period two, read in `q ^ 2`, so that its odd
coefficients vanish. -/
theorem hasCuspidalExpansionOver_discriminant_period_two :
    HasCuspidalExpansionOver (Rat.castHom ℂ)
      (fun tau (_ : Fin 1) ↦ ModularForm.discriminant tau) 2
      (fun j ↦ PowerSeries.expand 2 two_ne_zero (discriminantRationalCoefficients j)) := by
  simpa using hasCuspidalExpansionOver_discriminant.nat_mul (by norm_num : 0 < 2)

/-- The concrete coefficient field generated by `√2` inside `ℂ`. -/
def sqrtTwoSubfield : Subfield ℂ :=
  Subfield.closure {(Real.sqrt 2 : ℂ)}

/-- The distinguished element `√2` of `sqrtTwoSubfield`. -/
def sqrtTwoInSubfield : sqrtTwoSubfield :=
  ⟨(Real.sqrt 2 : ℂ), Subfield.subset_closure (by simp)⟩

/-- The positive field-of-definition companion to
`not_exists_hasCuspidalExpansionOver_rat_sqrtTwo_discriminant`: `√2 · Δ` has its native
cuspidal expansion over the subfield `ℚ(√2) ⊆ ℂ`. -/
theorem exists_hasCuspidalExpansionOver_sqrtTwo_discriminant :
    ∃ a, HasCuspidalExpansionOver sqrtTwoSubfield.subtype
      (fun tau (_ : Fin 1) ↦ (Real.sqrt 2 : ℂ) • ModularForm.discriminant tau) 1 a := by
  have hcompat : sqrtTwoSubfield.subtype.comp (algebraMap ℚ sqrtTwoSubfield) =
      Rat.castHom ℂ := by
    ext q
    simp [sqrtTwoSubfield]
  have hmap := hasCuspidalExpansionOver_discriminant.map
    (algebraMap ℚ sqrtTwoSubfield) hcompat
  refine ⟨fun j ↦ PowerSeries.C sqrtTwoInSubfield *
    (discriminantRationalCoefficients j).map (algebraMap ℚ sqrtTwoSubfield), ?_⟩
  simpa [sqrtTwoInSubfield] using hmap.smul sqrtTwoInSubfield

/-- The same `ℚ(√2)`-rational expansion at period two. -/
theorem exists_hasCuspidalExpansionOver_sqrtTwo_discriminant_period_two :
    ∃ a, HasCuspidalExpansionOver sqrtTwoSubfield.subtype
      (fun tau (_ : Fin 1) ↦ (Real.sqrt 2 : ℂ) • ModularForm.discriminant tau) 2 a := by
  obtain ⟨a, ha⟩ := exists_hasCuspidalExpansionOver_sqrtTwo_discriminant
  exact ⟨_, ha.nat_mul (by norm_num : 0 < 2)⟩

/-! ## Deficient-place witnesses -/

/-- A coefficient sequence is unbounded at a finite place, as in Calegari–Dimitrov–Tang,
§7.4.8 (pp. 694–695). -/
def FinitePlaceCoefficientUnbounded {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (a : PowerSeries K) : Prop :=
  ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧ C < v (a.coeff m)

/-- The series with coefficients `p⁻ᵐ`, used only to test the finite-place growth predicate.
It is a bare coefficient series and is not asserted to be the expansion of a modular form. -/
def inversePowerSequence (p : ℕ) : PowerSeries ℚ := PowerSeries.mk fun m ↦ ((p : ℚ)⁻¹) ^ m

/-- If a supplied finite place expands `p⁻¹`, then the bare sequence `p⁻ᵐ` is unbounded there.
This theorem tests only `FinitePlaceCoefficientUnbounded`; it does not manufacture a form. -/
theorem finitePlaceCoefficientUnbounded_inversePowerSequence (v : FinitePlace ℚ) (p : ℕ)
    (hp : 1 < v ((p : ℚ)⁻¹)) :
    FinitePlaceCoefficientUnbounded v (inversePowerSequence p) := by
  intro C
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max C 1) hp
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    subst m
    simp at hm
  refine ⟨m, hmpos, (le_max_left C 1).trans_lt ?_⟩
  rw [inversePowerSequence, PowerSeries.coeff_mk, map_pow]
  exact hm

/-- A positive period change preserves finite-place unboundedness: the original coefficients
remain on the subsequence `r * m`. -/
theorem FinitePlaceCoefficientUnbounded.expand {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} (ha : FinitePlaceCoefficientUnbounded v a)
    {r : ℕ} (hr : 0 < r) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.expand r hr.ne' a) := by
  intro C
  obtain ⟨m, hm, hCm⟩ := ha C
  refine ⟨r * m, Nat.mul_pos hr hm, ?_⟩
  rw [PowerSeries.coeff_expand_mul]
  exact hCm

/-- Multiplication by a nonzero field element preserves finite-place coefficient
unboundedness. -/
theorem FinitePlaceCoefficientUnbounded.const_mul {K : Type*} [Field K] [NumberField K]
    {v : FinitePlace K} {a : PowerSeries K} (ha : FinitePlaceCoefficientUnbounded v a)
    {c : K} (hc : c ≠ 0) :
    FinitePlaceCoefficientUnbounded v (PowerSeries.C c * a) := by
  intro C
  have hvc : 0 < v c := FinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha (C / v c)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul]
  simpa [mul_comm] using (div_lt_iff₀ hvc).mp hCm

/-- A finite-place unbounded sequence transports along a field embedding when a supplied power
normalization identifies the new norm of `phi x` with the `e`-th power of the old norm of `x`.
The normalization at zero forces the exponent to be positive. -/
theorem FinitePlaceCoefficientUnbounded.map_of_pow_eq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    {v : FinitePlace K} {w : FinitePlace L} (phi : K →+* L) {a : PowerSeries K}
    (ha : FinitePlaceCoefficientUnbounded v a) {e : ℕ}
    (hnorm : ∀ x, w (phi x) = (v x) ^ e) :
    FinitePlaceCoefficientUnbounded w (a.map phi) := by
  have he : 0 < e := by
    by_contra he
    have he0 : e = 0 := Nat.eq_zero_of_not_pos he
    simpa [he0] using hnorm 0
  intro C
  obtain ⟨m, hm, hCm⟩ := ha (max C 1)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_map, hnorm]
  exact (lt_of_le_of_lt (le_max_left C 1) hCm).trans_le
    (le_self_pow₀ (le_of_lt ((le_max_right C 1).trans_lt hCm)) he.ne')

/-- A coefficient sequence violates the weight-`k` archimedean threshold at the usual absolute
value `v`, as in Calegari–Dimitrov–Tang, §7.4.8 (pp. 694–695). The place is applied exactly once;
this is not the square of its modulus. -/
def InfinitePlaceCoefficientUnbounded {K : Type*} [Field K]
    (v : InfinitePlace K) (k : ℤ) (epsilon : ℝ) (a : PowerSeries K) : Prop :=
  0 < epsilon ∧ ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧
    C * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon) < v (a.coeff m)

/-- A positive period change preserves archimedean unboundedness with the same weight and
epsilon. -/
theorem InfinitePlaceCoefficientUnbounded.expand {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    (ha : InfinitePlaceCoefficientUnbounded v k epsilon a) {r : ℕ} (hr : 0 < r) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.expand r hr.ne' a) := by
  refine ⟨ha.1, fun C ↦ ?_⟩
  let alpha : ℝ := ((k : ℝ) - 1) / 2 + epsilon
  by_cases hC : 0 < C
  · obtain ⟨m, hm, hCm⟩ := ha.2 (C * (r : ℝ) ^ alpha)
    refine ⟨r * m, Nat.mul_pos hr hm, ?_⟩
    rw [PowerSeries.coeff_expand_mul]
    calc
      C * ((r * m : ℕ) : ℝ) ^ alpha =
          (C * (r : ℝ) ^ alpha) * (m : ℝ) ^ alpha := by
            rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
            ring
      _ < v ((a.coeff m)) := hCm
  · obtain ⟨m, hm, h0m⟩ := ha.2 0
    refine ⟨r * m, Nat.mul_pos hr hm, ?_⟩
    rw [PowerSeries.coeff_expand_mul]
    have h0 : 0 < v (a.coeff m) := by simpa using h0m
    exact lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hC)
        (Real.rpow_nonneg (by positivity) _)) h0

/-- Multiplication by a nonzero field element preserves archimedean coefficient
unboundedness. -/
theorem InfinitePlaceCoefficientUnbounded.const_mul {K : Type*} [Field K]
    {v : InfinitePlace K} {k : ℤ} {epsilon : ℝ} {a : PowerSeries K}
    (ha : InfinitePlaceCoefficientUnbounded v k epsilon a) {c : K} (hc : c ≠ 0) :
    InfinitePlaceCoefficientUnbounded v k epsilon (PowerSeries.C c * a) := by
  refine ⟨ha.1, fun C ↦ ?_⟩
  have hvc : 0 < v c := InfinitePlace.pos_iff.mpr hc
  obtain ⟨m, hm, hCm⟩ := ha.2 (C / v c)
  refine ⟨m, hm, ?_⟩
  rw [PowerSeries.coeff_C_mul, map_mul]
  calc
    C * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon) =
        v c * ((C / v c) * (m : ℝ) ^ (((k : ℝ) - 1) / 2 + epsilon)) := by
          field_simp
    _ < v c * v (a.coeff m) := mul_lt_mul_of_pos_left hCm hvc

/-- A finite-place deficiency witness records an actual form, its native rational cuspidal
expansion, a component, and the unbounded coefficient sequence. -/
structure FiniteDeficiencyWitness {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ)
    (v : FinitePlace K) where
  /-- The integral weight of the witness. -/
  weight : ℤ
  /-- The vector-valued modular form exhibiting the deficiency. -/
  form : ℍ → Fin n → ℂ
  isForm : IsVectorValuedForm rho weight form
  /-- The period used by the cuspidal expansion. -/
  period : ℕ
  /-- The coefficients of the cuspidal expansion. -/
  coeff : Fin n → PowerSeries K
  expansion : HasCuspidalExpansionOver iota form period coeff
  /-- The component whose coefficients are unbounded. -/
  component : Fin n
  unbounded : FinitePlaceCoefficientUnbounded v (coeff component)

/-- An infinite-place deficiency witness uses the usual infinite-place modulus and the exact
weight threshold `(k - 1) / 2 + epsilon`. -/
structure InfiniteDeficiencyWitness {K : Type*} [Field K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ)
    (v : InfinitePlace K) where
  /-- The integral weight of the witness. -/
  weight : ℤ
  /-- The vector-valued modular form exhibiting the deficiency. -/
  form : ℍ → Fin n → ℂ
  isForm : IsVectorValuedForm rho weight form
  /-- The period used by the cuspidal expansion. -/
  period : ℕ
  /-- The coefficients of the cuspidal expansion. -/
  coeff : Fin n → PowerSeries K
  expansion : HasCuspidalExpansionOver iota form period coeff
  /-- The component whose coefficients are unbounded. -/
  component : Fin n
  /-- The positive margin above the critical growth exponent. -/
  epsilon : ℝ
  unbounded : InfinitePlaceCoefficientUnbounded v weight epsilon (coeff component)

/-- Changing to a positive multiple of the period preserves a finite deficiency witness. -/
@[expose]
def FiniteDeficiencyWitness.natMulPeriod {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : FinitePlace K} (w : FiniteDeficiencyWitness rho iota v)
    (r : ℕ) (hr : 0 < r) : FiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := w.form
  isForm := w.isForm
  period := r * w.period
  coeff := fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j)
  expansion := w.expansion.nat_mul hr
  component := w.component
  unbounded := w.unbounded.expand hr

section FiniteNatMulPeriod

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {v : FinitePlace K}
  (w : FiniteDeficiencyWitness rho iota v) {r : ℕ} (hr : 0 < r)

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_weight :
    (w.natMulPeriod r hr).weight = w.weight := rfl

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_form :
    (w.natMulPeriod r hr).form = w.form := rfl

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_period :
    (w.natMulPeriod r hr).period = r * w.period := rfl

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_coeff :
    (w.natMulPeriod r hr).coeff = fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j) := rfl

@[simp]
theorem FiniteDeficiencyWitness.natMulPeriod_component :
    (w.natMulPeriod r hr).component = w.component := rfl

end FiniteNatMulPeriod

/-- Changing to a positive multiple of the period preserves an infinite deficiency witness,
with the same usual infinite-place modulus and the same epsilon. -/
@[expose]
def InfiniteDeficiencyWitness.natMulPeriod {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : InfinitePlace K} (w : InfiniteDeficiencyWitness rho iota v)
    (r : ℕ) (hr : 0 < r) : InfiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := w.form
  isForm := w.isForm
  period := r * w.period
  coeff := fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j)
  expansion := w.expansion.nat_mul hr
  component := w.component
  epsilon := w.epsilon
  unbounded := w.unbounded.expand hr

section InfiniteNatMulPeriod

variable {K : Type*} [Field K] {n : ℕ}
  {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {v : InfinitePlace K}
  (w : InfiniteDeficiencyWitness rho iota v) {r : ℕ} (hr : 0 < r)

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_weight :
    (w.natMulPeriod r hr).weight = w.weight := rfl

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_form :
    (w.natMulPeriod r hr).form = w.form := rfl

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_period :
    (w.natMulPeriod r hr).period = r * w.period := rfl

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_coeff :
    (w.natMulPeriod r hr).coeff = fun j ↦ PowerSeries.expand r hr.ne' (w.coeff j) := rfl

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_component :
    (w.natMulPeriod r hr).component = w.component := rfl

@[simp]
theorem InfiniteDeficiencyWitness.natMulPeriod_epsilon :
    (w.natMulPeriod r hr).epsilon = w.epsilon := rfl

end InfiniteNatMulPeriod

/-- A nonzero `K`-scalar multiple of a finite deficiency witness is again a witness. -/
@[expose]
def FiniteDeficiencyWitness.smul {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : FinitePlace K} (w : FiniteDeficiencyWitness rho iota v)
    (c : K) (hc : c ≠ 0) : FiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := fun tau j ↦ iota c • w.form tau j
  isForm := w.isForm.smul (iota c)
  period := w.period
  coeff := fun j ↦ PowerSeries.C c * w.coeff j
  expansion := w.expansion.smul c
  component := w.component
  unbounded := w.unbounded.const_mul hc

section FiniteSmul

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {v : FinitePlace K}
  (w : FiniteDeficiencyWitness rho iota v) {c : K} (hc : c ≠ 0)

@[simp]
theorem FiniteDeficiencyWitness.smul_weight : (w.smul c hc).weight = w.weight := rfl

@[simp]
theorem FiniteDeficiencyWitness.smul_form :
    (w.smul c hc).form = fun tau j ↦ iota c • w.form tau j := rfl

@[simp]
theorem FiniteDeficiencyWitness.smul_period : (w.smul c hc).period = w.period := rfl

@[simp]
theorem FiniteDeficiencyWitness.smul_coeff :
    (w.smul c hc).coeff = fun j ↦ PowerSeries.C c * w.coeff j := rfl

@[simp]
theorem FiniteDeficiencyWitness.smul_component : (w.smul c hc).component = w.component := rfl

end FiniteSmul

/-- A nonzero `K`-scalar multiple of an infinite deficiency witness is again a witness, with
the same epsilon and the usual (unsquared) infinite-place modulus. -/
@[expose]
def InfiniteDeficiencyWitness.smul {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : InfinitePlace K} (w : InfiniteDeficiencyWitness rho iota v)
    (c : K) (hc : c ≠ 0) : InfiniteDeficiencyWitness rho iota v where
  weight := w.weight
  form := fun tau j ↦ iota c • w.form tau j
  isForm := w.isForm.smul (iota c)
  period := w.period
  coeff := fun j ↦ PowerSeries.C c * w.coeff j
  expansion := w.expansion.smul c
  component := w.component
  epsilon := w.epsilon
  unbounded := w.unbounded.const_mul hc

section InfiniteSmul

variable {K : Type*} [Field K] {n : ℕ}
  {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ} {v : InfinitePlace K}
  (w : InfiniteDeficiencyWitness rho iota v) {c : K} (hc : c ≠ 0)

@[simp]
theorem InfiniteDeficiencyWitness.smul_weight : (w.smul c hc).weight = w.weight := rfl

@[simp]
theorem InfiniteDeficiencyWitness.smul_form :
    (w.smul c hc).form = fun tau j ↦ iota c • w.form tau j := rfl

@[simp]
theorem InfiniteDeficiencyWitness.smul_period : (w.smul c hc).period = w.period := rfl

@[simp]
theorem InfiniteDeficiencyWitness.smul_coeff :
    (w.smul c hc).coeff = fun j ↦ PowerSeries.C c * w.coeff j := rfl

@[simp]
theorem InfiniteDeficiencyWitness.smul_component : (w.smul c hc).component = w.component := rfl

@[simp]
theorem InfiniteDeficiencyWitness.smul_epsilon : (w.smul c hc).epsilon = w.epsilon := rfl

end InfiniteSmul

/-- Transport a finite deficiency witness to an extension field using an explicitly supplied
power normalization comparison between the two finite places.  Its exponent is automatically
positive by evaluating the comparison at zero. -/
@[expose]
def FiniteDeficiencyWitness.mapOfPowEq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ}
    {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : FinitePlace K} {w : FinitePlace L}
    (u : FiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
    (hcompat : iotaL.comp phi = iotaK) (e : ℕ)
    (hnorm : ∀ x, w (phi x) = (v x) ^ e) :
    FiniteDeficiencyWitness rho iotaL w where
  weight := u.weight
  form := u.form
  isForm := u.isForm
  period := u.period
  coeff := fun j ↦ (u.coeff j).map phi
  expansion := u.expansion.map phi hcompat
  component := u.component
  unbounded := u.unbounded.map_of_pow_eq phi hnorm

section MapOfPowEq

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}
  {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ}
  {iotaK : K →+* ℂ} {iotaL : L →+* ℂ} {v : FinitePlace K} {w : FinitePlace L}
  (u : FiniteDeficiencyWitness rho iotaK v) (phi : K →+* L)
  (hcompat : iotaL.comp phi = iotaK) (e : ℕ) (hnorm : ∀ x, w (phi x) = (v x) ^ e)

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_weight :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).weight = u.weight := rfl

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_form :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).form = u.form := rfl

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_period :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).period = u.period := rfl

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_coeff :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).coeff =
      fun j ↦ (u.coeff j).map phi := rfl

@[simp]
theorem FiniteDeficiencyWitness.mapOfPowEq_component :
    (u.mapOfPowEq (iotaL := iotaL) (w := w) phi hcompat e hnorm).component = u.component := rfl

end MapOfPowEq

/-- Finite deficiency is exactly the existence of an actual finite witness. -/
def IsFiniteDeficient {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ)
    (v : FinitePlace K) : Prop := Nonempty (FiniteDeficiencyWitness rho iota v)

/-- Infinite deficiency is exactly the existence of an actual infinite witness. -/
def IsInfiniteDeficient {K : Type*} [Field K] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (iota : K →+* ℂ)
    (v : InfinitePlace K) : Prop := Nonempty (InfiniteDeficiencyWitness rho iota v)

theorem isFiniteDeficient_iff {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : FinitePlace K} :
    IsFiniteDeficient rho iota v ↔ Nonempty (FiniteDeficiencyWitness rho iota v) := Iff.rfl

theorem isInfiniteDeficient_iff {K : Type*} [Field K] {n : ℕ}
    {rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ} {iota : K →+* ℂ}
    {v : InfinitePlace K} :
    IsInfiniteDeficient rho iota v ↔ Nonempty (InfiniteDeficiencyWitness rho iota v) := Iff.rfl

end TauCeti

end
