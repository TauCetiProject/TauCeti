/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.VectorValued.Basic

/-!
# Native rational cuspidal expansions of vector-valued forms

`HasCuspidalExpansionOver iota F h a` says that each coordinate of `F` has the native
`UpperHalfPlane.qExpansion` of period `h` given by the power series `a j` read through the
embedding `iota`, with vanishing constant coefficient: rational cuspidality is expressed
through the native q-expansion, not as a predicate on an unrelated formal power series.
Coefficients are unique, a positive period change is `PowerSeries.expand`, and least-common-
multiple periods support addition and `K`-linear combinations.

`IsRationalCuspidalVectorForm` collects an actual vector-valued form together with one such
expansion, `rationalCuspidalFormSubmodule` is the resulting `K`-subspace, and
`coordinateCuspForm` bundles a coordinate as a genuine `CuspForm` on a finite-index subgroup
inside the kernel of the representation.  The three nonexistence lemmas at the end are the
boundaries used by the concrete examples.

## Main declarations

* `TauCeti.HasCuspidalExpansionOver`: the native rational cuspidal expansion condition, with
  `coefficients_unique`, `nat_mul`, `add`, `smul`, `map`, `add_lcm` and `smul_add_smul_lcm`.
* `TauCeti.IsRationalCuspidalVectorForm`, `TauCeti.isRationalCuspidalVectorForm_iff` and
  `TauCeti.rationalCuspidalFormSubmodule`: the predicate, its elimination API and the
  `K`-subspace it cuts out.
* `TauCeti.coordinateCuspForm`: a coordinate bundled as a `CuspForm` on a finite-index subgroup
  inside the kernel of the representation.
* `TauCeti.not_exists_hasCuspidalExpansionOver_of_coeff_zero_ne`,
  `TauCeti.not_exists_hasCuspidalExpansionOver_of_not_isBoundedAtImInfty` and
  `TauCeti.not_exists_hasCuspidalExpansionOver_of_coeff_notMem_range`: the three boundaries.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Filter Function Matrix ModularGroup NumberField Set Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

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
expansions, for the `K`-algebra structure on `ℂ` supplied by the caller.  The embedding used is
that algebra's own `algebraMap`, so the scalar action and the field of definition agree by
construction; a caller holding a bare embedding `iota` supplies `iota.toAlgebra`. -/
def rationalCuspidalFormSubmodule {K : Type*} [Field K] [Algebra K ℂ] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i) :
    Submodule K (ℍ → Fin n → ℂ) where
  carrier := {F | IsRationalCuspidalVectorForm rho (algebraMap K ℂ) k F}
  zero_mem' := ⟨isVectorValuedForm_zero rho k hneg hsemi,
    ⟨1, 0, hasCuspidalExpansionOver_zero (algebraMap K ℂ)⟩⟩
  add_mem' := by
    rintro F G ⟨hF, h, a, ha⟩ ⟨hG, g, b, hb⟩
    exact ⟨hF.add hG, Nat.lcm h g, _, ha.add_lcm hb⟩
  smul_mem' := by
    rintro c F ⟨hF, h, a, ha⟩
    have hsmul : c • F = fun tau j ↦ algebraMap K ℂ c • F tau j := by
      funext tau j
      simp [Pi.smul_apply, Algebra.smul_def]
    rw [hsmul]
    exact ⟨hF.smul (algebraMap K ℂ c), h, fun j ↦ PowerSeries.C c * a j, ha.smul c⟩

@[simp]
theorem mem_rationalCuspidalFormSubmodule_iff {K : Type*} [Field K] [Algebra K ℂ] {n : ℕ}
    (rho : SL(2, ℤ) →* Matrix (Fin n) (Fin n) ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i)
    (F : ℍ → Fin n → ℂ) :
    F ∈ (rationalCuspidalFormSubmodule rho k hneg hsemi : Submodule K (ℍ → Fin n → ℂ)) ↔
      IsRationalCuspidalVectorForm rho (algebraMap K ℂ) k F := Iff.rfl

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

end TauCeti

end
