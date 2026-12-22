/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Subst.ReducedOrder
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
public import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IntegralParameter
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# The inseparable degree of a multiplier of a CM lattice

Let `(L, t, a₁)` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), and let
`ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field `K`, with closed unit ball
`𝒪 = Subring.unitClosedBall K`, a local ring. Write `y` and `x` for the Taylor series at `0` of
`L.translatedY t a₁` and `L.translatedX t`, read through `ι`, and `ord f` for the order modulo the
maximal ideal of `f ∈ 𝒪⟦y⟧` (`PowerSeries.substReducedOrder`); it is additive on products
(`PowerSeries.substReducedOrder_mul`).

The **inseparable degree** `o(α) = L.insepDegree t a₁ ι α` of `α ∈ ℂ` is `ord (y (α z))`: for a
multiplier `α` of the lattice, `y (α z)` lies in `𝒪⟦y⟧`, and `o(α)` is the order of the reduction of
the endomorphism `[α]` of the formal group of the curve, in the parameter `y`.

* `PeriodPair.IsCMLattice.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder`:
  `y (α z) ∈ 𝒪⟦y⟧` for a multiplier `α`.
* `PeriodPair.IsCMLattice.substReducedOrder_map_taylorSeries_translatedX`: `ord x = 2`.
* `PeriodPair.IsCMLattice.substReducedOrder_rescale`: `ord (f (α z)) = ord f · o(α)` for a
  multiplier `α`.
* `PeriodPair.IsCMLattice.insepDegree_mul`, `PeriodPair.IsCMLattice.insepDegree_pow`:
  `o(α β) = o(α) o(β)` and `o(α ^ n) = o(α) ^ n` for multipliers.
* `PeriodPair.IsCMLattice.insepDegree_eq_one`: `o(α) = 1` when `ι α` is a unit.

## Provenance

Adapted from `New.CMLattice.insepDegree`, `New.CMLattice.reducedOrder_translatedX`,
`New.CMLattice.reducedOrder_rescale`, `New.CMLattice.insepDegree_mul`,
`New.CMLattice.insepDegree_eq_one` and `New.CMLattice.insepDegree_pow` in
`src/Lib/CM/FormalGroup/InseparableDegree.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC). There they are stated over
`ℂ_[p]` for the integers of `ℚ(√-d)`; here over any ultrametric normed field, for all multipliers
of the lattice.
-/

public section

open PowerSeries TauCeti
open scoped Pointwise

namespace PeriodPair

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

variable (L t a₁) in
/-- The **inseparable degree** `o(α)`: the order modulo the maximal ideal of the closed unit ball
of `K` of the series `y (α z)` in the series `y`, where `y` is the Taylor series at `0` of
`L.translatedY t a₁` read through `ι`. -/
noncomputable def insepDegree (ι : ℂ →+* K) (α : ℂ) : ℕ∞ :=
  substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
    (((taylorSeries (L.translatedY t a₁) 0).map ι).rescale (ι α))

variable (L t a₁) in
/-- Unfolding lemma for `PeriodPair.insepDegree`. -/
theorem insepDegree_def (ι : ℂ →+* K) (α : ℂ) :
    L.insepDegree t a₁ ι α =
      substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (((taylorSeries (L.translatedY t a₁) 0).map ι).rescale (ι α)) :=
  (rfl)

omit [IsUltrametricDist K] in
/-- For a normalized pointed lattice, the Taylor series of `y`, read through `ι`, is nonzero: its
linear coefficient is `1`. -/
theorem IsNormalizedPointed.map_taylorSeries_translatedY_ne_zero (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) : (taylorSeries (L.translatedY t a₁) 0).map ι ≠ 0 := fun h0 ↦ by
  simpa [h0] using (h.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y

namespace IsCMLattice

/-- For a multiplier `α` of a CM lattice, the series `y (α z)`, read through `ι`, lies in `𝒪⟦y⟧`. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ}
    (hα : α ∈ L.lattice.leftOrder) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).rescale (ι α) ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  refine h.rescale_map_taylorSeries_translatedY_mem_substSubring h hd hsq ι fun _ hx ↦ ?_
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact Submodule.mem_leftOrder_iff.1 hα l hl

/-- **`x` has order two modulo the maximal ideal.** For a CM lattice, the Taylor series `x` of
`L.translatedX t`, read through `ι`, has order `2` modulo the maximal ideal in `𝒪⟦y⟧`. -/
theorem substReducedOrder_map_taylorSeries_translatedX (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) :
    substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
      ((taylorSeries (L.translatedX t) 0).map ι) = 2 := by
  have hP := h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι
  -- `x = X ^ 2 + ⋯`: the constant term vanishes, and `x' = 2 y + a₁ x` vanishes at `0`.
  have hx₁ : coeff 1 ((taylorSeries (L.translatedX t) 0).map ι) = 0 := by
    simpa [coeff_derivative, hP.constantCoeff_x, hP.constantCoeff_y] using
      congrArg (coeff 0) hP.derivative_x
  refine substReducedOrder_eq_of_coeff_eq_unit hP.constantCoeff_y hP.coeff_one_y
    (taylorSeries_translatedX_mem_substSubring_unitClosedBall hd hsq h ι)
    (nat_le_order _ 2 fun i hi ↦ ?_) (u := 1) (by rw [hP.coeff_two_x]; rfl)
  interval_cases i
  · rw [coeff_zero_eq_constantCoeff_apply, hP.constantCoeff_x]
  · exact hx₁

/-- For a multiplier `α` of a CM lattice and `f ∈ 𝒪⟦y⟧`, the order modulo the maximal ideal of
`f (α z)` is that of `f` times the inseparable degree `o(α)`. -/
theorem substReducedOrder_rescale (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ} (hα : α ∈ L.lattice.leftOrder) {f : K⟦X⟧}
    (hf : f ∈ substSubring (Subring.unitClosedBall K)
      ((taylorSeries (L.translatedY t a₁) 0).map ι)
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
        ι).constantCoeff_y) :
    substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (f.rescale (ι α)) =
      substReducedOrder (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        f * L.insepDegree t a₁ ι α :=
  PowerSeries.substReducedOrder_rescale _
    (h.isNormalizedPointed.map_taylorSeries_translatedY_ne_zero ι)
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder hd hsq ι hα) hf

/-- **The inseparable degree is multiplicative** on the multipliers of a CM lattice. -/
theorem insepDegree_mul (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {α β : ℂ} (hα : α ∈ L.lattice.leftOrder) (hβ : β ∈ L.lattice.leftOrder) :
    L.insepDegree t a₁ ι (α * β) = L.insepDegree t a₁ ι α * L.insepDegree t a₁ ι β := by
  rw [insepDegree_def L t a₁ ι (α * β), map_mul, ← rescale_rescale,
    h.substReducedOrder_rescale hd hsq ι hβ
      (h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder hd hsq ι hα),
    insepDegree_def L t a₁ ι α]

/-- **Units have inseparable degree one.** If `α` is a multiplier of a CM lattice and `ι α` has
norm one, then `o(α) = 1`. -/
theorem insepDegree_eq_one (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {α : ℂ} (hα : α ∈ L.lattice.leftOrder) (hunit : ‖ι α‖ = 1) :
    L.insepDegree t a₁ ι α = 1 := by
  have hP := h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι
  have hu : IsUnit (⟨ι α, Subring.mem_unitClosedBall.2 hunit.le⟩ : Subring.unitClosedBall K) :=
    isUnit_unitClosedBall_iff_norm_eq_one.2 hunit
  refine substReducedOrder_eq_of_coeff_eq_unit hP.constantCoeff_y hP.coeff_one_y
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder hd hsq ι hα)
    (one_le_order_iff_constCoeff_eq_zero.2 (by rw [constantCoeff_rescale, hP.constantCoeff_y]))
    (u := hu.unit) (by rw [coeff_rescale, pow_one, hP.coeff_one_y, mul_one]; rfl)

/-- The inseparable degree of a power of a multiplier of a CM lattice is the power of its
inseparable degree. -/
theorem insepDegree_pow (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {α : ℂ} (hα : α ∈ L.lattice.leftOrder) (n : ℕ) :
    L.insepDegree t a₁ ι (α ^ n) = L.insepDegree t a₁ ι α ^ n := by
  induction n with
  | zero => simpa using h.insepDegree_eq_one hd hsq ι (one_mem _) (by simp)
  | succ n ih => rw [pow_succ, h.insepDegree_mul hd hsq ι (pow_mem hα n) hα, ih, pow_succ]

end IsCMLattice

end PeriodPair
