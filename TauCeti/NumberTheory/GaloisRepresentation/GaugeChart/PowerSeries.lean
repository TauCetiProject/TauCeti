/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.Radical
import TauCeti.RingTheory.MvPowerSeries.Crossing
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Elimination
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Gauge charts in power series

The polynomial gauge charts of `TauCeti.NumberTheory.GaloisRepresentation.GaugeChart.Basic` are
models of the local rings at one embedding of the tame two-dimensional deformation rings of small
Hodge type of Breuil, Herzig, Hu, Morra and Schraen. These local rings are quotients of the power
series ring over `O` in the eight chart parameters, in which the two starred coordinates are their
residual values `u₀` and `d₀`, which are units, plus formal variables. This file passes the chart
to that power series ring, along `TauCeti.GaugeChart.toMvPowerSeries`, and computes it.

Over a complete local ring `O`, the first four chart equations eliminate the four solved
coordinates: they have the form `X (solved k) = q k` with `q k` a power series in the four other
parameters `u`, `d`, `x`, `y` whose constant coefficient is a multiple of `p`. So the quotient of
the eight-variable ring by the chart ideal is the quotient of the power series ring in the four
free parameters by the last equation `G₅`, and the same holds for the two component ideals and
their factors of `G₅`. In the four free parameters, and with `p = ϖ ^ n * v` for a prime `ϖ` and a
unit `v`, the two factors of `G₅` are, up to units,

* for `t^(2,1)`: the variable `x` and the crossing element `x * y - 2 p / ((a - 1) (a - 2))`;
* for `w t^(2,1)`: the crossing elements `x * y + p` and `x * y + κ p`, with `κ` the inverse of
  `TauCeti.GaugeChart.middleCoeff a`;
* for `t^(1,2)`: the variable `y` and the crossing element `x * y - 2 p / (a (a + 1))`.

Over a complete regular local ring `O`, for instance a complete discrete valuation ring, these are
non-associated prime elements that divide no nonzero constant, as soon as `2`, `a`, `a - 1`,
`a - 2` and `a + 1` are units of `O`. Hence the power series chart is reduced and torsion-free over
`O`, hence flat when `O` is a discrete valuation ring, and it has exactly two irreducible
components, the components of labelled Hodge–Tate weights `(2,1)` and `(3,0)`. This is the input
from the crossing lemma (BHHMS23, Lemma 3.3.1) to the component count of the deformation rings.

## Main definitions

* `TauCeti.GaugeChart.FreeParam`: the four chart parameters `u`, `d`, `x`, `y` not eliminated by
  the first four equations.
* `TauCeti.GaugeChart.toMvPowerSeries u₀ d₀`: the chart in the power series ring in the eight
  parameters, with starred coordinates `u₀ + X u` and `d₀ + X d`.
* `TauCeti.GaugeChart.toFreeMvPowerSeries u₀ d₀`: the same in the four free parameters, with the
  solved coordinates set to zero.
* `TauCeti.GaugeChart.seriesIdeal`, `TauCeti.GaugeChart.seriesComponentIdeal21`,
  `TauCeti.GaugeChart.seriesComponentIdeal30`: the chart ideal and its two component ideals in the
  power series ring.

## Main results

* `TauCeti.GaugeChart.map_seriesIdeal`, `TauCeti.GaugeChart.map_seriesComponentIdeal21`,
  `TauCeti.GaugeChart.map_seriesComponentIdeal30`: a local homomorphism `f` of coefficient rings
  carries the power series chart ideal and its component ideals to those over the target, with the
  images under `f` of the constants and the residual values.
* `TauCeti.GaugeChart.exists_seriesIdeal_eq_comap`: over a complete local ring with `p` in the
  maximal ideal, a retraction onto the power series ring in the free parameters identifies the
  chart ideal and the component ideals with the preimages of the ideals of `G₅` and its factors,
  so that the quotients by them are quotients of the four-variable power series ring
  (`TauCeti.GaugeChart.nonempty_algEquiv_quotient_seriesIdeal`).
* `TauCeti.GaugeChart.prime_toFreeMvPowerSeries_factor21`,
  `TauCeti.GaugeChart.prime_toFreeMvPowerSeries_factor30`: in the four free parameters, the two
  factors of `G₅` are prime, and they divide no nonzero constant
  (`TauCeti.GaugeChart.not_toFreeMvPowerSeries_factor21_dvd_C`,
  `TauCeti.GaugeChart.not_toFreeMvPowerSeries_factor30_dvd_C`) and are not associated
  (`TauCeti.GaugeChart.not_associated_toFreeMvPowerSeries_factor21_factor30`).
* `TauCeti.GaugeChart.isPrime_seriesComponentIdeal21`,
  `TauCeti.GaugeChart.isPrime_seriesComponentIdeal30`: the component ideals are prime.
* `TauCeti.GaugeChart.minimalPrimes_seriesIdeal`: they are the minimal primes over the chart ideal,
  and they are distinct (`TauCeti.GaugeChart.seriesComponentIdeal21_ne_seriesComponentIdeal30`).
* `TauCeti.GaugeChart.isRadical_seriesIdeal`,
  `TauCeti.GaugeChart.seriesComponentIdeal21_inf_seriesComponentIdeal30`: the chart ideal is
  radical, the intersection of its two components.
* `TauCeti.GaugeChart.isTorsionFree_quotient_seriesIdeal`: the chart is torsion-free over `O`.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7, Lemma 3.3.1
  and §4.2 (proof of Proposition 4.2.1, pp. 28–33).
-/

public section

open IsLocalRing MvPowerSeries

namespace TauCeti.GaugeChart

/-- The four parameters of a gauge chart that its first four equations do not eliminate: the two
starred coordinates and the two ratios. -/
inductive FreeParam
  /-- The first starred coordinate. -/
  | u
  /-- The second starred coordinate. -/
  | d
  /-- The first ratio parameter. -/
  | x
  /-- The second ratio parameter. -/
  | y
  deriving DecidableEq, Fintype

namespace FreeParam

/-- A free parameter as a parameter of the chart. -/
def toParam : FreeParam → Param
  | u => .u
  | d => .d
  | x => .x
  | y => .y

@[simp] theorem toParam_u : toParam u = .u := (rfl)

@[simp] theorem toParam_d : toParam d = .d := (rfl)

@[simp] theorem toParam_x : toParam x = .x := (rfl)

@[simp] theorem toParam_y : toParam y = .y := (rfl)

/-- Distinct free parameters are distinct parameters of the chart. -/
theorem toParam_injective : Function.Injective toParam := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

end FreeParam

variable {O : Type*} [CommRing O]

/-- The gauge chart in the power series ring `O⟦Param⟧`: the starred coordinates are the residual
values `u₀` and `d₀` plus the formal variables `X u` and `X d`, and every other parameter is its
formal variable. -/
noncomputable def toMvPowerSeries (u₀ d₀ : O) : MvPolynomial Param O →ₐ[O] MvPowerSeries Param O :=
  MvPolynomial.aeval fun
    | .solved k => X (.solved k)
    | .u => C u₀ + X .u
    | .d => C d₀ + X .d
    | .x => X .x
    | .y => X .y

/-- The gauge chart in the power series ring in the four free parameters: the starred coordinates
are `u₀ + X u` and `d₀ + X d`, the ratios are `X x` and `X y`, and the solved coordinates are set
to zero. On a polynomial in the free parameters only, followed by renaming the variables, this is
`TauCeti.GaugeChart.toMvPowerSeries`. -/
noncomputable def toFreeMvPowerSeries (u₀ d₀ : O) :
    MvPolynomial Param O →ₐ[O] MvPowerSeries FreeParam O :=
  MvPolynomial.aeval fun
    | .solved _ => 0
    | .u => C u₀ + X .u
    | .d => C d₀ + X .d
    | .x => X .x
    | .y => X .y

section Eval

variable (u₀ d₀ : O)

@[simp] theorem toMvPowerSeries_X_solved (k : Fin 4) :
    toMvPowerSeries u₀ d₀ (MvPolynomial.X (.solved k)) = X (.solved k) :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toMvPowerSeries_X_u : toMvPowerSeries u₀ d₀ (MvPolynomial.X .u) = C u₀ + X .u :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toMvPowerSeries_X_d : toMvPowerSeries u₀ d₀ (MvPolynomial.X .d) = C d₀ + X .d :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toMvPowerSeries_X_x : toMvPowerSeries u₀ d₀ (MvPolynomial.X .x) = X .x :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toMvPowerSeries_X_y : toMvPowerSeries u₀ d₀ (MvPolynomial.X .y) = X .y :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toFreeMvPowerSeries_X_solved (k : Fin 4) :
    toFreeMvPowerSeries u₀ d₀ (MvPolynomial.X (.solved k)) = 0 :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toFreeMvPowerSeries_X_u :
    toFreeMvPowerSeries u₀ d₀ (MvPolynomial.X .u) = C u₀ + X .u :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toFreeMvPowerSeries_X_d :
    toFreeMvPowerSeries u₀ d₀ (MvPolynomial.X .d) = C d₀ + X .d :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toFreeMvPowerSeries_X_x : toFreeMvPowerSeries u₀ d₀ (MvPolynomial.X .x) = X .x :=
  MvPolynomial.aeval_X _ _

@[simp] theorem toFreeMvPowerSeries_X_y : toFreeMvPowerSeries u₀ d₀ (MvPolynomial.X .y) = X .y :=
  MvPolynomial.aeval_X _ _

/-- On polynomials in the free parameters, `TauCeti.GaugeChart.toMvPowerSeries` is
`TauCeti.GaugeChart.toFreeMvPowerSeries` followed by renaming the variables. -/
theorem toMvPowerSeries_rename (g : MvPolynomial FreeParam O) :
    toMvPowerSeries u₀ d₀ (MvPolynomial.rename FreeParam.toParam g) =
      rename FreeParam.toParam
        (toFreeMvPowerSeries u₀ d₀ (MvPolynomial.rename FreeParam.toParam g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [algebraMap_apply]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => cases i <;> simp [hf]

end Eval

/-- The ideal of the gauge chart of shape `w` in the power series ring `O⟦Param⟧`, generated by the
images of the five chart equations under `TauCeti.GaugeChart.toMvPowerSeries u₀ d₀`. -/
noncomputable def seriesIdeal (w : Shape) (a p u₀ d₀ : O) : Ideal (MvPowerSeries Param O) :=
  (ideal w a p).map (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O)

/-- The component of labelled Hodge–Tate weight `(2,1)` of the power series chart. -/
noncomputable def seriesComponentIdeal21 (w : Shape) (a p u₀ d₀ : O) :
    Ideal (MvPowerSeries Param O) :=
  (componentIdeal21 w a p).map
    (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O)

/-- The component of labelled Hodge–Tate weight `(3,0)` of the power series chart. -/
noncomputable def seriesComponentIdeal30 (w : Shape) (a p u₀ d₀ : O) :
    Ideal (MvPowerSeries Param O) :=
  (componentIdeal30 w a p).map
    (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O)

section Ideals

variable (w : Shape) (a p u₀ d₀ : O)

theorem seriesIdeal_def :
    seriesIdeal w a p u₀ d₀ =
      (ideal w a p).map (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O) :=
  (rfl)

theorem seriesComponentIdeal21_def :
    seriesComponentIdeal21 w a p u₀ d₀ =
      (componentIdeal21 w a p).map
        (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O) :=
  (rfl)

theorem seriesComponentIdeal30_def :
    seriesComponentIdeal30 w a p u₀ d₀ =
      (componentIdeal30 w a p).map
        (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O) :=
  (rfl)

/-- The power series chart ideal is generated by the images of the chart equations. -/
theorem seriesIdeal_eq_span :
    seriesIdeal w a p u₀ d₀ =
      Ideal.span (Set.range fun k ↦ toMvPowerSeries u₀ d₀ (equations w a p k)) := by
  rw [seriesIdeal_def, ideal_def, Ideal.map_span, ← Set.range_comp, AlgHom.coe_toRingHom,
    Function.comp_def]

/-- The `(2,1)` component is the chart ideal plus the image of the factor `factor21`. -/
theorem seriesComponentIdeal21_eq_sup :
    seriesComponentIdeal21 w a p u₀ d₀ =
      seriesIdeal w a p u₀ d₀ ⊔ Ideal.span {toMvPowerSeries u₀ d₀ (factor21 w a p)} := by
  rw [seriesComponentIdeal21_def, componentIdeal21_def, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, seriesIdeal_def, AlgHom.coe_toRingHom]

/-- The `(3,0)` component is the chart ideal plus the image of the factor `factor30`. -/
theorem seriesComponentIdeal30_eq_sup :
    seriesComponentIdeal30 w a p u₀ d₀ =
      seriesIdeal w a p u₀ d₀ ⊔ Ideal.span {toMvPowerSeries u₀ d₀ (factor30 w a p)} := by
  rw [seriesComponentIdeal30_def, componentIdeal30_def, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, seriesIdeal_def, AlgHom.coe_toRingHom]

/-- The power series chart ideal lies in its `(2,1)` component. -/
theorem seriesIdeal_le_seriesComponentIdeal21 :
    seriesIdeal w a p u₀ d₀ ≤ seriesComponentIdeal21 w a p u₀ d₀ :=
  Ideal.map_mono (ideal_le_componentIdeal21 w a p)

/-- The power series chart ideal lies in its `(3,0)` component. -/
theorem seriesIdeal_le_seriesComponentIdeal30 :
    seriesIdeal w a p u₀ d₀ ≤ seriesComponentIdeal30 w a p u₀ d₀ :=
  Ideal.map_mono (ideal_le_componentIdeal30 w a p)

end Ideals

/-! ### Change of coefficients -/

section Map

variable {O' : Type*} [CommRing O'] (f : O →+* O')

/-- Mapping the coefficients of the power series chart along `f` is the power series chart of the
mapped polynomial, with the mapped residual values. -/
@[simp] theorem map_toMvPowerSeries (u₀ d₀ : O) (g : MvPolynomial Param O) :
    MvPowerSeries.map f (toMvPowerSeries u₀ d₀ g) =
      toMvPowerSeries (f u₀) (f d₀) (MvPolynomial.map f g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [algebraMap_apply]
  | add g h hg hh => simp only [map_add, hg, hh]
  | mul_X g i hg => cases i <;> simp [hg]

/-- The images of an ideal under the two coefficient changes `MvPolynomial.map f` and
`MvPowerSeries.map f` generate the same ideal. -/
private theorem map_seriesIdeal_aux (u₀ d₀ : O) (I : Ideal (MvPolynomial Param O)) :
    Ideal.map (MvPowerSeries.map f)
        (I.map (toMvPowerSeries u₀ d₀ : MvPolynomial Param O →+* MvPowerSeries Param O)) =
      (Ideal.map (MvPolynomial.map f) I).map
        (toMvPowerSeries (f u₀) (f d₀) : MvPolynomial Param O' →+* MvPowerSeries Param O') := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun g ↦ map_toMvPowerSeries f u₀ d₀ g

variable [IsLocalHom f] (w : Shape) (a p u₀ d₀ : O)

/-- Along a local homomorphism `f`, the power series chart ideal extends to the power series chart
ideal with constant `f a`, `p` replaced by `f p`, and the residual values `f u₀` and `f d₀`. -/
@[simp]
theorem map_seriesIdeal :
    Ideal.map (MvPowerSeries.map f) (seriesIdeal w a p u₀ d₀) =
      seriesIdeal w (f a) (f p) (f u₀) (f d₀) := by
  rw [seriesIdeal_def, map_seriesIdeal_aux, map_ideal, seriesIdeal_def]

/-- Along a local homomorphism `f`, the `(2,1)` component ideal of the power series chart extends
to the one with constants `f a`, `f p` and residual values `f u₀`, `f d₀`. -/
@[simp]
theorem map_seriesComponentIdeal21 :
    Ideal.map (MvPowerSeries.map f) (seriesComponentIdeal21 w a p u₀ d₀) =
      seriesComponentIdeal21 w (f a) (f p) (f u₀) (f d₀) := by
  rw [seriesComponentIdeal21_def, map_seriesIdeal_aux, map_componentIdeal21,
    seriesComponentIdeal21_def]

/-- Along a local homomorphism `f`, the `(3,0)` component ideal of the power series chart extends
to the one with constants `f a`, `f p` and residual values `f u₀`, `f d₀`. -/
@[simp]
theorem map_seriesComponentIdeal30 :
    Ideal.map (MvPowerSeries.map f) (seriesComponentIdeal30 w a p u₀ d₀) =
      seriesComponentIdeal30 w (f a) (f p) (f u₀) (f d₀) := by
  rw [seriesComponentIdeal30_def, map_seriesIdeal_aux, map_componentIdeal30,
    seriesComponentIdeal30_def]

end Map

/-! ### Elimination of the solved coordinates -/

section Elimination

variable (w : Shape) (a p u₀ d₀ : O)

/-- The value of the solved coordinate `solved k` on the chart, a power series in the free
parameters. -/
noncomputable def solvedValue (k : Fin 4) : MvPowerSeries FreeParam O :=
  -toFreeMvPowerSeries u₀ d₀ (equations w a p k.castSucc)

theorem solvedValue_def (k : Fin 4) :
    solvedValue w a p u₀ d₀ k = -toFreeMvPowerSeries u₀ d₀ (equations w a p k.castSucc) :=
  (rfl)

/-- The first four chart equations solve the coordinates `solved k` in terms of the free
parameters. -/
theorem toMvPowerSeries_equations_castSucc (k : Fin 4) :
    toMvPowerSeries u₀ d₀ (equations w a p k.castSucc) =
      X (.solved k) - rename FreeParam.toParam (solvedValue w a p u₀ d₀ k) := by
  cases w <;> fin_cases k <;> simp [solvedValue_def, equations_t21, equations_wt21, equations_t12]

/-- The factor `factor21` involves only the free parameters. -/
theorem toMvPowerSeries_factor21 :
    toMvPowerSeries u₀ d₀ (factor21 w a p) =
      rename FreeParam.toParam (toFreeMvPowerSeries u₀ d₀ (factor21 w a p)) := by
  cases w <;> simp

/-- The factor `factor30` involves only the free parameters. -/
theorem toMvPowerSeries_factor30 :
    toMvPowerSeries u₀ d₀ (factor30 w a p) =
      rename FreeParam.toParam (toFreeMvPowerSeries u₀ d₀ (factor30 w a p)) := by
  cases w <;> simp

/-- When `p` lies in the maximal ideal, so does the constant coefficient of each solved value. -/
theorem constantCoeff_solvedValue_mem [IsLocalRing O] (hp : p ∈ maximalIdeal O)
    (k : Fin 4) : constantCoeff (solvedValue w a p u₀ d₀ k) ∈ maximalIdeal O := by
  have hmem (c : O) : c * p ∈ maximalIdeal O := Ideal.mul_mem_left _ _ hp
  cases w <;> fin_cases k <;>
    simp [solvedValue_def, equations_t21, equations_wt21, equations_t12, algebraMap_apply,
      -mem_maximalIdeal, ← mul_assoc, hmem]

/-- The retraction of `O⟦Param⟧` onto the four free parameters sending each solved coordinate to
its value: its differences `X i - φ (X i)` generate the ideal of the first four chart equations. -/
private theorem exists_retraction [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : p ∈ maximalIdeal O) :
    ∃ φ : MvPowerSeries Param O →ₐ[O] MvPowerSeries FreeParam O,
      Function.LeftInverse φ (rename FreeParam.toParam) ∧
      Ideal.span (Set.range fun i ↦ X i - rename FreeParam.toParam (φ (X i))) =
        Ideal.span (Set.range fun k : Fin 4 ↦
          toMvPowerSeries u₀ d₀ (equations w a p k.castSucc)) := by
  -- The solved coordinates go to their values, the free parameters to themselves.
  let q : Param → MvPowerSeries FreeParam O
    | .solved k => solvedValue w a p u₀ d₀ k
    | .u => X .u
    | .d => X .d
    | .x => X .x
    | .y => X .y
  have hq (i : Param) : constantCoeff (q i) ∈ maximalIdeal O := by
    cases i with
    | solved k => exact constantCoeff_solvedValue_mem w a p u₀ d₀ hp k
    | _ => simp [q]
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isAdicComplete (O := O)
    (I := maximalIdeal (MvPowerSeries FreeParam O)) fun i ↦ mem_maximalIdeal_iff.2 (hq i)
  have hleft : Function.LeftInverse φ (rename FreeParam.toParam) := by
    have : φ.comp (rename FreeParam.toParam) = AlgHom.id O _ :=
      algHom_ext_of_mem (J := maximalIdeal (MvPowerSeries FreeParam O))
        (fun t ↦ by cases t <;> simp [hφ, q])
        (fun t ↦ mem_maximalIdeal_iff.2 (by cases t <;> simp [hφ, q]))
    exact fun f ↦ congrArg (· f) this
  refine ⟨φ, hleft, ?_⟩
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun k ↦ Ideal.subset_span
      ⟨.solved k, by simp [hφ, q, toMvPowerSeries_equations_castSucc]⟩))
  cases i with
  | solved k =>
    exact Ideal.subset_span ⟨k, by simp [hφ, q, toMvPowerSeries_equations_castSucc]⟩
  | _ => simp [hφ, q]

/-- **Elimination of the solved coordinates.** Let `O` be a Noetherian local ring, complete for
its maximal ideal, and let `p` lie in the maximal ideal. There is an `O`-algebra retraction `φ`
of `O⟦Param⟧` onto the power series ring in the four free parameters, a left inverse of renaming
the variables, under which the power series chart ideal and its two component ideals are the
preimages of the ideals generated by the four-variable forms of `G₅`, of `factor21` and of
`factor30`. In particular the quotients by these ideals are the quotients of the four-variable
power series ring by single elements
(`TauCeti.GaugeChart.nonempty_algEquiv_quotient_seriesIdeal`). -/
theorem exists_seriesIdeal_eq_comap [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : p ∈ maximalIdeal O) :
    ∃ φ : MvPowerSeries Param O →ₐ[O] MvPowerSeries FreeParam O,
      Function.LeftInverse φ (rename FreeParam.toParam) ∧
      seriesIdeal w a p u₀ d₀ =
        (Ideal.span {toFreeMvPowerSeries u₀ d₀ (equations w a p 4)}).comap φ ∧
      seriesComponentIdeal21 w a p u₀ d₀ =
        (Ideal.span {toFreeMvPowerSeries u₀ d₀ (factor21 w a p)}).comap φ ∧
      seriesComponentIdeal30 w a p u₀ d₀ =
        (Ideal.span {toFreeMvPowerSeries u₀ d₀ (factor30 w a p)}).comap φ := by
  obtain ⟨φ, hleft, hJ⟩ := exists_retraction w a p u₀ d₀ hp
  set J :=
    Ideal.span (Set.range fun k : Fin 4 ↦ toMvPowerSeries u₀ d₀ (equations w a p k.castSucc))
  have hcomap (g : MvPolynomial Param O)
      (hg : toMvPowerSeries u₀ d₀ g = rename FreeParam.toParam (toFreeMvPowerSeries u₀ d₀ g)) :
      (Ideal.span {toFreeMvPowerSeries u₀ d₀ g}).comap φ =
        J ⊔ Ideal.span {toMvPowerSeries u₀ d₀ g} := by
    rw [comap_eq_span_X_sub_sup_map φ _ hleft, hJ, Ideal.map_span, Set.image_singleton,
      AlgHom.coe_toRingHom, hg]
  have h21 := toMvPowerSeries_factor21 w a p u₀ d₀
  have h30 := toMvPowerSeries_factor30 w a p u₀ d₀
  have h4 : toMvPowerSeries u₀ d₀ (equations w a p 4) =
      rename FreeParam.toParam (toFreeMvPowerSeries u₀ d₀ (equations w a p 4)) := by
    rw [equations_four, map_mul, map_mul, map_mul, h21, h30]
  -- The ideal of `G₅` lies in the ideal of each of its factors.
  have hle (g : MvPolynomial Param O) (hg : g ∣ equations w a p 4) :
      Ideal.span {toMvPowerSeries u₀ d₀ (equations w a p 4)} ≤
        Ideal.span {toMvPowerSeries u₀ d₀ g} :=
    Ideal.span_singleton_le_span_singleton.2 (map_dvd _ hg)
  have hseries :
      seriesIdeal w a p u₀ d₀ = J ⊔ Ideal.span {toMvPowerSeries u₀ d₀ (equations w a p 4)} := by
    rw [seriesIdeal_eq_span, ← Fin.snoc_init_self fun k ↦ toMvPowerSeries u₀ d₀ (equations w a p k),
      Fin.range_snoc, Ideal.span_insert, sup_comm, Fin.init_def]
    -- The first summand is `J` by definition, and `Fin.last 4` is the numeral `4`.
    rfl
  refine ⟨φ, hleft, by rw [hcomap _ h4, hseries], ?_, ?_⟩
  · rw [hcomap _ h21, seriesComponentIdeal21_eq_sup, hseries, sup_assoc,
      sup_eq_right.2 (hle _ (equations_four w a p ▸ dvd_mul_right _ _))]
  · rw [hcomap _ h30, seriesComponentIdeal30_eq_sup, hseries, sup_assoc,
      sup_eq_right.2 (hle _ (equations_four w a p ▸ dvd_mul_left _ _))]

/-- **The chart in the four free parameters.** Let `O` be a Noetherian local ring, complete for
its maximal ideal, and let `p` lie in the maximal ideal. The quotients of `O⟦Param⟧` by the power
series chart ideal and by its two component ideals are isomorphic, as `O`-algebras, to the
quotients of the power series ring in the four free parameters by the four-variable forms of
`G₅`, of `factor21` and of `factor30`. -/
theorem nonempty_algEquiv_quotient_seriesIdeal [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : p ∈ maximalIdeal O) :
    Nonempty ((MvPowerSeries Param O ⧸ seriesIdeal w a p u₀ d₀) ≃ₐ[O]
        MvPowerSeries FreeParam O ⧸ Ideal.span {toFreeMvPowerSeries u₀ d₀ (equations w a p 4)}) ∧
      Nonempty ((MvPowerSeries Param O ⧸ seriesComponentIdeal21 w a p u₀ d₀) ≃ₐ[O]
        MvPowerSeries FreeParam O ⧸ Ideal.span {toFreeMvPowerSeries u₀ d₀ (factor21 w a p)}) ∧
      Nonempty ((MvPowerSeries Param O ⧸ seriesComponentIdeal30 w a p u₀ d₀) ≃ₐ[O]
        MvPowerSeries FreeParam O ⧸ Ideal.span {toFreeMvPowerSeries u₀ d₀ (factor30 w a p)}) := by
  obtain ⟨φ, hφ, h, h21, h30⟩ := exists_seriesIdeal_eq_comap w a p u₀ d₀ hp
  -- As `φ` is surjective, the quotient by the preimage of `𝔞` is the quotient by `𝔞`.
  have key (𝔞 : Ideal (MvPowerSeries FreeParam O)) :
      Nonempty ((MvPowerSeries Param O ⧸ Ideal.comap (R := MvPowerSeries Param O) φ 𝔞) ≃ₐ[O]
        MvPowerSeries FreeParam O ⧸ 𝔞) := by
    have hs : Function.Surjective ((Ideal.Quotient.mkₐ O 𝔞).comp φ) :=
      (Ideal.Quotient.mkₐ_surjective O 𝔞).comp hφ.surjective
    refine ⟨(Ideal.quotientEquivAlgOfEq O ?_).trans (Ideal.quotientKerAlgEquivOfSurjective hs)⟩
    ext f
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [h, h21, h30]
  exact ⟨key _, key _, key _⟩

end Elimination

/-! ### The two components -/

section Components

variable {w : Shape} {a p u₀ d₀ ϖ v : O} {n : ℕ}

/-- With `p = ϖ ^ n * v`, the element `C c * (x * y) + C (e * p)` of the four-variable ring is a
unit multiple of a crossing element when `c` is a unit. -/
private theorem associated_crossing {c : O} (hc : IsUnit c) (e : O) :
    Associated (X FreeParam.x * X .y + C (ϖ ^ n) * C (↑hc.unit⁻¹ * e * v))
      (C c * (X .x * X .y) + C (e * (ϖ ^ n * v)) : MvPowerSeries FreeParam O) := by
  refine ⟨(hc.map C).unit, ?_⟩
  rw [IsUnit.unit_spec, add_mul, mul_comm (X _ * X _), mul_assoc, ← map_mul, ← map_mul]
  congr 2
  linear_combination (ϖ ^ n * e * v) * hc.val_inv_mul

/-- A crossing element in the free ratio parameters is prime. -/
private theorem prime_crossing [IsRegularLocalRing O] (hϖ : Prime ϖ) (hn : 0 < n) {U : O}
    (hU : IsUnit U) :
    Prime (X FreeParam.x * X .y + C (ϖ ^ n) * C U : MvPowerSeries FreeParam O) :=
  prime_X_mul_X_add_C_pow_mul hϖ (by decide) hn (hU.map C)

/-- In the four free parameters, the factor `factor21` of the shape `w t^(2,1)` is `x * y + p`. -/
private theorem toFreeMvPowerSeries_factor21_wt21 :
    toFreeMvPowerSeries u₀ d₀ (factor21 .wt21 a p) = X .x * X .y + C p := by
  simp [algebraMap_apply]

/-- In the four free parameters, the factor `factor30` is `C c * (x * y) + C (e * p)` with units
`c` and `e`. -/
private theorem exists_toFreeMvPowerSeries_factor30_eq (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) (w : Shape) :
    ∃ c e : O, ∃ hc : IsUnit c, IsUnit e ∧
      toFreeMvPowerSeries u₀ d₀ (factor30 w a p) = C c * (X .x * X .y) + C (e * p) := by
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ :
      ((IsUnit a ∧ IsUnit (a - 1)) ∧ IsUnit (a - 2)) ∧ IsUnit (a + 1) := by
    simpa only [IsUnit.mul_iff] using ha
  cases w with
  | t21 => exact ⟨_, -2, h₁.mul h₂, h2.neg, by simp [algebraMap_apply, sub_eq_add_neg]⟩
  | wt21 => exact ⟨middleCoeff a, 1, isUnit_middleCoeff ha, isUnit_one, by simp [algebraMap_apply]⟩
  | t12 => exact ⟨_, -2, h₀.mul h₃, h2.neg, by simp [algebraMap_apply, sub_eq_add_neg]⟩

/-- `p = ϖ ^ n * v` lies in the maximal ideal when `ϖ` is prime and `n > 0`. -/
private theorem mem_maximalIdeal_of_eq [IsLocalRing O] (hϖ : Prime ϖ) (hn : 0 < n)
    (hp : p = ϖ ^ n * v) : p ∈ maximalIdeal O :=
  hp ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ((mem_maximalIdeal _).2 hϖ.not_isUnit) n hn)

section Factors

variable [IsRegularLocalRing O] (hϖ : Prime ϖ) (hn : 0 < n) (hv : IsUnit v) (hp : p = ϖ ^ n * v)
include hϖ hn hv hp

/-- In the four free parameters, the factor `factor21` is prime. -/
theorem prime_toFreeMvPowerSeries_factor21 (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀) :
    Prime (toFreeMvPowerSeries u₀ d₀ (factor21 w a p)) := by
  cases w with
  | t21 =>
    simp only [factor21_t21, map_mul, toFreeMvPowerSeries_X_u, toFreeMvPowerSeries_X_x]
    exact (associated_unit_mul_right _ _ (isUnit_C_add_X_iff.2 hu₀)).prime (prime_X _)
  | wt21 =>
    rw [toFreeMvPowerSeries_factor21_wt21, hp, map_mul]
    exact prime_crossing hϖ hn hv
  | t12 =>
    simp only [factor21_t12, map_mul, toFreeMvPowerSeries_X_d, toFreeMvPowerSeries_X_y]
    exact (associated_unit_mul_right _ _ (isUnit_C_add_X_iff.2 hd₀)).prime (prime_X _)

/-- In the four free parameters, the factor `factor21` divides no nonzero constant. -/
theorem not_toFreeMvPowerSeries_factor21_dvd_C {c : O} (hc : c ≠ 0) :
    ¬toFreeMvPowerSeries u₀ d₀ (factor21 w a p) ∣ C c := by
  cases w with
  | t21 =>
    simp only [factor21_t21, map_mul, toFreeMvPowerSeries_X_u, toFreeMvPowerSeries_X_x]
    exact fun h ↦ hc (X_dvd_C_iff.1 ((dvd_mul_left _ _).trans h))
  | wt21 =>
    rw [toFreeMvPowerSeries_factor21_wt21, hp, map_mul]
    exact not_X_mul_X_add_C_pow_mul_dvd_C hϖ (by decide : FreeParam.x ≠ .y) hn (hv.map C) hc
  | t12 =>
    simp only [factor21_t12, map_mul, toFreeMvPowerSeries_X_d, toFreeMvPowerSeries_X_y]
    exact fun h ↦ hc (X_dvd_C_iff.1 ((dvd_mul_left _ _).trans h))

/-- In the four free parameters, the factor `factor30` is prime. -/
theorem prime_toFreeMvPowerSeries_factor30 (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    Prime (toFreeMvPowerSeries u₀ d₀ (factor30 w a p)) := by
  obtain ⟨c, e, hc, he, heq⟩ := exists_toFreeMvPowerSeries_factor30_eq (u₀ := u₀) (d₀ := d₀)
    (p := p) h2 ha w
  rw [heq, hp]
  exact (associated_crossing (n := n) hc e (ϖ := ϖ) (v := v)).prime
    (prime_crossing hϖ hn (((Units.isUnit _).mul he).mul hv))

/-- In the four free parameters, the factor `factor30` divides no nonzero constant. -/
theorem not_toFreeMvPowerSeries_factor30_dvd_C (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) {c : O} (hc : c ≠ 0) :
    ¬toFreeMvPowerSeries u₀ d₀ (factor30 w a p) ∣ C c := by
  obtain ⟨c', e, hc', he, heq⟩ := exists_toFreeMvPowerSeries_factor30_eq (u₀ := u₀) (d₀ := d₀)
    (p := p) h2 ha w
  rw [heq, hp]
  exact fun h ↦ not_X_mul_X_add_C_pow_mul_dvd_C hϖ (by decide : FreeParam.x ≠ .y) hn
    ((((Units.isUnit _).mul he).mul hv).map C) hc
    ((associated_crossing (n := n) hc' e (ϖ := ϖ) (v := v)).dvd_iff_dvd_left.2 h)

/-- In the four free parameters, the two factors of `G₅` are not associated. -/
theorem not_associated_toFreeMvPowerSeries_factor21_factor30 (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    ¬Associated (toFreeMvPowerSeries u₀ d₀ (factor21 w a p))
      (toFreeMvPowerSeries u₀ d₀ (factor30 w a p)) := by
  cases w with
  | t21 =>
    -- A unit multiple of `x` against a unit multiple of a crossing element in `x` and `y`.
    obtain ⟨c, e, hc, he, heq⟩ := exists_toFreeMvPowerSeries_factor30_eq (u₀ := u₀) (d₀ := d₀)
      (p := p) h2 ha .t21
    simp only [factor21_t21, map_mul, toFreeMvPowerSeries_X_u, toFreeMvPowerSeries_X_x]
    rw [heq, hp]
    exact not_associated_mul_X_of_associated_X_mul_X_add_C_pow_mul hϖ.ne_zero
      ((((Units.isUnit _).mul he).mul hv).map C)
      (associated_crossing (n := n) hc e (ϖ := ϖ) (v := v))
  | t12 =>
    -- A unit multiple of `y` against a unit multiple of a crossing element in `y` and `x`.
    obtain ⟨c, e, hc, he, heq⟩ := exists_toFreeMvPowerSeries_factor30_eq (u₀ := u₀) (d₀ := d₀)
      (p := p) h2 ha .t12
    simp only [factor21_t12, map_mul, toFreeMvPowerSeries_X_d, toFreeMvPowerSeries_X_y]
    rw [heq, hp]
    refine not_associated_mul_X_of_associated_X_mul_X_add_C_pow_mul (d := n) (j := .x)
      hϖ.ne_zero ((((Units.isUnit hc.unit⁻¹).mul he).mul hv).map C) ?_
    rw [mul_comm (X FreeParam.y)]
    exact associated_crossing hc e
  | wt21 =>
    -- The two crossing elements have coefficients `v` and `c⁻¹ v` with `c = middleCoeff a`,
    -- whose difference is a unit since `1 - c` is.
    have hc := isUnit_middleCoeff ha
    have h30 : toFreeMvPowerSeries u₀ d₀ (factor30 .wt21 a p) =
        C (middleCoeff a) * (X .x * X .y) + C (1 * (ϖ ^ n * v)) := by
      simp [hp, algebraMap_apply]
    rw [toFreeMvPowerSeries_factor21_wt21, h30, hp, map_mul]
    refine fun h ↦ span_X_mul_X_add_C_pow_mul_ne_span_of_residue_ne hϖ FreeParam.x .y hn ?_
      (Ideal.span_singleton_eq_span_singleton.2
        (h.trans (associated_crossing (n := n) hc 1 (ϖ := ϖ) (v := v)).symm))
    rw [ne_eq, ← sub_eq_zero, ← map_sub, ← ne_eq, residue_ne_zero_iff_isUnit, ← map_sub]
    refine IsUnit.map C ?_
    have : v - ↑hc.unit⁻¹ * 1 * v = -(↑hc.unit⁻¹ * v * (1 - middleCoeff a)) := by
      linear_combination (-v) * hc.val_inv_mul
    rw [this]
    exact (((Units.isUnit _).mul hv).mul (isUnit_one_sub_middleCoeff a h2)).neg

end Factors

/-! ### Primality, reducedness and torsion-freeness of the power series chart -/

section Chart

variable [IsRegularLocalRing O] [IsAdicComplete (maximalIdeal O) O] (hϖ : Prime ϖ) (hn : 0 < n)
  (hv : IsUnit v) (hp : p = ϖ ^ n * v)
include hϖ hn hv hp

/-- The component ideal `seriesComponentIdeal21` of the power series chart is prime. -/
theorem isPrime_seriesComponentIdeal21 (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀) :
    (seriesComponentIdeal21 w a p u₀ d₀).IsPrime := by
  obtain ⟨φ, -, -, h21, -⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  have h := prime_toFreeMvPowerSeries_factor21 hϖ hn hv hp (w := w) (a := a) hu₀ hd₀
  have := (Ideal.span_singleton_prime h.ne_zero).2 h
  rw [h21]
  exact Ideal.comap_isPrime _ _

/-- The component ideal `seriesComponentIdeal30` of the power series chart is prime. -/
theorem isPrime_seriesComponentIdeal30 (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    (seriesComponentIdeal30 w a p u₀ d₀).IsPrime := by
  obtain ⟨φ, -, -, -, h30⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  have h := prime_toFreeMvPowerSeries_factor30 hϖ hn hv hp (w := w) (u₀ := u₀) (d₀ := d₀) h2 ha
  have := (Ideal.span_singleton_prime h.ne_zero).2 h
  rw [h30]
  exact Ideal.comap_isPrime _ _

/-- The two component ideals of the power series chart are distinct. -/
theorem seriesComponentIdeal21_ne_seriesComponentIdeal30 (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    seriesComponentIdeal21 w a p u₀ d₀ ≠ seriesComponentIdeal30 w a p u₀ d₀ := by
  obtain ⟨φ, hφ, -, h21, h30⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  rw [h21, h30]
  exact fun h ↦ not_associated_toFreeMvPowerSeries_factor21_factor30 hϖ hn hv hp h2 ha
    (Ideal.span_singleton_eq_span_singleton.1
      (Ideal.comap_injective_of_surjective (φ : MvPowerSeries Param O →+* _) hφ.surjective h))

/-- **The power series chart has two components.** The minimal primes over the chart ideal are
the two component ideals. -/
theorem minimalPrimes_seriesIdeal (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀) (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    (seriesIdeal w a p u₀ d₀).minimalPrimes =
      {seriesComponentIdeal21 w a p u₀ d₀, seriesComponentIdeal30 w a p u₀ d₀} := by
  obtain ⟨φ, hφ, h, h21, h30⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  rw [h, h21, h30, equations_four, map_mul, Ideal.comap_minimalPrimes_eq_of_surjective ?hs,
    Ideal.minimalPrimes_span_singleton_mul
      (prime_toFreeMvPowerSeries_factor21 hϖ hn hv hp hu₀ hd₀)
      (prime_toFreeMvPowerSeries_factor30 hϖ hn hv hp h2 ha), Set.image_pair]
  exact hφ.surjective

/-- **The power series chart is reduced.** The chart ideal is radical. -/
theorem isRadical_seriesIdeal (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀) (h2 : IsUnit (2 : O))
    (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    (seriesIdeal w a p u₀ d₀).IsRadical := by
  obtain ⟨φ, -, h, -, -⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  rw [h, equations_four, map_mul]
  exact Ideal.IsRadical.comap _ (Ideal.isRadical_span_singleton_mul
    (prime_toFreeMvPowerSeries_factor21 hϖ hn hv hp hu₀ hd₀)
    (prime_toFreeMvPowerSeries_factor30 hϖ hn hv hp h2 ha)
    (not_associated_toFreeMvPowerSeries_factor21_factor30 hϖ hn hv hp h2 ha))

/-- The chart ideal is the intersection of its two component ideals. -/
theorem seriesComponentIdeal21_inf_seriesComponentIdeal30 (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀)
    (h2 : IsUnit (2 : O)) (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    seriesComponentIdeal21 w a p u₀ d₀ ⊓ seriesComponentIdeal30 w a p u₀ d₀ =
      seriesIdeal w a p u₀ d₀ := by
  rw [← sInf_pair, ← minimalPrimes_seriesIdeal hϖ hn hv hp hu₀ hd₀ h2 ha,
    Ideal.sInf_minimalPrimes, (isRadical_seriesIdeal hϖ hn hv hp hu₀ hd₀ h2 ha).radical]

/-- **The power series chart is torsion-free over `O`**, hence flat when `O` is a discrete
valuation ring. -/
theorem isTorsionFree_quotient_seriesIdeal (hu₀ : IsUnit u₀) (hd₀ : IsUnit d₀)
    (h2 : IsUnit (2 : O)) (ha : IsUnit (a * (a - 1) * (a - 2) * (a + 1))) :
    Module.IsTorsionFree O (MvPowerSeries Param O ⧸ seriesIdeal w a p u₀ d₀) := by
  obtain ⟨φ, -, h, -, -⟩ :=
    exists_seriesIdeal_eq_comap w a p u₀ d₀ (mem_maximalIdeal_of_eq hϖ hn hp)
  have h21C (c : O) (hc : c ≠ 0) := not_toFreeMvPowerSeries_factor21_dvd_C hϖ hn hv hp
    (w := w) (a := a) (u₀ := u₀) (d₀ := d₀) hc
  have h30C (c : O) (hc : c ≠ 0) := not_toFreeMvPowerSeries_factor30_dvd_C hϖ hn hv hp
    (w := w) (u₀ := u₀) (d₀ := d₀) h2 ha hc
  have := TauCeti.isTorsionFree_quotient_span_singleton_mul (P := O)
    (prime_toFreeMvPowerSeries_factor21 hϖ hn hv hp hu₀ hd₀)
    (prime_toFreeMvPowerSeries_factor30 hϖ hn hv hp h2 ha)
    (fun c hc ↦ by simpa [algebraMap_apply] using h21C c (nonZeroDivisors.ne_zero hc))
    (fun c hc ↦ by simpa [algebraMap_apply] using h30C c (nonZeroDivisors.ne_zero hc))
  rw [h, equations_four, map_mul]
  set f₂₁ := toFreeMvPowerSeries u₀ d₀ (factor21 w a p)
  set f₃₀ := toFreeMvPowerSeries u₀ d₀ (factor30 w a p)
  let g := Ideal.quotientMapₐ (Ideal.span {f₂₁ * f₃₀}) φ le_rfl
  exact Function.Injective.moduleIsTorsionFree g Ideal.quotientMap_injective (map_smul g)

end Chart

end Components

end TauCeti.GaugeChart
