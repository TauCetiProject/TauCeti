/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedDerivation
public import TauCeti.Algebra.Lie.Current.NormalOrder.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Witt vector fields on normally ordered modes

Let `Û` be the completed enveloping algebra of the residue central extension of an invariant
symmetric form `Φ` on a Lie algebra `L` over a commutative ring `R`, at the central value `a`. The
vector field `t^{m+1} d/dt` extends to a continuous derivation of `Û`
(`TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation`), which sends the mode `x_k` to
`k x_{m+k}`. We compute it on the normally ordered modes:

`t^{m+1} d/dt (:x y:_n) = (n - m) :x y:_{m+n} - (m (m + 1) / 2) ⁅x, y⁆_{m+n}
  + δ_{m+n, 0} ((m ^ 3 - m) / 6) a Φ(x, y)`.

The last two terms arise because the vector field moves the cut of the normal ordering from `0` to
`m`. They vanish for the degree derivation `t d/dt`, which multiplies `:x y:_n` by `n`.

## Main results

* `CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_add_one_normalOrderedMode`:
  the action of `t^{m+1} d/dt` on `:x y:_n`.
* `TauCeti.CurrentAlgebra.vectorFieldCompletedEnvelopingDerivation_single_one_normalOrderedMode`:
  the completed degree derivation `t d/dt` acts by `n` on `:x y:_n`.

## References

* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., §5.7.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

namespace TauCeti.CurrentAlgebra

section Degree

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

local notation "ι[" x ", " m "]" =>
  envelopingι (twoCocycleOfBilinear R L Φ hΦ hΦs) a (HahnSeries.single m (1 : R) ⊗ₜ[R] x)

local notation "toC" => toCompletedEnveloping Φ hΦ hΦs a

/-- The vector field `t^{m+1} d/dt` sends the index-`j` summand of `:x y:_n` to `j` times the
index-`(j + m)` summand of `:x y:_{m+n}` at the cut `m`, plus `n - j` times the index-`j` summand
at the cut `0`. -/
private theorem vectorFieldCompletedEnvelopingDerivation_single_add_one_normalOrderedSummand
    (m n j : ℤ) (x y : L) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (m + 1) 1) :
        Module.End R Û) (toC (normalOrderedSummand Φ hΦ hΦs a 0 n j x y)) =
      (j : R) • toC (normalOrderedSummand Φ hΦ hΦs a m (m + n) (j + m) x y) +
        ((n - j : ℤ) : R) • toC (normalOrderedSummand Φ hΦ hΦs a 0 (m + n) j x y) := by
  have hsub₁ : m + n - (j + m) = n - j := by ring
  have hsub₂ : m + (n - j) = m + n - j := by ring
  have hlt : j + m < m ↔ j < 0 := by omega
  simp only [normalOrderedSummand_apply, hsub₁, hlt]
  by_cases hj : j < 0 <;> simp only [hj, ↓reduceIte, map_mul, derivationLieAlgebra.leibniz,
    vectorFieldCompletedEnvelopingDerivation_single_add_one_envelopingι_single_tmul,
    ← Int.cast_smul_eq_zsmul R, add_comm m j, hsub₂, smul_mul_assoc, mul_smul_comm]
  exact add_comm _ _

/-- **The Witt vector fields on the normally ordered modes**, over any commutative ring and at every
central value `a`:

`t^{m+1} d/dt (:x y:_n) = (n - m) :x y:_{m+n} - (m (m + 1) / 2) ⁅x, y⁆_{m+n}
  + δ_{m+n, 0} ((m ^ 3 - m) / 6) a Φ(x, y)`,

where `m (m + 1) / 2` and `(m ^ 3 - m) / 6` are computed in `ℤ` before casting to `R`. -/
theorem vectorFieldCompletedEnvelopingDerivation_single_add_one_normalOrderedMode
    (m n : ℤ) (x y : L) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (m + 1) 1) :
        Module.End R Û) (normalOrderedMode Φ hΦ hΦs a n x y) =
      ((n - m : ℤ) : R) • normalOrderedMode Φ hΦ hΦs a (m + n) x y -
        ((m * (m + 1) / 2 : ℤ) : R) • toC ι[⁅x, y⁆, m + n] +
        algebraMap R Û (if m + n = 0 then ((m ^ 3 - m) / 6 : ℤ) * a * Φ x y else 0) := by
  -- Apply the vector field to the series for `:x y:_n`.
  have h₁ := (hasSum_normalOrderedMode (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) n x y).map
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (m + 1) 1) :
      Module.End R Û).toAddMonoidHom
    (continuous_vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (m + 1) 1))
  simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe,
    vectorFieldCompletedEnvelopingDerivation_single_add_one_normalOrderedSummand] at h₁
  -- Sum the two weighted families separately, reindexing the first one by `l = j + m`.
  have hA : HasSum (fun j : ℤ ↦ (j : R) •
      toC (normalOrderedSummand Φ hΦ hΦs a m (m + n) (j + m) x y))
      (∑' l : ℤ, ((l - m : ℤ) : R) • toC (normalOrderedSummand Φ hΦ hΦs a m (m + n) l x y)) := by
    simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using
      (Equiv.addRight m).hasSum_iff.2 (summable_smul_normalOrderedSummand Φ hΦ hΦs a m (m + n)
        (fun l ↦ ((l - m : ℤ) : R)) x y).hasSum
  have hB := (summable_smul_normalOrderedSummand Φ hΦ hΦs a 0 (m + n)
    (fun l ↦ ((n - l : ℤ) : R)) x y).hasSum
  -- Move the cut of the first family from `m` back to `0`, and combine the two series.
  have h₀ : (∑' l : ℤ, ((l - m : ℤ) : R) •
        toC (normalOrderedSummand Φ hΦ hΦs a 0 (m + n) l x y)) +
      ∑' l : ℤ, ((n - l : ℤ) : R) • toC (normalOrderedSummand Φ hΦ hΦs a 0 (m + n) l x y) =
      ((n - m : ℤ) : R) • normalOrderedMode Φ hΦ hΦs a (m + n) x y := by
    rw [← (summable_smul_normalOrderedSummand Φ hΦ hΦs a 0 (m + n) _ x y).tsum_add
      (summable_smul_normalOrderedSummand Φ hΦ hΦs a 0 (m + n) _ x y), normalOrderedMode_apply,
      ← (summable_normalOrderedSummand Φ hΦ hΦs a 0 (m + n) x y).tsum_const_smul]
    refine tsum_congr fun l ↦ ?_
    rw [← add_smul, ← Int.cast_add, sub_add_sub_cancel']
  -- The commutators picked up by moving the cut, with the weights `l - m = -(m - l)`.
  have hcut : ∑ l ∈ Finset.Ico 0 m, ((l - m : ℤ) : R) •
        (ι[x, l] * ι[y, m + n - l] - ι[y, m + n - l] * ι[x, l]) -
      ∑ l ∈ Finset.Ico m 0, ((l - m : ℤ) : R) •
        (ι[x, l] * ι[y, m + n - l] - ι[y, m + n - l] * ι[x, l]) =
      -(((m * (m + 1) / 2 : ℤ) : R) • ι[⁅x, y⁆, m + n] -
        algebraMap R _ (if m + n = 0 then ((m ^ 3 - m) / 6 : ℤ) * a * Φ x y else 0)) := by
    rw [← sum_Ico_sub_sum_Ico_sub_smul_envelopingι_mul_sub_mul, neg_sub', ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    simp only [← neg_smul, ← Int.cast_neg, neg_sub]
  rw [h₁.unique (hA.add hB), tsum_smul_normalOrderedSummand, hcut, ← h₀]
  simp only [map_neg, map_sub, map_smul, AlgHom.commutes]
  abel

/-- **The completed degree derivation multiplies `:x y:_n` by `n`**, over any commutative ring and
at every central value `a`. -/
@[simp]
theorem vectorFieldCompletedEnvelopingDerivation_single_one_normalOrderedMode
    (n : ℤ) (x y : L) :
    (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single 1 1) : Module.End R Û)
        (normalOrderedMode Φ hΦ hΦs a n x y) =
      n • normalOrderedMode Φ hΦ hΦs a n x y := by
  simpa [Int.cast_smul_eq_zsmul] using
    vectorFieldCompletedEnvelopingDerivation_single_add_one_normalOrderedMode
      (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) 0 n x y

end Degree

end TauCeti.CurrentAlgebra
