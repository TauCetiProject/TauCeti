/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.HilbertSamuel.Reduction
public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder

import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Examples.RingTheory.Ideal.IntegralClosure
import TauCeti.RingTheory.Ideal.HilbertSamuel.Pow
import TauCeti.RingTheory.Ideal.HilbertSamuel.RegularSequence
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Regular.Monomial
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries

/-!
# Hilbert–Samuel polynomials of `(x², y²)` and of its integral closure

In the power series ring `R = k⟦x, y⟧` over a field, with maximal ideal `𝔪`, the ideal
`I = (x², y²)` has integral closure `𝔪²`. The lengths are `ℓ(R / I ^ (n + 1)) = 2 (n + 1) (n + 2)`
and `ℓ(R / (𝔪²) ^ (n + 1)) = (n + 1) (2 n + 3)` for every `n`, so the Hilbert–Samuel polynomials are
`2 X² + 6 X + 4` and `2 X² + 5 X + 3`. In dimension `2 = dim R` both ideals have multiplicity `4`,
as they must, having the same integral closure
(`Ideal.hilbertSamuelMultiplicity_eq_of_integralClosure_eq`). In dimension `1` the multiplicities
are `6` and `5`: the hypothesis `dim Supp M ≤ d` of that theorem cannot be weakened to
`dim Supp M ≤ d + 1`.

The colength `ℓ(R / I) = 4` is itself deduced from the invariance of multiplicity: it is the
multiplicity of `I`, as `x², y²` is a regular sequence, and that of `𝔪²` is `2² e(𝔪) = 4`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press (2006), Proposition 11.2.1.
-/

public section

open Ideal IsLocalRing RingTheory.Sequence
open MvPowerSeries (X X_mem_maximalIdeal maximalIdeal_eq_span_range_X)

namespace TauCeti.HilbertSamuelSquares

variable (k : Type*) [Field k]

/-- The ideals `(x², y²)` and `𝔪²` of `k⟦x, y⟧` have the same integral closure. -/
theorem integralClosure_span_sq_eq :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).integralClosure =
      (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).integralClosure := by
  have h := IntegralClosureSquares.MvPowerSeries.integralClosure_span_sq_pow k 1
  rw [pow_one, mul_one] at h
  rw [← h, Ideal.integralClosure_idem]

/-- The variables generate the maximal ideal of `k⟦x, y⟧`. -/
private theorem ofList_X : ofList [X 0, X 1] = maximalIdeal (MvPowerSeries (Fin 2) k) := by
  rw [Ideal.ofList_pair, maximalIdeal_eq_span_range_X, Fin.range_fin_two]

private theorem isWeaklyRegular_X :
    IsWeaklyRegular (MvPowerSeries (Fin 2) k) [(X 0 : MvPowerSeries (Fin 2) k), X 1] :=
  (IsRegularLocalRing.isRegular_of_ofList_eq_maximalIdeal (ofList_X k)
    (by simp [MvPowerSeries.spanFinrank_maximalIdeal])).toIsWeaklyRegular

private theorem isWeaklyRegular_X_sq :
    IsWeaklyRegular (MvPowerSeries (Fin 2) k)
      [(X 0 ^ 2 : MvPowerSeries (Fin 2) k), X 1 ^ 2] := by
  -- raise the first element to its square, swap, and do it again
  have hx (i : Fin 2) {n : ℕ} (hn : 0 < n) :
      (X i ^ n : MvPowerSeries (Fin 2) k) ∈ maximalIdeal (MvPowerSeries (Fin 2) k) :=
    pow_mem_of_mem _ (X_mem_maximalIdeal i) n hn
  have h := isWeaklyRegular_of_perm_of_subset_maximalIdeal
    ((isWeaklyRegular_X k).pow_cons two_ne_zero) (.swap _ _ _) (by
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        using ⟨hx 0 two_pos, X_mem_maximalIdeal 1⟩)
  exact isWeaklyRegular_of_perm_of_subset_maximalIdeal
    (h.pow_cons two_ne_zero) (.swap _ _ _) (by
      simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        using ⟨hx 1 two_pos, hx 0 two_pos⟩)

private theorem supportDim_eq_two :
    Module.supportDim (MvPowerSeries (Fin 2) k) (MvPowerSeries (Fin 2) k) = (2 : ℕ) := by
  rw [Module.supportDim_self_eq_ringKrullDim,
    MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private theorem length_quotient_maximalIdeal :
    Module.length (MvPowerSeries (Fin 2) k)
      (MvPowerSeries (Fin 2) k ⧸ maximalIdeal (MvPowerSeries (Fin 2) k)) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal _).out)

private theorem isFiniteLength_quotient_maximalIdeal_pow (s : ℕ) :
    IsFiniteLength (MvPowerSeries (Fin 2) k) (MvPowerSeries (Fin 2) k ⧸
      (maximalIdeal (MvPowerSeries (Fin 2) k) ^ s •
        (⊤ : Submodule (MvPowerSeries (Fin 2) k) (MvPowerSeries (Fin 2) k)))) := by
  rw [smul_eq_mul, mul_top]
  exact Ideal.isFiniteLength_quotient_pow_of_fg _ (IsNoetherian.noetherian _) s

/-- The multiplicity of `𝔪²` in `k⟦x, y⟧` in dimension `2` is `4`. -/
theorem hilbertSamuelMultiplicity_maximalIdeal_sq_two :
    (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 2 = 4 := by
  have hM := isFiniteLength_quotient_maximalIdeal_pow k 1
  rw [pow_one] at hM
  have h : (maximalIdeal (MvPowerSeries (Fin 2) k)).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 2 = _ :=
    (isWeaklyRegular_X k).hilbertSamuelMultiplicity_eq_toNat_length_quotient (ofList_X k)
  rw [hilbertSamuelMultiplicity_pow (IsNoetherian.noetherian _) hM two_ne_zero
    (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM (supportDim_eq_two k).le), h,
    length_quotient_maximalIdeal]
  simp

/-- The multiplicity of `(x², y²)` in `k⟦x, y⟧` in dimension `2` is `4`, that of its integral
closure `𝔪²`. -/
theorem hilbertSamuelMultiplicity_span_sq_two :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 2 = 4 := by
  rw [← hilbertSamuelMultiplicity_maximalIdeal_sq_two k]
  exact (hilbertSamuelMultiplicity_eq_of_integralClosure_eq
    (isFiniteLength_quotient_maximalIdeal_pow k 2) (integralClosure_span_sq_eq k).symm
    (supportDim_eq_two k).le).symm

/-- The colength of `(x², y²)` in `k⟦x, y⟧` is `4`. -/
theorem length_quotient_span_sq :
    Module.length (MvPowerSeries (Fin 2) k)
      (MvPowerSeries (Fin 2) k ⧸ (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k))) =
        4 := by
  have h : (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 2 = _ :=
    (isWeaklyRegular_X_sq k).hilbertSamuelMultiplicity_eq_toNat_length_quotient
      (Ideal.ofList_pair _ _)
  rw [hilbertSamuelMultiplicity_span_sq_two] at h
  exact ((ENat.toNat_eq_iff four_ne_zero).mp h.symm)

/-- For `I = (x², y²)` in `k⟦x, y⟧`, the length of `k⟦x, y⟧ / I ^ (n + 1)` is
`2 (n + 1) (n + 2)`. -/
theorem length_quotient_span_sq_pow_succ (n : ℕ) :
    Module.length (MvPowerSeries (Fin 2) k)
      (MvPowerSeries (Fin 2) k ⧸
        (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)) ^ (n + 1)) =
      (2 * (n + 1) * (n + 2) : ℕ) := by
  have h := (isWeaklyRegular_X_sq k).length_quotient_pow_succ (Ideal.ofList_pair _ _) n
  rw [h, length_quotient_span_sq, ← Nat.cast_four, ← Nat.cast_mul]
  -- `(n + 2) (n + 1) = 2 C(n + 2, 2)`
  have hc := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at hc
  congr 1
  simp only [List.length_cons, List.length_nil]
  linarith

/-- The length of `k⟦x, y⟧ / (𝔪²) ^ (n + 1)` is `(n + 1) (2 n + 3)`. -/
theorem length_quotient_maximalIdeal_sq_pow_succ (n : ℕ) :
    Module.length (MvPowerSeries (Fin 2) k)
      (MvPowerSeries (Fin 2) k ⧸ (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2) ^ (n + 1)) =
      ((n + 1) * (2 * n + 3) : ℕ) := by
  have h := (isWeaklyRegular_X k).length_quotient_pow_succ (ofList_X k) (2 * n + 1)
  rw [length_quotient_maximalIdeal, mul_one] at h
  rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, h]
  -- `(2 n + 3) (2 n + 2) = 2 C(2 n + 3, 2)`
  have hc := Nat.add_one_mul_choose_eq (2 * n + 2) 1
  rw [Nat.choose_one_right] at hc
  congr 1
  simp only [List.length_cons, List.length_nil]
  linarith

/-- The Hilbert–Samuel polynomial of `(x², y²)` in `k⟦x, y⟧` is `2 X² + 6 X + 4`. -/
theorem hilbertSamuelPoly_span_sq :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).hilbertSamuelPoly
      (MvPowerSeries (Fin 2) k) = 2 * Polynomial.X ^ 2 + 6 * Polynomial.X + 4 := by
  refine (eq_hilbertSamuelPoly_of_eventually_eval_eq _ (.of_forall fun n ↦ ?_)).symm
  rw [smul_eq_mul, mul_top, length_quotient_span_sq_pow_succ, ENat.toNat_natCast]
  simp
  ring

/-- The Hilbert–Samuel polynomial of `𝔪²` in `k⟦x, y⟧` is `2 X² + 5 X + 3`. -/
theorem hilbertSamuelPoly_maximalIdeal_sq :
    (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).hilbertSamuelPoly (MvPowerSeries (Fin 2) k) =
      2 * Polynomial.X ^ 2 + 5 * Polynomial.X + 3 := by
  refine (eq_hilbertSamuelPoly_of_eventually_eval_eq _ (.of_forall fun n ↦ ?_)).symm
  rw [smul_eq_mul, mul_top, length_quotient_maximalIdeal_sq_pow_succ, ENat.toNat_natCast]
  simp
  ring

/-- In dimension `1`, below `dim k⟦x, y⟧`, the value of the multiplicity of `(x², y²)` is `6`. -/
theorem hilbertSamuelMultiplicity_span_sq_one :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 1 = 6 := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelPoly_span_sq]
  simp [Polynomial.coeff_X]

/-- In dimension `1`, below `dim k⟦x, y⟧`, the value of the multiplicity of `𝔪²` is `5`. -/
theorem hilbertSamuelMultiplicity_maximalIdeal_sq_one :
    (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).hilbertSamuelMultiplicity
      (MvPowerSeries (Fin 2) k) 1 = 5 := by
  rw [hilbertSamuelMultiplicity_def, hilbertSamuelPoly_maximalIdeal_sq]
  simp [Polynomial.coeff_X]

/-- **The bound on the dimension in the invariance of multiplicity is sharp.** The ideals `(x², y²)`
and `𝔪²` of the two-dimensional regular local ring `k⟦x, y⟧` have the same integral closure, but
different multiplicities in dimension `1`. -/
theorem hilbertSamuelMultiplicity_one_ne :
    (span {X 0 ^ 2, X 1 ^ 2} : Ideal (MvPowerSeries (Fin 2) k)).hilbertSamuelMultiplicity
        (MvPowerSeries (Fin 2) k) 1 ≠
      (maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2).hilbertSamuelMultiplicity
        (MvPowerSeries (Fin 2) k) 1 := by
  rw [hilbertSamuelMultiplicity_span_sq_one, hilbertSamuelMultiplicity_maximalIdeal_sq_one]
  decide

-- Over every Noetherian local ring, all ideals between an ideal of finite colength and its integral
-- closure have the same multiplicity in the dimension of the ring.
example {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {I J : Ideal R}
    (hI : IsFiniteLength R (R ⧸ (I • ⊤ : Submodule R R))) (hIJ : I ≤ J) (hJ : J ≤ I.integralClosure)
    {d : ℕ} (hd : ringKrullDim R = d) :
    I.hilbertSamuelMultiplicity R d = J.hilbertSamuelMultiplicity R d :=
  hilbertSamuelMultiplicity_eq_of_integralClosure_eq hI
    ((integralClosure_mono hIJ).antisymm
      ((integralClosure_mono hJ).trans_eq (integralClosure_idem I)))
    (by rw [Module.supportDim_self_eq_ringKrullDim, hd])

end TauCeti.HilbertSamuelSquares
