/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.String.Lift

import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Kashiwara's and Lusztig's operators on integrable modules

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` which is integrable along an index
`i`, with `qᵢ = q^(dᵢ)` generic. Every vector of a weight space has a unique string decomposition
`u = Σ fᵢ^(n) uₙ` with `eᵢ uₙ = 0`, where `fᵢ = Fᵢ Kᵢ`. Kashiwara's (lower) operators shift the
strings:

`kashiwaraF u = Σ fᵢ^(n+1) uₙ`, `kashiwaraE u = Σ_(n ≥ 1) fᵢ^(n-1) uₙ`.

These operators are usually written as `fᵢ` and `eᵢ` with a tilde. Lusztig's operators `lusztigF`
and `lusztigE` are defined in the same way from `Fᵢ` instead of `fᵢ`. On the weight space `M_μ` the
two pairs differ by powers of `qᵢ`:
`kashiwaraF = qᵢ^⟨μ, hᵢ⟩ lusztigF` and `kashiwaraE = qᵢ^(-⟨μ, hᵢ⟩ - 2) lusztigE`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.lusztigF`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigE`: Lusztig's operators.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraE`: Kashiwara's operators.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_eq_stringLift` and its three analogues: the
  operators as instances of `TauCeti.QuantizedEnvelopingAlgebra.stringLift`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_quantumDividedPower_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraE_eq_zero_of_e_smul_eq_zero` and their analogues for
  Lusztig's operators: `kashiwaraF (fᵢ^(n) u) = fᵢ^(n+1) u` and `kashiwaraE u = 0` for every `u`
  with `eᵢ u = 0`, not only for weight vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.IsStringDecomposition.lusztigF_apply` and its three
  analogues: the operators on a string decomposition.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_lusztigF` and its three analogues: each operator is the
  only linear map with its values on the strings.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_eq_smul_lusztigF`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraE_eq_smul_lusztigE`: the comparison on `M_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraE_kashiwaraF_quantumDividedPower_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_quantumDividedPower_smul_eq_zero` and their
  analogues for Lusztig's operators: raising after lowering on a string, and the lowest vector.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.isOperatorString_lusztig`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.isOperatorString_kashiwara`: for a weight
  vector `u` with `eᵢ u = 0`, the vectors `Fᵢ^(n) u`, respectively `fᵢ^(n) u`, are a string.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraF_mem_weightSpace` and its three analogues: the
  operators shift weights by `αᵢ`. `TauCeti.QuantizedEnvelopingAlgebra.isHomogeneous_kashiwaraF` and
  its three analogues state this as homogeneity of the linear maps.
* `TauCeti.QuantizedEnvelopingAlgebra.map_kashiwaraF` and its three analogues: the operators
  commute with `U`-linear maps.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 16.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

local notation "qᵢ" => q ^ D.symmetrizer i
local notation "F^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n
local notation "f^(" n ")" => quantumDividedPower (q ^ D.symmetrizer i) (normalizedF D q i) n

/-! ### The definitions -/

section Defs

variable (D q M i)
variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **Lusztig's operator**, lowering, on a module integrable along `i`, for generic `qᵢ`: the linear
map with `lusztigF (Fᵢ^(n) u) = Fᵢ^(n+1) u` for all `n` and all `u` with `Eᵢ u = 0`
(`lusztigF_quantumDividedPower_smul`). -/
noncomputable def lusztigF : M →ₗ[K] M :=
  stringLift (fun _ n => Algebra.lsmul K K M (F^(n + 1))) hM hgen

/-- **Lusztig's operator**, raising, on a module integrable along `i`, for generic `qᵢ`: the linear
map with `lusztigE (Fᵢ^(n) u) = Fᵢ^(n-1) u` for `u ∈ M_λ` with `Eᵢ u = 0` and `1 ≤ n ≤ ⟨λ, hᵢ⟩`,
and `lusztigE u = 0` for all `u` with `Eᵢ u = 0` (`lusztigE_quantumDividedPower_succ_smul`,
`lusztigE_eq_zero_of_e_smul_eq_zero`). -/
noncomputable def lusztigE : M →ₗ[K] M :=
  stringLift (fun _ n => if n = 0 then 0 else Algebra.lsmul K K M (F^(n - 1))) hM hgen

/-- **Kashiwara's operator**, lowering, on a module integrable along `i`, for generic `qᵢ`: the
linear map with `kashiwaraF (fᵢ^(n) u) = fᵢ^(n+1) u`, where `fᵢ = Fᵢ Kᵢ`, for all `n` and
all `u` with `Eᵢ u = 0` (`kashiwaraF_quantumDividedPower_smul`). The definition gives its values on
the vectors `Fᵢ^(n) u` with `u ∈ M_λ`, which have the extra factor `qᵢ^(⟨λ, hᵢ⟩ - 2n)`. -/
noncomputable def kashiwaraF : M →ₗ[K] M :=
  stringLift (fun lam n => (qᵢ ^ (D.pairing lam (D.coroot i) - 2 * n)) •
    Algebra.lsmul K K M (F^(n + 1))) hM hgen

/-- **Kashiwara's operator**, raising, on a module integrable along `i`, for generic `qᵢ`: the
linear map with `kashiwaraE (fᵢ^(n) u) = fᵢ^(n-1) u`, where `fᵢ = Fᵢ Kᵢ`, for `u ∈ M_λ` with
`Eᵢ u = 0` and `1 ≤ n ≤ ⟨λ, hᵢ⟩`, and `kashiwaraE u = 0` for all `u` with `Eᵢ u = 0`
(`kashiwaraE_quantumDividedPower_succ_smul`, `kashiwaraE_eq_zero_of_e_smul_eq_zero`). -/
noncomputable def kashiwaraE : M →ₗ[K] M :=
  stringLift (fun lam n => if n = 0 then 0 else
    (qᵢ ^ (-(D.pairing lam (D.coroot i) - 2 * n) - 2)) •
      Algebra.lsmul K K M (F^(n - 1))) hM hgen

/-- `lusztigF` as a linear map with prescribed values on strings. -/
theorem lusztigF_eq_stringLift : lusztigF D q M i hM hgen =
    stringLift (fun _ n => Algebra.lsmul K K M (F^(n + 1))) hM hgen := (rfl)

/-- `lusztigE` as a linear map with prescribed values on strings. -/
theorem lusztigE_eq_stringLift : lusztigE D q M i hM hgen =
    stringLift (fun _ n => if n = 0 then 0 else Algebra.lsmul K K M (F^(n - 1))) hM hgen := (rfl)

/-- `kashiwaraF` as a linear map with prescribed values on strings. -/
theorem kashiwaraF_eq_stringLift : kashiwaraF D q M i hM hgen =
    stringLift (fun lam n => (qᵢ ^ (D.pairing lam (D.coroot i) - 2 * n)) •
      Algebra.lsmul K K M (F^(n + 1))) hM hgen := (rfl)

/-- `kashiwaraE` as a linear map with prescribed values on strings. -/
theorem kashiwaraE_eq_stringLift : kashiwaraE D q M i hM hgen =
    stringLift (fun lam n => if n = 0 then 0 else
      (qᵢ ^ (-(D.pairing lam (D.coroot i) - 2 * n) - 2)) •
        Algebra.lsmul K K M (F^(n - 1))) hM hgen := (rfl)

end Defs

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-! ### The operators on strings -/

/-- The factor between `fᵢ^(n) u` and `Fᵢ^(n) u` changes by `qᵢ^(p - 2n)` from `n` to `n + 1`. -/
private theorem scalar_succ {t : K} (ht : t ≠ 0) (p : ℤ) (n : ℕ) :
    t⁻¹ ^ ((n + 1) * n) * (t ^ p) ^ (n + 1) =
      t⁻¹ ^ (n * (n - 1)) * (t ^ p) ^ n * t ^ (p - 2 * n) := by
  have h : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  have h' : t ^ (2 * (n : ℤ)) = t ^ (2 * n) := by exact_mod_cast zpow_natCast t (2 * n)
  rw [h, pow_add, pow_succ (t ^ p), zpow_sub₀ ht, h', inv_pow t (2 * n), div_eq_mul_inv]
  ring

section Kernel

variable {u : M} (he : e D q i • u = 0)
include he

/-- `lusztigF (Fᵢ^(n) u) = Fᵢ^(n+1) u` if `Eᵢ u = 0`. For `u ∈ M_λ` and `n > ⟨λ, hᵢ⟩` both sides
are `0`. -/
theorem lusztigF_quantumDividedPower_smul (n : ℕ) :
    lusztigF D q M i hM hgen (F^(n) • u) = F^(n + 1) • u := by
  refine hM.isTypeOneWeightModule.apply_eq_of_e_smul_eq_zero (h := Algebra.lsmul K K M (F^(n + 1)))
    (g := lusztigF D q M i hM hgen ∘ₗ Algebra.lsmul K K M (F^(n))) (fun lam w hw hew => ?_) he
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
  rcases le_or_gt (n : ℤ) (D.pairing lam (D.coroot i)) with hn | hn
  · rw [lusztigF, stringLift_quantumDividedPower_f_smul _ hM hgen hw hew hn, Algebra.lsmul_coe]
  · have hF := hM.exists_pow_f_smul_eq_zero rfl w
    rw [quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hw hew hF hn, map_zero,
      quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hw hew hF (by omega)]

/-- `lusztigE` kills the vectors killed by `Eᵢ`. -/
theorem lusztigE_eq_zero_of_e_smul_eq_zero : lusztigE D q M i hM hgen u = 0 := by
  rw [lusztigE, stringLift_apply_of_e_smul_eq_zero _ hM hgen (g := 0)
    (fun _ => ite_eq_left rfl) he, LinearMap.zero_apply]

/-- `kashiwaraF (fᵢ^(n) u) = fᵢ^(n+1) u` if `Eᵢ u = 0`. For `u ∈ M_λ` and `n > ⟨λ, hᵢ⟩` both
sides are `0`. -/
theorem kashiwaraF_quantumDividedPower_smul (n : ℕ) :
    kashiwaraF D q M i hM hgen (f^(n) • u) = f^(n + 1) • u := by
  refine hM.isTypeOneWeightModule.apply_eq_of_e_smul_eq_zero (h := Algebra.lsmul K K M (f^(n + 1)))
    (g := kashiwaraF D q M i hM hgen ∘ₗ Algebra.lsmul K K M (f^(n))) (fun lam w hw hew => ?_) he
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
  rw [quantumDividedPower_normalizedF_smul i hw, quantumDividedPower_normalizedF_smul i hw,
    map_smul]
  rcases le_or_gt (n : ℤ) (D.pairing lam (D.coroot i)) with hn | hn
  · rw [kashiwaraF, stringLift_quantumDividedPower_f_smul _ hM hgen hw hew hn,
      LinearMap.smul_apply, Algebra.lsmul_coe, smul_smul, Nat.add_sub_cancel,
      scalar_succ hgen.ne_zero]
  · have hF := hM.exists_pow_f_smul_eq_zero rfl w
    rw [quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hw hew hF hn, map_zero,
      quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hw hew hF (by omega),
      smul_zero, smul_zero]

/-- `kashiwaraE` kills the vectors killed by `Eᵢ`. -/
theorem kashiwaraE_eq_zero_of_e_smul_eq_zero : kashiwaraE D q M i hM hgen u = 0 := by
  rw [kashiwaraE, stringLift_apply_of_e_smul_eq_zero _ hM hgen (g := 0)
    (fun _ => ite_eq_left rfl) he, LinearMap.zero_apply]

end Kernel

section Strings

variable {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
include hu he

/-- `lusztigE (Fᵢ^(n+1) u) = Fᵢ^(n) u` for `u ∈ M_λ` with `Eᵢ u = 0` and `n + 1 ≤ ⟨λ, hᵢ⟩`. -/
theorem lusztigE_quantumDividedPower_succ_smul {n : ℕ}
    (hn : (n + 1 : ℤ) ≤ D.pairing lam (D.coroot i)) :
    lusztigE D q M i hM hgen (F^(n + 1) • u) = F^(n) • u := by
  rw [lusztigE, stringLift_quantumDividedPower_f_smul _ hM hgen hu he (by exact_mod_cast hn),
    ite_eq_right n.succ_ne_zero, Algebra.lsmul_coe, Nat.add_sub_cancel]

/-- `lusztigF` kills a string from its lowest vector on: `lusztigF (Fᵢ^(n) u) = 0` for
`n ≥ ⟨λ, hᵢ⟩`. -/
theorem lusztigF_quantumDividedPower_smul_eq_zero {n : ℕ}
    (hn : D.pairing lam (D.coroot i) ≤ n) : lusztigF D q M i hM hgen (F^(n) • u) = 0 := by
  rw [lusztigF_quantumDividedPower_smul hM hgen he,
    quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u) (by omega)]

/-- `lusztigE ∘ lusztigF` is the identity on the vectors of a string above the lowest one. -/
theorem lusztigE_lusztigF_quantumDividedPower_smul {n : ℕ}
    (hn : (n : ℤ) < D.pairing lam (D.coroot i)) :
    lusztigE D q M i hM hgen (lusztigF D q M i hM hgen (F^(n) • u)) = F^(n) • u := by
  rw [lusztigF_quantumDividedPower_smul hM hgen he,
    lusztigE_quantumDividedPower_succ_smul hM hgen hu he hn]

/-- `kashiwaraE (fᵢ^(n+1) u) = fᵢ^(n) u` for `u ∈ M_λ` with `Eᵢ u = 0` and `n + 1 ≤ ⟨λ, hᵢ⟩`. -/
theorem kashiwaraE_quantumDividedPower_succ_smul {n : ℕ}
    (hn : (n + 1 : ℤ) ≤ D.pairing lam (D.coroot i)) :
    kashiwaraE D q M i hM hgen (f^(n + 1) • u) = f^(n) • u := by
  -- The factor in the definition of `kashiwaraE` is the inverse of the one in `scalar_succ`.
  have hs : qᵢ ^ (D.pairing lam (D.coroot i) - 2 * n) *
      qᵢ ^ (-(D.pairing lam (D.coroot i) - 2 * (n + 1 : ℕ)) - 2) = 1 := by
    rw [← zpow_add₀ hgen.ne_zero, ← zpow_zero]
    congr 1; push_cast; ring
  have h : kashiwaraE D q M i hM hgen (F^(n + 1) • u) =
      qᵢ ^ (-(D.pairing lam (D.coroot i) - 2 * (n + 1 : ℕ)) - 2) • F^(n) • u := by
    rw [kashiwaraE, stringLift_quantumDividedPower_f_smul _ hM hgen hu he (by exact_mod_cast hn),
      ite_eq_right n.succ_ne_zero, LinearMap.smul_apply, Algebra.lsmul_coe, Nat.add_sub_cancel]
  rw [quantumDividedPower_normalizedF_smul i hu, quantumDividedPower_normalizedF_smul i hu,
    map_smul, h, smul_smul, Nat.add_sub_cancel, scalar_succ hgen.ne_zero, mul_assoc, hs, mul_one]

/-- `kashiwaraF` kills a string from its lowest vector on: `kashiwaraF (fᵢ^(n) u) = 0` for
`n ≥ ⟨λ, hᵢ⟩`. -/
theorem kashiwaraF_quantumDividedPower_smul_eq_zero {n : ℕ}
    (hn : D.pairing lam (D.coroot i) ≤ n) : kashiwaraF D q M i hM hgen (f^(n) • u) = 0 := by
  rw [kashiwaraF_quantumDividedPower_smul hM hgen he,
    quantumDividedPower_normalizedF_smul i hu,
    quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
      (hM.exists_pow_f_smul_eq_zero rfl u) (by omega), smul_zero]

/-- `kashiwaraE ∘ kashiwaraF` is the identity on the vectors of a string above the lowest one. -/
theorem kashiwaraE_kashiwaraF_quantumDividedPower_smul {n : ℕ}
    (hn : (n : ℤ) < D.pairing lam (D.coroot i)) :
    kashiwaraE D q M i hM hgen (kashiwaraF D q M i hM hgen (f^(n) • u)) = f^(n) • u := by
  rw [kashiwaraF_quantumDividedPower_smul hM hgen he,
    kashiwaraE_quantumDividedPower_succ_smul hM hgen hu he hn]

end Strings

section OperatorString

variable {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0) {n : ℕ}
  (hn : D.pairing lam (D.coroot i) = n)
include hu he hn

/-- For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the vectors `Fᵢ^(k) u` are a string of length
`n` for Lusztig's operators. -/
theorem IsIntegrableAlong.isOperatorString_lusztig :
    IsOperatorString (lusztigF D q M i hM hgen) (lusztigE D q M i hM hgen) (fun k => F^(k) • u)
      n where
  left_apply k _ := lusztigF_quantumDividedPower_smul hM hgen he k
  right_apply_succ k hk := lusztigE_quantumDividedPower_succ_smul hM hgen hu he (by omega)
  right_apply_zero := by simpa using lusztigE_eq_zero_of_e_smul_eq_zero hM hgen he
  eq_zero k hk := quantumDividedPower_f_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
    (hM.exists_pow_f_smul_eq_zero rfl u) (by omega) _

/-- For `u ∈ M_λ` with `Eᵢ u = 0` and `⟨λ, hᵢ⟩ = n`, the vectors `fᵢ^(k) u`, where `fᵢ = Fᵢ Kᵢ`, are
a string of length `n` for Kashiwara's operators. -/
theorem IsIntegrableAlong.isOperatorString_kashiwara :
    IsOperatorString (kashiwaraF D q M i hM hgen) (kashiwaraE D q M i hM hgen)
      (fun k => f^(k) • u) n where
  left_apply k _ := kashiwaraF_quantumDividedPower_smul hM hgen he k
  right_apply_succ k hk := kashiwaraE_quantumDividedPower_succ_smul hM hgen hu he (by omega)
  right_apply_zero := by simpa using kashiwaraE_eq_zero_of_e_smul_eq_zero hM hgen he
  eq_zero k hk := by
    rw [quantumDividedPower_normalizedF_smul i hu,
      (hM.isOperatorString_lusztig hgen hu he hn).eq_zero k hk, smul_zero]

end OperatorString

/-! ### The operators on string decompositions -/

section Decomposition

variable {mu : X} {u : M} {us : ℕ →₀ M}

/-- `lusztigF (Σ Fᵢ^(n) uₙ) = Σ Fᵢ^(n+1) uₙ`. -/
theorem IsStringDecomposition.lusztigF_apply
    (h : IsStringDecomposition D q i (f D q i) mu u us) :
    lusztigF D q M i hM hgen u = us.sum fun n w => F^(n + 1) • w := by
  rw [lusztigF, h.stringLift_apply _ hM hgen]
  simp only [Algebra.lsmul_coe]

/-- `lusztigE (Σ Fᵢ^(n) uₙ) = Σ_(n ≥ 1) Fᵢ^(n-1) uₙ`. -/
theorem IsStringDecomposition.lusztigE_apply
    (h : IsStringDecomposition D q i (f D q i) mu u us) :
    lusztigE D q M i hM hgen u = us.sum fun n w => if n = 0 then 0 else F^(n - 1) • w := by
  rw [lusztigE, h.stringLift_apply _ hM hgen]
  refine Finsupp.sum_congr fun n _ => ?_
  split_ifs <;> simp [-map_quantumDividedPower]

/-- `kashiwaraF (Σ fᵢ^(n) uₙ) = Σ fᵢ^(n+1) uₙ`. -/
theorem IsStringDecomposition.kashiwaraF_apply
    (h : IsStringDecomposition D q i (normalizedF D q i) mu u us) :
    kashiwaraF D q M i hM hgen u = us.sum fun n w => f^(n + 1) • w := by
  rw [h.eq_sum, map_finsuppSum]
  exact Finsupp.sum_congr fun n _ => kashiwaraF_quantumDividedPower_smul hM hgen
    (h.e_smul_eq_zero n) n

/-- `kashiwaraE (Σ fᵢ^(n) uₙ) = Σ_(n ≥ 1) fᵢ^(n-1) uₙ`. -/
theorem IsStringDecomposition.kashiwaraE_apply
    (h : IsStringDecomposition D q i (normalizedF D q i) mu u us) :
    kashiwaraE D q M i hM hgen u = us.sum fun n w => if n = 0 then 0 else f^(n - 1) • w := by
  rw [h.eq_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun n hn => ?_
  have hp := h.le_pairing (Finsupp.mem_support_iff.mp hn)
  cases n with
  | zero =>
    simpa using kashiwaraE_eq_zero_of_e_smul_eq_zero hM hgen (h.e_smul_eq_zero 0)
  | succ n =>
    simpa using kashiwaraE_quantumDividedPower_succ_smul hM hgen
      (h.mem_weightSpace (n + 1)) (h.e_smul_eq_zero (n + 1)) (by exact_mod_cast hp)

end Decomposition

/-! ### Comparison and weights -/

section Weight

variable {mu : X} {u : M} (hu : u ∈ weightSpace D q M mu)
include hu

/-- On `M_μ`, `kashiwaraF = qᵢ^⟨μ, hᵢ⟩ lusztigF`. -/
theorem kashiwaraF_eq_smul_lusztigF :
    kashiwaraF D q M i hM hgen u =
      qᵢ ^ D.pairing mu (D.coroot i) • lusztigF D q M i hM hgen u := by
  obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [h.lusztigF_apply hM hgen, Finsupp.smul_sum, kashiwaraF, h.stringLift_apply _ hM hgen]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [LinearMap.smul_apply, Algebra.lsmul_coe, D.pairing_add_nsmul_root_coroot_self,
    add_sub_cancel_right]

/-- On `M_μ`, `kashiwaraE = qᵢ^(-⟨μ, hᵢ⟩ - 2) lusztigE`. -/
theorem kashiwaraE_eq_smul_lusztigE :
    kashiwaraE D q M i hM hgen u =
      qᵢ ^ (-D.pairing mu (D.coroot i) - 2) • lusztigE D q M i hM hgen u := by
  obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [h.lusztigE_apply hM hgen, Finsupp.smul_sum, kashiwaraE, h.stringLift_apply _ hM hgen]
  refine Finsupp.sum_congr fun n _ => ?_
  rw [D.pairing_add_nsmul_root_coroot_self, add_sub_cancel_right]
  split_ifs
  · rw [LinearMap.zero_apply, smul_zero]
  · rw [LinearMap.smul_apply, Algebra.lsmul_coe]

/-- `lusztigF` maps `M_μ` to `M_(μ-αᵢ)`. -/
theorem lusztigF_mem_weightSpace :
    lusztigF D q M i hM hgen u ∈ weightSpace D q M (mu - D.root i) := by
  obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [h.lusztigF_apply hM hgen]
  refine sum_mem fun n _ => ?_
  convert quantumDividedPower_f_smul_mem_weightSpace (h.mem_weightSpace n) i (n + 1) _ using 2
  module

/-- `lusztigE` maps `M_μ` to `M_(μ+αᵢ)`. -/
theorem lusztigE_mem_weightSpace :
    lusztigE D q M i hM hgen u ∈ weightSpace D q M (mu + D.root i) := by
  obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [h.lusztigE_apply hM hgen]
  refine sum_mem fun n _ => ?_
  cases n with
  | zero => simp
  | succ n =>
    dsimp only
    rw [ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel]
    convert quantumDividedPower_f_smul_mem_weightSpace (h.mem_weightSpace (n + 1)) i n _ using 2
    module

/-- `kashiwaraF` maps `M_μ` to `M_(μ-αᵢ)`. -/
theorem kashiwaraF_mem_weightSpace :
    kashiwaraF D q M i hM hgen u ∈ weightSpace D q M (mu - D.root i) := by
  rw [kashiwaraF_eq_smul_lusztigF hM hgen hu]
  exact Submodule.smul_mem _ _ (lusztigF_mem_weightSpace hM hgen hu)

/-- `kashiwaraE` maps `M_μ` to `M_(μ+αᵢ)`. -/
theorem kashiwaraE_mem_weightSpace :
    kashiwaraE D q M i hM hgen u ∈ weightSpace D q M (mu + D.root i) := by
  rw [kashiwaraE_eq_smul_lusztigE hM hgen hu]
  exact Submodule.smul_mem _ _ (lusztigE_mem_weightSpace hM hgen hu)

end Weight

/-- On a module integrable along `i`, for generic `qᵢ`, `lusztigF` is a homogeneous linear map of
degree `-αᵢ` for the family of weight spaces. -/
theorem isHomogeneous_lusztigF : (lusztigF D q M i hM hgen).IsHomogeneous
    (weightSpace D q M) (weightSpace D q M) (-D.root i) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hu => by
    rw [← sub_eq_add_neg]
    exact lusztigF_mem_weightSpace hM hgen hu

/-- On a module integrable along `i`, for generic `qᵢ`, `lusztigE` is a homogeneous linear map of
degree `αᵢ` for the family of weight spaces. -/
theorem isHomogeneous_lusztigE : (lusztigE D q M i hM hgen).IsHomogeneous
    (weightSpace D q M) (weightSpace D q M) (D.root i) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hu => lusztigE_mem_weightSpace hM hgen hu

/-- On a module integrable along `i`, for generic `qᵢ`, `kashiwaraF` is a homogeneous linear map of
degree `-αᵢ` for the family of weight spaces. -/
theorem isHomogeneous_kashiwaraF : (kashiwaraF D q M i hM hgen).IsHomogeneous
    (weightSpace D q M) (weightSpace D q M) (-D.root i) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hu => by
    rw [← sub_eq_add_neg]
    exact kashiwaraF_mem_weightSpace hM hgen hu

/-- On a module integrable along `i`, for generic `qᵢ`, `kashiwaraE` is a homogeneous linear map of
degree `αᵢ` for the family of weight spaces. -/
theorem isHomogeneous_kashiwaraE : (kashiwaraE D q M i hM hgen).IsHomogeneous
    (weightSpace D q M) (weightSpace D q M) (D.root i) :=
  LinearMap.isHomogeneous_def.2 fun _ _ hu => kashiwaraE_mem_weightSpace hM hgen hu

/-! ### Uniqueness -/

section Unique

variable {g : M →ₗ[K] M}

/-- `lusztigF` is the only linear map with `Σ Fᵢ^(n) uₙ ↦ Σ Fᵢ^(n+1) uₙ` on string
decompositions. -/
theorem eq_lusztigF (hg : ∀ (mu : X) (u : M) (us : ℕ →₀ M),
    IsStringDecomposition D q i (f D q i) mu u us → g u = us.sum fun n w => F^(n + 1) • w) :
    g = lusztigF D q M i hM hgen :=
  Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)
    fun mu u hu => by
      obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
      rw [hg mu u us h, h.lusztigF_apply hM hgen]

/-- `lusztigE` is the only linear map with `Σ Fᵢ^(n) uₙ ↦ Σ_(n ≥ 1) Fᵢ^(n-1) uₙ` on string
decompositions. -/
theorem eq_lusztigE (hg : ∀ (mu : X) (u : M) (us : ℕ →₀ M),
    IsStringDecomposition D q i (f D q i) mu u us →
      g u = us.sum fun n w => if n = 0 then 0 else F^(n - 1) • w) :
    g = lusztigE D q M i hM hgen :=
  Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)
    fun mu u hu => by
      obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
      rw [hg mu u us h, h.lusztigE_apply hM hgen]

/-- `kashiwaraF` is the only linear map with `Σ fᵢ^(n) uₙ ↦ Σ fᵢ^(n+1) uₙ` on string
decompositions. -/
theorem eq_kashiwaraF (hg : ∀ (mu : X) (u : M) (us : ℕ →₀ M),
    IsStringDecomposition D q i (normalizedF D q i) mu u us →
      g u = us.sum fun n w => f^(n + 1) • w) :
    g = kashiwaraF D q M i hM hgen :=
  Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)
    fun mu u hu => by
      obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_normalizedF rfl hgen hu
      rw [hg mu u us h, h.kashiwaraF_apply hM hgen]

/-- `kashiwaraE` is the only linear map with `Σ fᵢ^(n) uₙ ↦ Σ_(n ≥ 1) fᵢ^(n-1) uₙ` on string
decompositions. -/
theorem eq_kashiwaraE (hg : ∀ (mu : X) (u : M) (us : ℕ →₀ M),
    IsStringDecomposition D q i (normalizedF D q i) mu u us →
      g u = us.sum fun n w => if n = 0 then 0 else f^(n - 1) • w) :
    g = kashiwaraE D q M i hM hgen :=
  Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)
    fun mu u hu => by
      obtain ⟨us, h, _⟩ := hM.existsUnique_isStringDecomposition_normalizedF rfl hgen hu
      rw [hg mu u us h, h.kashiwaraE_apply hM hgen]

end Unique

/-! ### Homomorphisms -/

section Hom

variable {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N] (hN : IsIntegrableAlong D q N {i})
  (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (u : M)

/-- `lusztigF` commutes with `U`-linear maps. -/
theorem map_lusztigF :
    g (lusztigF D q M i hM hgen u) = lusztigF D q N i hN hgen (g u) := by
  rw [lusztigF, lusztigF, ← LinearMap.restrictScalars_apply K g]
  exact map_stringLift _ hM hgen _ hN g (g.restrictScalars K)
    (fun _ _ _ => by simp [-map_quantumDividedPower]) u

/-- `lusztigE` commutes with `U`-linear maps. -/
theorem map_lusztigE :
    g (lusztigE D q M i hM hgen u) = lusztigE D q N i hN hgen (g u) := by
  rw [lusztigE, lusztigE, ← LinearMap.restrictScalars_apply K g]
  exact map_stringLift _ hM hgen _ hN g (g.restrictScalars K)
    (fun _ n _ => by split_ifs <;> simp [-map_quantumDividedPower]) u

/-- `kashiwaraF` commutes with `U`-linear maps. -/
theorem map_kashiwaraF :
    g (kashiwaraF D q M i hM hgen u) = kashiwaraF D q N i hN hgen (g u) := by
  rw [kashiwaraF, kashiwaraF, ← LinearMap.restrictScalars_apply K g]
  exact map_stringLift _ hM hgen _ hN g (g.restrictScalars K)
    (fun _ _ _ => by simp [-map_quantumDividedPower]) u

/-- `kashiwaraE` commutes with `U`-linear maps. -/
theorem map_kashiwaraE :
    g (kashiwaraE D q M i hM hgen u) = kashiwaraE D q N i hN hgen (g u) := by
  rw [kashiwaraE, kashiwaraE, ← LinearMap.restrictScalars_apply K g]
  exact map_stringLift _ hM hgen _ hN g (g.restrictScalars K)
    (fun _ n _ => by split_ifs <;> simp [-map_quantumDividedPower]) u

end Hom

end TauCeti.QuantizedEnvelopingAlgebra
