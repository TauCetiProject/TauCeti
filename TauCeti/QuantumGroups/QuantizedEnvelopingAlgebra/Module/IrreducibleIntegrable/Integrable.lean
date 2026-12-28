/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.LocallyNilpotent

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# `V(λ)` is integrable and lies in `O_int`

Let `U = QuantizedEnvelopingAlgebra D q` and let `V(λ) = IrreducibleIntegrable D q λ`, with highest
vector `u_λ`.

* Every vector of `V(λ)` is killed by all words of some fixed length in the `Eᵢ`. This holds in
  every highest-weight module (`exists_list_prod_e_smul_eq_zero_of_span_singleton_eq_top`).
* `Fᵢ^(max(⟨λ, hᵢ⟩, 0) + 1) u_λ = 0`. If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`, for instance for
  generic `q`, every element of `U` preserves the vectors killed by a power of `Fᵢ`
  (`exists_f_pow_smul_smul_eq_zero`). Since `u_λ` generates `V(λ)`, every vector is
  killed by a power of `Fᵢ`.

Together with `isTypeOneWeightModule_irreducibleIntegrable`, `V(λ)` is integrable and in Kashiwara's
category `O_int` under the same condition (Kashiwara, *On crystal bases*; Lusztig, *Introduction to
Quantum Groups*, Chapter 3). The weight `λ` is arbitrary. If `λ` is not dominant, then `V(λ) = 0`
for generic `q` (`subsingleton_irreducibleIntegrable_of_not_isDominant`).

For generic `q`, every weight of `V(μ)` is a weight of every integrable module that has the weight
`μ`, by induction on the height of the difference to `μ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_list_prod_e_smul_irreducibleIntegrable_eq_zero`: every
  vector of `V(λ)` is killed by all `E`-words of some length.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_f_pow_smul_irreducibleIntegrable_eq_zero`: if
  `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i`, `Fᵢ` acts locally nilpotently on `V(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_irreducibleIntegrable_of_factorial_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.inOint_irreducibleIntegrable_of_factorial_ne_zero`: if
  `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for all `i ≠ j`, `V(λ)` is integrable and lies in `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_irreducibleIntegrable`,
  `TauCeti.QuantizedEnvelopingAlgebra.inOint_irreducibleIntegrable`: for generic `q`, `V(λ)` is
  integrable and lies in `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_ne_bot_of_irreducibleIntegrable`:
  for generic `q`, if `μ` is a weight of an integrable module, then so are all weights of `V(μ)`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, Chapter 3.
-/

public section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam mu : X}

/-- Every vector of `V(λ)` is killed by all words of some length in the `Eᵢ`. -/
theorem exists_list_prod_e_smul_irreducibleIntegrable_eq_zero
    (v : IrreducibleIntegrable D q lam) :
    ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • v = 0 :=
  exists_list_prod_e_smul_eq_zero_of_span_singleton_eq_top highestVector_mem_weightSpace
    e_smul_highestVector span_highestVector v

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for every `j ≠ i` (for instance if `q` is generic), then `Fᵢ` acts
locally nilpotently on `V(λ)`. -/
theorem exists_f_pow_smul_irreducibleIntegrable_eq_zero {i : ι}
    (hfac : ∀ j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (v : IrreducibleIntegrable D q lam) : ∃ n : ℕ, f D q i ^ n • v = 0 := by
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq v
  exact exists_f_pow_smul_smul_eq_zero hfac u ⟨_, f_pow_toNat_succ_smul_highestVector_eq_zero i⟩

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for all `i ≠ j`, then `V(λ)` is an integrable module, for every weight
`λ`. -/
theorem isIntegrable_irreducibleIntegrable_of_factorial_ne_zero
    (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    IsIntegrable D q (IrreducibleIntegrable D q lam) := by
  refine IsIntegrable.mk isTypeOneWeightModule_irreducibleIntegrable
    (fun i v => ?_) fun i => exists_f_pow_smul_irreducibleIntegrable_eq_zero (hfac i)
  obtain ⟨l, hl⟩ := exists_list_prod_e_smul_irreducibleIntegrable_eq_zero v
  exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩

/-- For generic `q`, `V(λ)` is an integrable module, for every weight `λ`. -/
theorem isIntegrable_irreducibleIntegrable (hq : IsGenericQuantumParameter q) :
    IsIntegrable D q (IrreducibleIntegrable D q lam) :=
  isIntegrable_irreducibleIntegrable_of_factorial_ne_zero fun i _ _ =>
    quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _

/-- If `[1 - aᵢⱼ]_(qᵢ)! ≠ 0` for all `i ≠ j`, then `V(λ)` lies in Kashiwara's category `O_int`, for
every weight `λ`. -/
theorem inOint_irreducibleIntegrable_of_factorial_ne_zero
    (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    InOint D q (IrreducibleIntegrable D q lam) :=
  InOint.mk (isIntegrable_irreducibleIntegrable_of_factorial_ne_zero hfac)
    exists_list_prod_e_smul_irreducibleIntegrable_eq_zero

/-- For generic `q`, `V(λ)` lies in Kashiwara's category `O_int`, for every weight `λ`. -/
theorem inOint_irreducibleIntegrable (hq : IsGenericQuantumParameter q) :
    InOint D q (IrreducibleIntegrable D q lam) :=
  inOint_irreducibleIntegrable_of_factorial_ne_zero fun i _ _ =>
    quantumFactorial_ne_zero (hq.pow (D.symmetrizer_pos i)) _

/-! ### Weights of `V(μ)` -/

/-- **If `μ` is a weight of an integrable module, then so are all weights of `V(μ)`**, for generic
`q`. -/
theorem IsIntegrable.weightSpace_ne_bot_of_irreducibleIntegrable {N : Type*} [AddCommGroup N]
    [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N] (hN : IsIntegrable D q N)
    (hq : IsGenericQuantumParameter q) (hmu : weightSpace D q N mu ≠ ⊥)
    (h : weightSpace D q (IrreducibleIntegrable D q mu) lam ≠ ⊥) : weightSpace D q N lam ≠ ⊥ := by
  have hgen (i : ι) := hq.pow (D.symmetrizer_pos i)
  have hint := isIntegrable_irreducibleIntegrable (D := D) (lam := mu) hq
  have hdeg {nu : X} (h : weightSpace D q (IrreducibleIntegrable D q mu) nu ≠ ⊥) :
      ∃ γ, nu + D.degreeWeight γ = mu :=
    exists_add_eq_of_weightSpace_ne_bot hq highestVector_mem_weightSpace e_smul_highestVector
      span_highestVector h
  -- Induction on the height of `μ - λ`.
  obtain ⟨γ, hγ⟩ := hdeg h
  induction hn : γ.degree using Nat.strong_induction_on generalizing lam γ with
  | _ n ih
  subst hn
  -- The claim holds for the weights `λ + kαᵢ` of `V(μ)` with `k > 0`.
  have step {i : ι} {k : ℕ} (hk : 0 < k)
      (h' : weightSpace D q (IrreducibleIntegrable D q mu) (lam + k • D.root i) ≠ ⊥) :
      weightSpace D q N (lam + k • D.root i) ≠ ⊥ := by
    obtain ⟨γ', hγ'⟩ := hdeg h'
    have hsum : γ = Finsupp.single i k + γ' := D.degreeWeight_injective <| by
      rw [map_add, D.degreeWeight_single]
      exact add_left_cancel (hγ.trans (by rw [← hγ', add_assoc]))
    exact ih _ (by rw [hsum, map_add, Finsupp.degree_single]; omega) h' γ' hγ' rfl
  rcases eq_or_ne lam mu with rfl | hne
  · exact hmu
  obtain ⟨i, hi⟩ := exists_weightSpace_add_root_ne_bot hq highestVector_mem_weightSpace
    e_smul_highestVector span_highestVector h hne
  rcases lt_or_ge (D.pairing lam (D.coroot i)) 0 with hneg | hnonneg
  · -- `sᵢλ = λ + kαᵢ` with `k = -⟨λ, hᵢ⟩ > 0`.
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg.le)
    have hrefl : D.reflection i lam = lam + k • D.root i := by
      rw [D.reflection_apply, sub_eq_add_neg, ← neg_smul, hk, natCast_zsmul]
    have hk0 : 0 < k := by omega
    have := hN.weightSpace_reflection_ne_bot i (hgen i)
      (step hk0 (hrefl ▸ hint.weightSpace_reflection_ne_bot i (hgen i) h))
    rwa [← hrefl, D.reflection_reflection] at this
  · -- `⟨λ + αᵢ, hᵢ⟩ = ⟨λ, hᵢ⟩ + 2 > 0`.
    have := hN.weightSpace_sub_root_ne_bot (lam := lam + D.root i) i (hgen i)
      (by rw [D.pairing_add_root_coroot_self]; omega)
      (by simpa using step one_pos (by simpa using hi))
    rwa [add_sub_cancel_right] at this

end QuantizedEnvelopingAlgebra

end TauCeti
