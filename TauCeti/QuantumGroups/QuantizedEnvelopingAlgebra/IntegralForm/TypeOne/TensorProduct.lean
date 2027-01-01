/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Grading
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Category
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.HighestWeight
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.TensorProduct

/-!
# Tensor products of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`). The tensor product `M ⊗ N` of two type-1 `U_k`-modules, with
the action through the coproduct, is type-1, and its weight spaces are
`(M ⊗ N)_μ = ∑_λ M_λ ⊗ N_(μ - λ)` (`InternalGrading.tensorProduct_piece_eq_iSup`). The modules can
have any dimension.

The toral binomials act on `M_λ ⊗ N_μ` by the signed Gaussian binomials at `λ + μ` because of the
signed quantum Vandermonde identity
(`BialgebraModule.smul_tmul_eq_signedLaurentQuantumBinomial_smul`).

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.tensorProduct`: the total grading of
  `M ⊗ N` satisfies the weight laws.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.tensor`: `M ⊗ N` is type-1.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.tmul`: the tensor product of two
  highest-weight vectors is one, and the weights add.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.dividedE_smul_tmul`: for a
  highest-weight vector `m`, `Eᵢ^(r) (m ⊗ y)` is a nonzero multiple of `m ⊗ Eᵢ^(r) y`.

The property `FiniteHopfModuleCat.isTypeOne` of finite-dimensional `U_k`-modules is closed under the
tensor product of `FiniteHopfModuleCat`, as an instance of `ObjectProperty.TensorLE`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open CategoryTheory Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

section Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M N : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N]

local notation "𝒰" => IntegralFormBaseChange D k

variable [IsIntegralFormTensorSeparated D k]

/-- `Eᵢ^(r) (m ⊗ y) = c^r m ⊗ Eᵢ^(r) y` for a highest-weight vector `m`, where `Kᵢ m = c m`. The
vector `y` is arbitrary. -/
theorem IsHighestWeightVector.dividedE_smul_tmul {w : X → Submodule k M} {lam : X} {m : M}
    (hm : IsHighestWeightVector D w lam m) (h : SatisfiesWeightLaws D M w) (i : ι) (r : ℕ) (y : N) :
    specializedDividedE D k i r • BialgebraModule.tmul k 𝒰 m y =
      (laurentParameter k ^ D.pairing lam (D.simpleTorus i)) ^ r •
        BialgebraModule.tmul k 𝒰 m (specializedDividedE D k i r • y) := by
  rw [specializedDividedE_smul_tmul, sum_range_succ', sum_eq_zero, zero_add]
  · simp only [zero_mul, Nat.sub_zero, Nat.cast_zero, mul_zero, T_zero, map_one, one_smul,
      specializedDividedE_zero, h.k_pow_smul hm.mem, ← smul_tmul']
  · intro a _
    rw [h.k_pow_smul hm.mem, smul_algebra_smul_comm, hm.dividedE_succ_smul, smul_zero,
      zero_tmul, smul_zero]

variable [DecidableEq X] {G : InternalGrading k M X} {H : InternalGrading k N X}

/-- **The total grading `(M ⊗ N)_μ = ∑_λ M_λ ⊗ N_(μ - λ)` satisfies the weight laws** if the
gradings of `M` and `N` do. -/
theorem SatisfiesWeightLaws.tensorProduct (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) :
    SatisfiesWeightLaws D (Tensor k 𝒰 M N)
      ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece where
  k_smul hz y := smul_eq_smul_of_mem_map_tensorProduct_piece (fun p q hpq m hm n hn => by
    rw [specializedK_smul_tmul, hG.k_smul hm, hH.k_smul hn, tmul_smul, ← smul_tmul', smul_smul,
      ← zpow_add₀ (laurentParameter_ne_zero k), ← hpq, map_add, LinearMap.add_apply, add_comm]) hz
  toralBinomial_smul hz y c r := smul_eq_smul_of_mem_map_tensorProduct_piece
    (fun p q hpq m hm n hn => by
      rw [← hpq, map_add, LinearMap.add_apply]
      exact smul_tmul_eq_signedLaurentQuantumBinomial_smul (algebraMap ℤ[T;T⁻¹] k)
        (x := fun j => specializedK D k (j • y)) (b := specializedToralBinomial D k y)
        (by simp only [comul_specializedToralBinomial, algebraMap_smul, natCast_zsmul, neg_smul])
        (fun j => by simp [hG.k_smul hm, mul_comm]) (hG.toralBinomial_smul hm y c)
        (fun j => by simp [hH.k_smul hn, mul_comm])
        fun a => by simpa using hH.toralBinomial_smul hn y 0 a) hz
  simpleToralBinomial_smul hz i r := smul_eq_smul_of_mem_map_tensorProduct_piece
    (fun p q hpq m hm n hn => by
      have hK (μ : X) (j : ℤ) : laurentParameter k ^ D.pairing μ (j • D.simpleTorus i) =
          laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
            (T (D.pairing μ (D.coroot i) * j)) := by
        rw [map_zsmul, smul_eq_mul, mul_comm, zpow_mul, zpow_pairing_simpleTorus_eq, laurentEval_T,
          zpow_mul]
        simp
      rw [← hpq, map_add, LinearMap.add_apply, ← add_zero (D.pairing p _ + _)]
      exact smul_tmul_eq_signedLaurentQuantumBinomial_smul
        (laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)).toRingHom
        (x := fun j => specializedK D k (j • D.simpleTorus i))
        (b := fun _ => specializedSimpleToralBinomial D k i)
        (by simp [comul_specializedSimpleToralBinomial, natCast_zsmul, neg_smul])
        (fun j => (hG.k_smul hm _).trans (congrArg (· • m) (hK p j)))
        (fun a => by simpa using hG.simpleToralBinomial_smul hm i a)
        (fun j => (hH.k_smul hn _).trans (congrArg (· • n) (hK q j)))
        (hH.simpleToralBinomial_smul hn i)) hz
  dividedE_smul_mem {ν _} hz i r := smul_mem_of_mem_map_tensorProduct_piece
    (fun p q hpq m hm n hn => by
      rw [specializedDividedE_smul_tmul]
      refine sum_mem fun a ha => Submodule.smul_mem _ _ ?_
      have hdeg : (p + a • D.root i) + (q + (r - a) • D.root i) = ν + r • D.root i := by
        rw [add_add_add_comm, hpq, ← add_nsmul, Nat.add_sub_cancel' (mem_range_succ_iff.1 ha)]
      rw [← hdeg]
      exact tmul_mem_map_tensorProduct_piece
        (hG.dividedE_smul_mem (hG.k_pow_smul_mem hm _ _) i a)
        (hH.dividedE_smul_mem hn i (r - a))) hz
  dividedF_smul_mem {ν _} hz i r := smul_mem_of_mem_map_tensorProduct_piece
    (fun p q hpq m hm n hn => by
      rw [specializedDividedF_smul_tmul]
      refine sum_mem fun a ha => Submodule.smul_mem _ _ ?_
      have hdeg : (p - a • D.root i) + (q - (r - a) • D.root i) = ν - r • D.root i := by
        rw [sub_add_sub_comm, hpq, ← add_nsmul, Nat.add_sub_cancel' (mem_range_succ_iff.1 ha)]
      rw [← hdeg]
      exact tmul_mem_map_tensorProduct_piece (hG.dividedF_smul_mem hm i a)
        (hH.dividedF_smul_mem (hH.k_pow_smul_mem hn _ _) i (r - a))) hz

/-- **`m ⊗ n` is a highest-weight vector of weight `λ + μ`** if `m` and `n` are highest-weight
vectors of weights `λ` and `μ`. -/
theorem IsHighestWeightVector.tmul {lam mu : X} {m : M} {n : N}
    (hm : IsHighestWeightVector D G.piece lam m) (hn : IsHighestWeightVector D H.piece mu n) :
    IsHighestWeightVector D ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece (lam + mu)
      (BialgebraModule.tmul k 𝒰 m n) where
  mem := tmul_mem_map_tensorProduct_piece hm.mem hn.mem
  dividedE_succ_smul i r := by
    rw [specializedDividedE_smul_tmul]
    refine sum_eq_zero fun a ha => ?_
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (mem_range.1 ha))
    · obtain ⟨b, hb⟩ : ∃ b, r + 1 - a = b + 1 := ⟨r - a, by omega⟩
      rw [hb, hn.dividedE_succ_smul, tmul_zero, smul_zero]
    · rw [Nat.sub_self, pow_zero, one_smul, hm.dividedE_succ_smul, zero_tmul, smul_zero]
  ne_zero h0 := by
    have h1 := congrArg (tensorEquiv k 𝒰 M N) h0
    rw [tensorEquiv_tmul, map_zero] at h1
    exact TauCeti.tmul_ne_zero hm.ne_zero hn.ne_zero h1

/-- **The tensor product of two type-1 modules is type-1.** -/
theorem IsTypeOne.tensor (hM : IsTypeOne D k M) (hN : IsTypeOne D k N) :
    IsTypeOne D k (Tensor k 𝒰 M N) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  obtain ⟨H, hH⟩ := isTypeOne_iff.1 hN
  exact (hG.tensorProduct hH).isTypeOne

end Module

section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] (D : CartanDatum ι X Y) (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

/-- The tensor product of two finite-dimensional type-1 modules is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).TensorLE (FiniteHopfModuleCat.isTypeOne D k)
    (FiniteHopfModuleCat.isTypeOne D k) where
  prop_tensor _ _ hM hN := hM.tensor hN

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
