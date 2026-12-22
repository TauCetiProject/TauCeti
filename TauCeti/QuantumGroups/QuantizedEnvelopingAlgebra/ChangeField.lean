/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Presentation
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic

/-!
# Quantized enveloping algebras under extensions of the field of parameters

Let `K → L` be a homomorphism of fields that sends `q` to `q'`. This file constructs the map from
the quantized enveloping algebra over `K` at `q` to the one over `L` at `q'` that sends each
generator to its namesake, when `q'` is nonzero and no `q'^(dᵢ)` is a root of unity. It sends
divided powers to divided powers and toral binomials to toral binomials. The field `L` may be `K`
itself with a nontrivial endomorphism, such as `v ↦ -v` on `ℚ(v)`. For this case use a type synonym
of `K` for `L`, with the endomorphism as its algebra structure, since `K` has the instance
`Algebra.id`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.changeField`: the map on quantized enveloping algebras.

## Main results

* `TauCeti.quantumDividedPower_algebraMap`: divided powers do not depend on the field of scalars.
* `TauCeti.QuantizedEnvelopingAlgebra.changeField_quantumDividedPower`,
  `TauCeti.QuantizedEnvelopingAlgebra.changeField_toralBinomial`: the values on divided powers and
  on toral binomials.
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-- In an algebra over a field extension `L` of `K`, the divided powers over `K` at `q` are those
over `L` at the image of `q`. -/
theorem quantumDividedPower_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : Type*} [Semiring A] [Algebra K A] [Algebra L A] [IsScalarTower K L A] (q : K)
    (x : A) (n : ℕ) : quantumDividedPower (algebraMap K L q) x n = quantumDividedPower q x n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, ← RingHom.map_quantumFactorial, ← map_inv₀,
    algebraMap_smul]

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K L : Type*} [Field K] [Field L] [Algebra K L] {q : K} {q' : L}
  (hq : algebraMap K L q = q') (hgen : ∀ i, IsGenericQuantumParameter (q' ^ D.symmetrizer i))

omit [DecidableEq ι] in
include hq in
private theorem serreSum_of_algebraMap_eq {A : Type*} [Ring A] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] (x : ι → A) (i j : ι) : serreSum D q x i j = serreSum D q' x i j := by
  subst hq
  rw [serreSum_def, serreSum_def]
  refine sum_congr rfl fun r _ => ?_
  rw [← map_pow, quantumDividedPower_algebraMap, quantumDividedPower_algebraMap,
    ← algebraMap_smul L ((-1 : K) ^ r)]
  simp

omit [DecidableEq ι] in
include hq in
private theorem isGeneric_of_algebraMap_eq {d : ℕ} (h : IsGenericQuantumParameter (q' ^ d)) :
    IsGenericQuantumParameter (q ^ d) := by
  subst hq
  refine isGenericQuantumParameter_iff.2 ⟨fun h0 => h.ne_zero (by rw [← map_pow, h0, map_zero]),
    fun n hn h1 => h.pow_ne_one hn (by rw [← map_pow, ← map_pow, h1, map_one])⟩

/-- For a field extension `L` of `K` taking `q` to `q'`, the map from the quantized enveloping
algebra over `K` at `q` to the one over `L` at `q'`, generator for generator. The parameter `q'` is
nonzero and no `q'^(dᵢ)` is a root of unity. -/
def changeField : QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D q' :=
  lift (GeneratorTuple.ofSerre (fun i => isGeneric_of_algebraMap_eq hq (hgen i))
    { e := e D q'
      f := f D q'
      k := k D q'
      k_zero := k_zero D q'
      k_mul_k := k_mul_k D q'
      conjugate_e := fun y i => by
        rw [k_mul_e_mul_k_neg, ← hq, ← map_zpow₀, algebraMap_smul]
      conjugate_f := fun y i => by
        rw [k_mul_f_mul_k_neg, ← hq, ← map_zpow₀, algebraMap_smul]
      commutator_self := fun i => by
        rw [e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, ← hq, ← map_pow, ← map_inv₀,
          ← map_sub, ← map_inv₀, algebraMap_smul]
      commutator_ne := fun hij => e_mul_f_sub_f_mul_e_of_ne D q' hij }
    (fun i j hij => (serreSum_of_algebraMap_eq hq _ i j).trans
      (serreE_eq_zero D q' hij (quantumFactorial_ne_zero (hgen i) _)))
    (fun i j hij => (serreSum_of_algebraMap_eq hq _ i j).trans
      (serreF_eq_zero D q' hij (quantumFactorial_ne_zero (hgen i) _))))

@[simp] theorem changeField_e (i : ι) : changeField hq hgen (e D q i) = e D q' i := by
  simp [changeField]
@[simp] theorem changeField_f (i : ι) : changeField hq hgen (f D q i) = f D q' i := by
  simp [changeField]
@[simp] theorem changeField_k (y : Y) : changeField hq hgen (k D q y) = k D q' y := by
  simp [changeField]

theorem changeField_quantumDividedPower (d : ℕ) (x : QuantizedEnvelopingAlgebra D q) (n : ℕ) :
    changeField hq hgen (quantumDividedPower (q ^ d) x n) =
      quantumDividedPower (q' ^ d) (changeField hq hgen x) n := by
  have h : q' ^ d = algebraMap K L (q ^ d) := by rw [map_pow, hq]
  rw [map_quantumDividedPower, h, quantumDividedPower_algebraMap]

theorem changeField_toralBinomial (u : K) (y : Y) (c : ℤ) (m : ℕ) :
    changeField hq hgen (toralBinomial D q u y c m) =
      toralBinomial D q' (algebraMap K L u) y c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [toralBinomial_succ, map_mul, ih, map_smul, map_sub, changeField_k]
    simp only [← map_zpow₀, ← map_sub, ← map_inv₀, algebraMap_smul]

end QuantizedEnvelopingAlgebra

end TauCeti
