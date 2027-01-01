/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RootSequence
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Relation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# Root vectors of a word

Let `D` be a Cartan datum and let every `qᵢ = q^(dᵢ)` be generic. A word `i₁ … i_N` in the simple
reflections has the **root vectors**

`E_{β_k} = T_{i₁} ⋯ T_{i_{k-1}} E_{i_k}`, `F_{β_k} = T_{i₁} ⋯ T_{i_{k-1}} F_{i_k}`,

for Lusztig's braid operators `Tᵢ`, where `β_k = s_{i₁} ⋯ s_{i_{k-1}} α_{i_k}` is the root sequence
`TauCeti.CartanDatum.rootSeq` of the word. This file proves that they are homogeneous of degrees
`β_k` and `-β_k`, and that for each `k` they satisfy the commutation formulas of `Eᵢ` and `Fᵢ`, with
`Kᵢ` replaced by `K_{y_k}` for `y_k = s_{i₁} ⋯ s_{i_{k-1}} (d_{i_k} h_{i_k})`.

These statements hold for every word and every Cartan datum. When the word is reduced, the `β_k` are
positive and the `E_{β_k}` lie in `U⁺`; this is not proved here. For a word that is not reduced it
can fail: the word `i i` has `E_{β₂} = Tᵢ(Eᵢ) = -Fᵢ Kᵢ`. The root vectors depend on the word, not
only on the roots.

Indices start at `0`: `rootVectorE hgen ω k` is `E_{β_{k+1}}`, of degree `(D.rootSeq ω)[k]`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.rootVectorE`,
  `TauCeti.QuantizedEnvelopingAlgebra.rootVectorF`: the root vectors of a word.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.rootVectorE_cons_succ`,
  `TauCeti.QuantizedEnvelopingAlgebra.rootVectorF_cons_succ`: the recursion on the word.
* `TauCeti.QuantizedEnvelopingAlgebra.rootVectorE_mem_gradedPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.rootVectorF_mem_gradedPiece`: the degrees.
* `TauCeti.QuantizedEnvelopingAlgebra.k_mul_rootVectorE_mul_k_neg`,
  `TauCeti.QuantizedEnvelopingAlgebra.k_mul_rootVectorF_mul_k_neg`: conjugation by the torus.
* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_rootVectorE`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_rootVectorF`: the root vectors along a
  reduced word are linearly independent.
* `rootVectorE_mul_rootVectorF_sub`,
  `quantumDividedPower_rootVectorE_mul_quantumDividedPower_rootVectorF`: the commutation formulas
  for opposite roots.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 40.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups over arbitrary roots of
  unity*, Definition 3.4, <https://arxiv.org/abs/1406.0865>.
-/

public section

open Finset
open Finsupp (linearCombination)

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The **root vector** `E_{β_{k+1}} = T_{i₁} ⋯ T_{i_k} E_{i_{k+1}}` of a word `i₁ … i_N`, of degree
`(D.rootSeq ω)[k]`. -/
noncomputable def rootVectorE (ω : List ι) (k : Fin ω.length) : QuantizedEnvelopingAlgebra D q :=
  ((ω.take k).map (braidOperator hgen)).prod (e D q ω[k])

/-- The **root vector** `F_{β_{k+1}} = T_{i₁} ⋯ T_{i_k} F_{i_{k+1}}` of a word `i₁ … i_N`, of degree
`-(D.rootSeq ω)[k]`. -/
noncomputable def rootVectorF (ω : List ι) (k : Fin ω.length) : QuantizedEnvelopingAlgebra D q :=
  ((ω.take k).map (braidOperator hgen)).prod (f D q ω[k])

theorem rootVectorE_def (ω : List ι) (k : Fin ω.length) :
    rootVectorE hgen ω k = ((ω.take k).map (braidOperator hgen)).prod (e D q ω[k]) := (rfl)

theorem rootVectorF_def (ω : List ι) (k : Fin ω.length) :
    rootVectorF hgen ω k = ((ω.take k).map (braidOperator hgen)).prod (f D q ω[k]) := (rfl)

/-- The first root vector of a word is the generator `E_{i₁}`. -/
@[simp]
theorem rootVectorE_cons_zero (i : ι) (ω : List ι) :
    rootVectorE hgen (i :: ω) (0 : Fin (ω.length + 1)) = e D q i := by
  simp [rootVectorE_def]

/-- The first root vector of a word is the generator `F_{i₁}`. -/
@[simp]
theorem rootVectorF_cons_zero (i : ι) (ω : List ι) :
    rootVectorF hgen (i :: ω) (0 : Fin (ω.length + 1)) = f D q i := by
  simp [rootVectorF_def]

/-- Prepending `i` to the word applies `Tᵢ` to its root vectors `E_β`. -/
@[simp]
theorem rootVectorE_cons_succ (i : ι) (ω : List ι) (k : Fin ω.length) :
    rootVectorE hgen (i :: ω) k.succ = braidOperator hgen i (rootVectorE hgen ω k) := by
  simp [rootVectorE_def]

/-- Prepending `i` to the word applies `Tᵢ` to its root vectors `F_β`. -/
@[simp]
theorem rootVectorF_cons_succ (i : ι) (ω : List ι) (k : Fin ω.length) :
    rootVectorF hgen (i :: ω) k.succ = braidOperator hgen i (rootVectorF hgen ω k) := by
  simp [rootVectorF_def]

variable (ω : List ι) (k : Fin ω.length)

/-! ### Degrees -/

/-- **`E_{β_k}` is homogeneous of degree `β_k`.** The degree is an element `c` of the root lattice
`ι →₀ ℤ`, the coordinates of `β_k` in the simple roots; they exist by
`TauCeti.CartanDatum.linearCombination_root_prod_rootLatticeReflection_take`. -/
theorem rootVectorE_mem_gradedPiece {c : ι →₀ ℤ}
    (hc : linearCombination ℤ D.root c = (D.rootSeq ω)[k]'(by simp)) :
    rootVectorE hgen ω k ∈ gradedPiece D q c := by
  rw [D.eq_prod_rootLatticeReflection_take_of_linearCombination_root_eq ω k k.isLt hc,
    rootVectorE_def]
  exact list_prod_map_braidOperator_mem_gradedPiece hgen _ (e_mem_gradedPiece _)

/-- **`F_{β_k}` is homogeneous of degree `-β_k`**, for the coordinates `c` of `β_k` in the simple
roots. -/
theorem rootVectorF_mem_gradedPiece {c : ι →₀ ℤ}
    (hc : linearCombination ℤ D.root c = (D.rootSeq ω)[k]'(by simp)) :
    rootVectorF hgen ω k ∈ gradedPiece D q (-c) := by
  rw [D.eq_prod_rootLatticeReflection_take_of_linearCombination_root_eq ω k k.isLt hc,
    rootVectorF_def, ← map_neg]
  exact list_prod_map_braidOperator_mem_gradedPiece hgen _ (f_mem_gradedPiece _)

/-- `E_{β_k}` is homogeneous of degree `D.rootSeqDegree ω k`. -/
theorem rootVectorE_mem_gradedPiece_rootSeqDegree :
    rootVectorE hgen ω k ∈ gradedPiece D q (D.rootSeqDegree ω k) :=
  rootVectorE_mem_gradedPiece hgen ω k (D.linearCombination_root_rootSeqDegree ω k)

/-- `F_{β_k}` is homogeneous of degree `-D.rootSeqDegree ω k`. -/
theorem rootVectorF_mem_gradedPiece_rootSeqDegree :
    rootVectorF hgen ω k ∈ gradedPiece D q (-D.rootSeqDegree ω k) :=
  rootVectorF_mem_gradedPiece hgen ω k (D.linearCombination_root_rootSeqDegree ω k)

/-- `K_y E_{β_k} K_{-y} = q^⟨β_k, y⟩ E_{β_k}`. -/
theorem k_mul_rootVectorE_mul_k_neg (y : Y) :
    QuantizedEnvelopingAlgebra.k D q y * rootVectorE hgen ω k *
      QuantizedEnvelopingAlgebra.k D q (-y) =
        q ^ D.pairing ((D.rootSeq ω)[k]'(by simp)) y • rootVectorE hgen ω k := by
  have h := D.linearCombination_root_prod_rootLatticeReflection_take ω k k.isLt
  rw [k_mul_mul_k_neg_of_mem_gradedPiece y (rootVectorE_mem_gradedPiece hgen ω k h), h,
    Fin.getElem_fin]

/-- `K_y F_{β_k} K_{-y} = q^(-⟨β_k, y⟩) F_{β_k}`. -/
theorem k_mul_rootVectorF_mul_k_neg (y : Y) :
    QuantizedEnvelopingAlgebra.k D q y * rootVectorF hgen ω k *
      QuantizedEnvelopingAlgebra.k D q (-y) =
        q ^ (-D.pairing ((D.rootSeq ω)[k]'(by simp)) y) • rootVectorF hgen ω k := by
  have h := D.linearCombination_root_prod_rootLatticeReflection_take ω k k.isLt
  rw [k_mul_mul_k_neg_of_mem_gradedPiece y (rootVectorF_mem_gradedPiece hgen ω k h), map_neg, h,
    map_neg, LinearMap.neg_apply, Fin.getElem_fin]

/-! ### Linear independence -/

/-- The positive root vector at each position is nonzero. -/
@[simp]
theorem rootVectorE_ne_zero : rootVectorE hgen ω k ≠ 0 := by
  rw [rootVectorE_def, map_ne_zero_iff]
  · exact e_ne_zero D (hgen ω[k]).of_pow.ne_zero _
  · exact ((ω.take k).map (braidOperator hgen)).prod.injective

/-- The negative root vector at each position is nonzero. -/
@[simp]
theorem rootVectorF_ne_zero : rootVectorF hgen ω k ≠ 0 := by
  rw [rootVectorF_def, map_ne_zero_iff]
  · exact f_ne_zero D (hgen ω[k]).of_pow.ne_zero _
  · exact ((ω.take k).map (braidOperator hgen)).prod.injective

/-- The positive root vectors along a reduced word are linearly independent. -/
theorem linearIndependent_rootVectorE {ω : List ι} (hw : D.weylCoxeterSystem.IsReduced ω) :
    LinearIndependent K (rootVectorE hgen ω) :=
  iSupIndep.linearIndependent _ ((isInternal_gradedPiece D q).submodule_iSupIndep.comp
    (D.rootSeqDegree_injective hw)) (rootVectorE_mem_gradedPiece_rootSeqDegree hgen ω)
    (rootVectorE_ne_zero hgen ω)

/-- The negative root vectors along a reduced word are linearly independent. -/
theorem linearIndependent_rootVectorF {ω : List ι} (hw : D.weylCoxeterSystem.IsReduced ω) :
    LinearIndependent K (rootVectorF hgen ω) :=
  iSupIndep.linearIndependent _ ((isInternal_gradedPiece D q).submodule_iSupIndep.comp
    (neg_injective.comp (D.rootSeqDegree_injective hw)))
    (rootVectorF_mem_gradedPiece_rootSeqDegree hgen ω) (rootVectorF_ne_zero hgen ω)

/-! ### Opposite roots -/

/-- **The commutator of opposite root vectors**: with `d = d_{i_k}` and
`y_k = s_{i₁} ⋯ s_{i_{k-1}} (d h_{i_k})`,
`E_{β_k} F_{β_k} - F_{β_k} E_{β_k} = (K_{y_k} - K_{-y_k}) / (q^d - q^(-d))`. -/
theorem rootVectorE_mul_rootVectorF_sub :
    rootVectorE hgen ω k * rootVectorF hgen ω k - rootVectorF hgen ω k * rootVectorE hgen ω k =
      (q ^ D.symmetrizer ω[k] - (q ^ D.symmetrizer ω[k])⁻¹)⁻¹ •
        (QuantizedEnvelopingAlgebra.k D q
            (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])) -
          QuantizedEnvelopingAlgebra.k D q
            (-((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k]))) := by
  simpa only [rootVectorE_def, rootVectorF_def, map_sub, map_mul, map_smul, map_neg, simpleK_def,
    simpleKInv_def, list_prod_map_k (braidOperator_generator hgen)] using
      congrArg ((ω.take k).map (braidOperator hgen)).prod (e_mul_f_sub_f_mul_e_self D q ω[k])

/-- The commutator of opposite root vectors, with the toral direction written as the linear
combination of the simple toral directions given by the root degree. -/
theorem rootVectorE_mul_rootVectorF_sub_rootVectorF_mul_rootVectorE :
    rootVectorE hgen ω k * rootVectorF hgen ω k - rootVectorF hgen ω k * rootVectorE hgen ω k =
      (q ^ D.symmetrizer ω[k] - (q ^ D.symmetrizer ω[k])⁻¹)⁻¹ •
        (QuantizedEnvelopingAlgebra.k D q
            (linearCombination ℤ D.simpleTorus (D.rootSeqDegree ω k)) -
          QuantizedEnvelopingAlgebra.k D q
            (-linearCombination ℤ D.simpleTorus (D.rootSeqDegree ω k))) := by
  rw [D.linearCombination_simpleTorus_rootSeqDegree, rootVectorE_mul_rootVectorF_sub]

/-- The divided power of a positive root vector is the prefix braid translate of the simple
divided power at that position. -/
theorem quantumDividedPower_rootVectorE (t : K) (n : ℕ) :
    quantumDividedPower t (rootVectorE hgen ω k) n =
      ((ω.take k).map (braidOperator hgen)).prod (quantumDividedPower t (e D q ω[k]) n) := by
  rw [rootVectorE_def, map_quantumDividedPower]

/-- The divided power of a negative root vector is the prefix braid translate of the simple
divided power at that position. -/
theorem quantumDividedPower_rootVectorF (t : K) (n : ℕ) :
    quantumDividedPower t (rootVectorF hgen ω k) n =
      ((ω.take k).map (braidOperator hgen)).prod (quantumDividedPower t (f D q ω[k]) n) := by
  rw [rootVectorF_def, map_quantumDividedPower]

/-- **Lusztig's commutation formula for opposite root vectors**: with divided powers and toral
binomials in `q^d` for `d = d_{i_k}`, and `y_k = s_{i₁} ⋯ s_{i_{k-1}} (d h_{i_k})`,
`E_{β_k}^(a) F_{β_k}^(b) = ∑_{t ≤ min a b} F_{β_k}^(b-t) [K_{y_k}; 2t-a-b choose t] E_{β_k}^(a-t)`.
-/
theorem quantumDividedPower_rootVectorE_mul_quantumDividedPower_rootVectorF (a b : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω k) a *
        quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω k) b =
      ∑ t ∈ range (min a b + 1),
        quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorF hgen ω k) (b - t) *
          toralBinomial D q (q ^ D.symmetrizer ω[k])
            (((ω.take k).map D.coreflection).prod (D.simpleTorus ω[k])) (2 * t - a - b) t *
          quantumDividedPower (q ^ D.symmetrizer ω[k]) (rootVectorE hgen ω k) (a - t) := by
  have hV (c : ℤ) (t : ℕ) := map_toralBinomial_of_map_k
    (((ω.take k).map (braidOperator hgen)).prod :
      QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D q)
    (list_prod_map_k (braidOperator_generator hgen) (ω.take k) (D.simpleTorus ω[k]))
    (q ^ D.symmetrizer ω[k]) c t
  simp only [AlgEquiv.toAlgHom_apply] at hV
  simpa only [rootVectorE_def, rootVectorF_def, map_sum, map_mul, map_quantumDividedPower, hV] using
    congrArg ((ω.take k).map (braidOperator hgen)).prod
      (quantumDividedPower_e_mul_quantumDividedPower_f (D := D) (q := q) ω[k] a b
        (quantumFactorial_ne_zero (hgen _) _))

end QuantizedEnvelopingAlgebra

end TauCeti
