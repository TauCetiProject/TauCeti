/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.ChevalleyInvolution
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RootVector
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# Words in the braid operators that send one raising generator to another

Let `T` be a word in Lusztig's braid operators on `U = QuantizedEnvelopingAlgebra D q`, for generic
`qₖ`, and suppose that `T Eᵢ = E_y`. Then `T Fᵢ = F_y` and `dᵢ = d_y`.

The elements `T Eᵢ` and `T Fᵢ` are the last root vectors of the word followed by `i`. The degree of
`T Eᵢ = E_y` is the simple root of `y`. This degree determines the symmetrizer, so `dᵢ = d_y`, and
the commutator of `T Eᵢ` and `T Fᵢ`, which is that of `E_y` and `F_y`. The word commutes with the
Chevalley involution up to a scalar, so `T Fᵢ = a F_y`, and comparing the commutators gives `a = 1`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.list_prod_map_braidOperator_f_eq_of_e_eq`: `T Fᵢ = F_y`.
* `TauCeti.QuantizedEnvelopingAlgebra.symmetrizer_eq_of_list_prod_map_braidOperator_e_eq`:
  `dᵢ = d_y`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 37 and 39.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {w : List ι} {i y : ι}

private theorem f_eq_and_symmetrizer_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    (w.map (braidOperator hgen)).prod (f D q i) = f D q y ∧ D.symmetrizer i = D.symmetrizer y := by
  obtain ⟨a, -, hω⟩ :=
    exists_list_prod_map_braidOperator_chevalleyInvolution hgen w (Finsupp.single i 1)
  have hf : (w.map (braidOperator hgen)).prod (f D q i) = a • f D q y := by
    simpa only [chevalleyInvolution_e, he] using hω _ (e_mem_gradedPiece i)
  -- The images of `Eᵢ` and `Fᵢ` are the root vectors at the last position of `w ++ [i]`.
  let p : Fin (w ++ [i]).length := ⟨w.length, by simp⟩
  have hi : (w ++ [i])[p] = i := by simp [p]
  have hE : rootVectorE hgen (w ++ [i]) p = e D q y := by simpa [rootVectorE_def, p] using he
  have hF : rootVectorF hgen (w ++ [i]) p = a • f D q y := by simpa [rootVectorF_def, p] using hf
  have hdeg : D.rootSeqDegree (w ++ [i]) p = Finsupp.single y 1 :=
    DirectSum.degree_eq_of_mem_mem (gradedPiece D q)
      (hE ▸ rootVectorE_mem_gradedPiece_rootSeqDegree hgen (w ++ [i]) p) (e_mem_gradedPiece y)
      (e_ne_zero D (hgen i).of_pow.ne_zero y)
  have hd : D.symmetrizer i = D.symmetrizer y := by
    have h := D.pairing_rootSeqDegree (w ++ [i]) p
    rw [hdeg, hi, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, D.pairing_root_simpleTorus_self] at h
    omega
  have hc := rootVectorE_mul_rootVectorF_sub_rootVectorF_mul_rootVectorE hgen (w ++ [i]) p
  rw [hE, hF, hdeg, hi, hd, Finsupp.linearCombination_single, one_smul, ← simpleK_def,
    ← simpleKInv_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, e_mul_f_sub_f_mul_e_self,
    smul_smul] at hc
  have ha := smul_left_injective K (simpleK_sub_simpleKInv_ne_zero D q y) hc
  rw [mul_eq_right₀ (inv_ne_zero (hgen y).sub_inv_ne_zero)] at ha
  exact ⟨by rw [hf, ha, one_smul], hd⟩

/-- **A word in the braid operators that sends `Eᵢ` to `E_y` sends `Fᵢ` to `F_y`**, for every `qₖ`
generic. -/
theorem list_prod_map_braidOperator_f_eq_of_e_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    (w.map (braidOperator hgen)).prod (f D q i) = f D q y :=
  (f_eq_and_symmetrizer_eq hgen he).1

/-- If a word in the braid operators sends `Eᵢ` to `E_y`, then `dᵢ = d_y`, for every `qₖ`
generic. -/
theorem symmetrizer_eq_of_list_prod_map_braidOperator_e_eq
    (he : (w.map (braidOperator hgen)).prod (e D q i) = e D q y) :
    D.symmetrizer i = D.symmetrizer y :=
  (f_eq_and_symmetrizer_eq hgen he).2

end TauCeti.QuantizedEnvelopingAlgebra
