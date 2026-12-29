/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.RootSequence
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Relation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# Quantum root vectors along words

At position `p` of a word, apply the braid operators of the preceding letters to the
positive and negative simple generators at `p`. For a reduced word these vectors have degrees
given by its positive root sequence and its negative, respectively. The position is part of
the construction: different reduced words can give different vectors of the same degree.

## References

* G. Lusztig, *Introduction to Quantum Groups*, §40.2.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups over arbitrary roots of
  unity*, Definition 3.4, <https://arxiv.org/abs/1406.0865>.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Field K]
  {D : CartanDatum ι X Y} {q : K}
  (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The positive root vector at position `p` of a word. For a reduced word its degree is the
corresponding positive root. -/
noncomputable def rootVectorE (w : List ι) (p : Fin w.length) : QuantizedEnvelopingAlgebra D q :=
  ((w.take p).map (braidOperator hgen)).prod (e D q w[p])

/-- The negative root vector at position `p` of a word, formed from the negative generator
at that position. -/
noncomputable def rootVectorF (w : List ι) (p : Fin w.length) : QuantizedEnvelopingAlgebra D q :=
  ((w.take p).map (braidOperator hgen)).prod (f D q w[p])

/-- The positive root vector is the image of the simple generator under the prefix braid word. -/
theorem rootVectorE_def (w : List ι) (p : Fin w.length) :
    rootVectorE hgen w p = ((w.take p).map (braidOperator hgen)).prod (e D q w[p]) := (rfl)

/-- The negative root vector is the image of the simple generator under the prefix braid word. -/
theorem rootVectorF_def (w : List ι) (p : Fin w.length) :
    rootVectorF hgen w p = ((w.take p).map (braidOperator hgen)).prod (f D q w[p]) := (rfl)

/-- The first position gives the corresponding simple generator. -/
@[simp]
theorem rootVectorE_cons_zero (i : ι) (w : List ι) :
    rootVectorE hgen (i :: w) 0 = e D q i := by
  simp [rootVectorE_def]

/-- The first position gives the corresponding simple generator. -/
@[simp]
theorem rootVectorF_cons_zero (i : ι) (w : List ι) :
    rootVectorF hgen (i :: w) 0 = f D q i := by
  simp [rootVectorF_def]

/-- The vector at a successor position is the first braid operator applied to the vector
in the tail. -/
@[simp]
theorem rootVectorE_cons_succ (i : ι) (w : List ι) (p : Fin w.length) :
    rootVectorE hgen (i :: w) p.succ = braidOperator hgen i (rootVectorE hgen w p) := by
  simp [rootVectorE_def, List.take_succ_cons]

/-- The vector at a successor position is the first braid operator applied to the vector
in the tail. -/
@[simp]
theorem rootVectorF_cons_succ (i : ι) (w : List ι) (p : Fin w.length) :
    rootVectorF hgen (i :: w) p.succ = braidOperator hgen i (rootVectorF hgen w p) := by
  simp [rootVectorF_def, List.take_succ_cons]

/-- The positive root vector is homogeneous of the reflected root degree. -/
theorem rootVectorE_mem_gradedPiece (w : List ι) (p : Fin w.length) :
    rootVectorE hgen w p ∈ gradedPiece D q
      (D.rootSeqDegree w p) := by
  rw [rootVectorE_def, D.rootSeqDegree_def]
  exact list_prod_map_braidOperator_mem_gradedPiece hgen _ (e_mem_gradedPiece _)

/-- The negative root vector is homogeneous of the opposite reflected root degree. -/
theorem rootVectorF_mem_gradedPiece (w : List ι) (p : Fin w.length) :
    rootVectorF hgen w p ∈ gradedPiece D q
      (-D.rootSeqDegree w p) := by
  rw [rootVectorF_def, D.rootSeqDegree_def, ← map_neg]
  exact list_prod_map_braidOperator_mem_gradedPiece hgen _ (f_mem_gradedPiece _)

/-- The divided power of a positive root vector is the prefix braid translate of the simple
divided power at that position. -/
theorem quantumDividedPower_rootVectorE (w : List ι) (p : Fin w.length) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer w[p]) (rootVectorE hgen w p) n =
      ((w.take p).map (braidOperator hgen)).prod
        (quantumDividedPower (q ^ D.symmetrizer w[p]) (e D q w[p]) n) := by
  rw [rootVectorE_def, map_quantumDividedPower]

/-- The divided power of a negative root vector is the prefix braid translate of the simple
divided power at that position. -/
theorem quantumDividedPower_rootVectorF (w : List ι) (p : Fin w.length) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer w[p]) (rootVectorF hgen w p) n =
      ((w.take p).map (braidOperator hgen)).prod
        (quantumDividedPower (q ^ D.symmetrizer w[p]) (f D q w[p]) n) := by
  rw [rootVectorF_def, map_quantumDividedPower]

/-- The positive root vector at each position is nonzero. -/
@[simp]
theorem rootVectorE_ne_zero (w : List ι) (p : Fin w.length) : rootVectorE hgen w p ≠ 0 := by
  rw [rootVectorE_def, map_ne_zero_iff]
  · exact e_ne_zero D (hgen w[p]).of_pow.ne_zero _
  · exact ((w.take p).map (braidOperator hgen)).prod.injective

/-- The negative root vector at each position is nonzero. -/
@[simp]
theorem rootVectorF_ne_zero (w : List ι) (p : Fin w.length) : rootVectorF hgen w p ≠ 0 := by
  rw [rootVectorF_def, map_ne_zero_iff]
  · exact f_ne_zero D (hgen w[p]).of_pow.ne_zero _
  · exact ((w.take p).map (braidOperator hgen)).prod.injective

/-- The positive root vectors along a reduced word are linearly independent. -/
theorem linearIndependent_rootVectorE {w : List ι} (hw : D.weylCoxeterSystem.IsReduced w) :
    LinearIndependent K (rootVectorE hgen w) :=
  iSupIndep.linearIndependent _ ((isInternal_gradedPiece D q).submodule_iSupIndep.comp
    (D.rootSeqDegree_injective hw)) (rootVectorE_mem_gradedPiece hgen w)
    (rootVectorE_ne_zero hgen w)

/-- The negative root vectors along a reduced word are linearly independent. -/
theorem linearIndependent_rootVectorF {w : List ι} (hw : D.weylCoxeterSystem.IsReduced w) :
    LinearIndependent K (rootVectorF hgen w) :=
  iSupIndep.linearIndependent _ ((isInternal_gradedPiece D q).submodule_iSupIndep.comp
    (neg_injective.comp (D.rootSeqDegree_injective hw))) (rootVectorF_mem_gradedPiece hgen w)
    (rootVectorF_ne_zero hgen w)

/-- The positive and negative root vectors at a common position satisfy the diagonal
commutator relation with toral direction given by the reflected simple toral direction. -/
theorem rootVectorE_mul_rootVectorF_sub_rootVectorF_mul_rootVectorE
    (w : List ι) (p : Fin w.length) :
    rootVectorE hgen w p * rootVectorF hgen w p -
        rootVectorF hgen w p * rootVectorE hgen w p =
      (q ^ D.symmetrizer w[p] - (q ^ D.symmetrizer w[p])⁻¹)⁻¹ •
        (k D q (Finsupp.linearCombination ℤ D.simpleTorus (D.rootSeqDegree w p)) -
          k D q (-Finsupp.linearCombination ℤ D.simpleTorus (D.rootSeqDegree w p))) := by
  rw [D.linearCombination_simpleTorus_rootSeqDegree]
  simpa only [rootVectorE_def, rootVectorF_def, map_mul, map_sub, map_smul, simpleK_def,
    simpleKInv_def, list_prod_map_k (braidOperator_generator hgen), map_neg] using
      congrArg ((w.take p).map (braidOperator hgen)).prod (e_mul_f_sub_f_mul_e_self D q w[p])

end TauCeti.QuantizedEnvelopingAlgebra
