/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.SpecialLinear
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick

/-!
# Complete reducibility of the rational representations of `SL n ℂ`

Every rational representation of `SL n ℂ` is completely reducible. This follows from the complete
reducibility of the rational representations of `GL n ℂ`, that is, from Weyl's unitarian trick
(`TauCeti.IsRationalRep.isSemisimpleRepresentation`).

A rational representation `ρ` of `SL n ℂ` is the sum of its parts of central weight `a`, on which
the determinant-one scalar matrices act by `z ↦ z ^ a`
(`Representation.iSup_toSubmodule_centralWeightSubrepresentation`). Each part extends to a rational
representation of `GL n ℂ` with the same invariant subspaces
(`TauCeti.IsRationalSLRep.isRationalRep_extendToGL`,
`Representation.isSemisimpleRepresentation_extendToGL_iff`), so it is completely reducible, and a
sum of completely reducible subrepresentations is completely reducible.

Together with the classification of the irreducible rational representations of `SL n ℂ`
(`TauCeti.IsRationalSLRep.existsUnique_nonempty_equiv_weylSLRepOfShape`), this describes every
rational representation of `SL n ℂ` as a direct sum of restrictions of Weyl modules.

## Main results

* `TauCeti.IsRationalSLRep.isSemisimpleRepresentation`: **every rational representation of
  `SL n ℂ` is completely reducible.**

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Chapter 7, Appendix 2,
  Theorem A2.5(d), p. 445.
* The argument, by extension to `GL n ℂ`, is that of `exists_isInternal_restrictSL` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CompleteReducibilitySL.lean`, by Colin
  Defant (Apache-2.0). There the whole representation is extended at once; here each part of
  central weight `a` is extended separately.
-/

public section

namespace TauCeti

/-- **Every rational representation of `SL n ℂ` is completely reducible.** The rank `n` may be
zero, where the group is trivial. -/
theorem IsRationalSLRep.isSemisimpleRepresentation {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W}
    (h : IsRationalSLRep ρ) : ρ.IsSemisimpleRepresentation := by
  refine Representation.isSemisimpleRepresentation_of_iSup_eq_top (fun a => ?_)
    ρ.iSup_toSubmodule_centralWeightSubrepresentation
  have hrat : IsRationalSLRep (ρ.centralWeightSubrepresentation a).toRepresentation :=
    h.of_injective _ (ρ.centralWeightSubrepresentation a).subtype_injective
  have hscalar (s : Matrix.SpecialLinearGroup (Fin n) ℂ) (z : ℂˣ)
      (hs : Matrix.SpecialLinearGroup.toGL s = Matrix.GeneralLinearGroup.scalar (Fin n) z)
      (v : (ρ.centralWeightSubrepresentation a).toSubmodule) :
      (ρ.centralWeightSubrepresentation a).toRepresentation s v = ((z ^ a : ℂˣ) : ℂ) • v :=
    Subtype.ext (Representation.mem_centralWeightSubrepresentation.mp v.property s z hs)
  rw [← Representation.isSemisimpleRepresentation_extendToGL_iff _ a hscalar]
  exact (hrat.isRationalRep_extendToGL a hscalar).isSemisimpleRepresentation

end TauCeti
