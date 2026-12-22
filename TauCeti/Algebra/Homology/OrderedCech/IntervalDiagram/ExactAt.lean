/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.ExactAt
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram

/-!
# Exactness of the flag total of an interval diagram in a given degree

Let `A` be an interval diagram of chain complexes on a finite poset `S`, with values in an abelian
category. Its flag total `Tot A` (`TauCeti.IntervalDiagram.total`) is the total complex of the flag
bicomplex, whose column `p` is the coproduct of the `A[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ`. A
flag with `p + 1` vertices raises the degree by `p`, so its summand `A[s₀, sₚ]` contributes to the
degree `n` of the total through its own degree `n - p`.

This file shows that the total is exact in degree `n` as soon as, for every flag `s` with at most
`n + 1` vertices, the value `A[s₀, sₚ]` on the interval it spans is exact in the complementary
degree `n + 1 - #s` (`TauCeti.IntervalDiagram.exactAt_total`). The flag bicomplex has only finitely
many nonzero columns, each a finite coproduct, so this is the vanishing of the first page of the
spectral sequence of the column filtration along the diagonal of total degree `n`
(`HomologicalComplex₂.exactAt_total_of_rows`, applied to the flipped bicomplex).

In particular, a lower bound on the degrees in which every value of `A` has homology passes to the
total unchanged, and an upper bound passes to the total raised by at most the length of the
longest flag. Read in cochain degrees `N - •` through `ComplexShape.embeddingUpIntLE N`, where a
flag with `p + 1` vertices lowers the cochain degree by `p`, the total is exact in a cochain
degree `i` as soon as the value on every flag `s` is exact in the cochain degree `i + #s - 1`
(`TauCeti.IntervalDiagram.exactAt_extend_total`). So the vanishing of the cohomology of the
values in positive cochain degrees passes to the total unchanged, and a lower bound on their
cohomological degrees passes to the total lowered by at most the length of the longest flag.
These are the two degree bounds that make a total of pure homotopy K-sheaves pure away from its
stalk cohomology in negative degrees
(`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.7 (interval
  diagrams, Definition A.7.2) and Appendix A.8 (Lemma A.8.2, pure gluing).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S] [Finite S] {D : Type u} [Category.{v} D] [Abelian D]
  [HasCoproducts.{w} D]

/-- The column `p` of the flag complex of an interval diagram of chain complexes is exact in
degree `q` when the value on every flag with `p + 1` vertices is: it is a finite coproduct of
these values, and homology preserves finite coproducts. -/
private lemma exactAt_flagComplex_X (A : IntervalDiagram S (ChainComplex D ℕ)) {p q : ℕ}
    (hA : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s), #s = p + 1 →
      (A.obj (op (flagInterval hs))).ExactAt q) :
    (A.flagComplex.X p).ExactAt q := by
  have := Fintype.ofFinite (LinearExtension S)
  have hc := isColimitOfPreserves (HomologicalComplex.homologyFunctor D _ q)
    (A.isColimitFlagComplexCofan p)
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 <|
    (IsZero.iff_id_eq_zero _).2 <| hc.hom_ext fun j ↦ ?_
  exact (hA _ j.as.property.1 j.as.property.2).isZero_homology.eq_of_src _ _

/-- **Exactness of the flag total in a given degree.** Let `A` be an interval diagram of chain
complexes on a finite poset `S`. If, for every flag `s` of `S` with at most `n + 1` vertices, the
value of `A` on the interval spanned by `s` is exact in degree `n + 1 - #s`, then the total of `A`
is exact in degree `n`. -/
theorem exactAt_total (A : IntervalDiagram S (ChainComplex D ℕ)) (n : ℕ)
    (hA : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s), #s ≤ n + 1 →
      (A.obj (op (flagInterval hs))).ExactAt (n + 1 - #s)) :
    A.total.ExactAt n := by
  refine HomologicalComplex.ExactAt.of_iso ?_ ((totalFunctorIsoFlip S D).app A).symm
  -- The row `q` of the flipped flag bicomplex is the column `q` of the flag complex.
  refine HomologicalComplex₂.exactAt_total_of_rows _ n fun p q hpq ↦ ?_
  exact exactAt_flagComplex_X A fun s hs hs' ↦ by
    simpa [hs', ← hpq] using hA s hs (by omega)

/-- **Exactness of the flag total in a given cochain degree.** Let `A` be an interval diagram of
chain complexes on a finite poset `S`, read in cochain degrees `N - •`. If, for every flag `s` of
`S`, the value of `A` on the interval spanned by `s` is exact in the cochain degree `i + #s - 1`,
then the total of `A` is exact in the cochain degree `i`. -/
theorem exactAt_extend_total (A : IntervalDiagram S (ChainComplex D ℕ)) (N i : ℤ)
    (hA : ∀ (s : Finset (LinearExtension S)) (hs : IsFlag s),
      ((A.obj (op (flagInterval hs))).extend (ComplexShape.embeddingUpIntLE N)).ExactAt
        (i + #s - 1)) :
    (A.total.extend (ComplexShape.embeddingUpIntLE N)).ExactAt i := by
  refine (HomologicalComplex.extend_exactAt_iff_forall _ _ i).2 fun n hn ↦
    exactAt_total A n fun s hs hsn ↦ ?_
  refine (HomologicalComplex.extend_exactAt_iff _ _ ?_).1 (hA s hs)
  simp only [ComplexShape.embeddingUpIntLE_f] at hn ⊢
  omega

end TauCeti.IntervalDiagram
