/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Over
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying.AddAction

/-!
# `[pt/𝔾_a] = B𝔾_a` on the big fppf site

Let `S` be a scheme and `𝔾_a` the additive group of the affine line `𝔸¹_S`, an additive group
object of schemes over `S`. For its action on the terminal `S`-scheme, necessarily trivial, the fppf
quotient stack `Over.addActionQuotient 𝔾_a S` is equivalent to the classifying stack `B𝔾_a` of the
fppf sheaf of groups of points of `𝔾_a`
(`TauCeti.AdditiveLineQuotientExample.equivalence`), an instance of
`TauCeti.CategoryTheory.AddModObj.actionGroupoid.quotientEquivalenceClassifying`. Over an
`S`-scheme `T`, the automorphisms of the trivial torsor in `B𝔾_a` are the global functions on `T`,
with composition corresponding to addition
(`TauCeti.AdditiveLineQuotientExample.endTrivialEquiv`).

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans AddMonObj CommRingObj

universe u

namespace TauCeti.AdditiveLineQuotientExample

variable {S : Scheme.{u}}

/-- **`[pt/𝔾_a] = B𝔾_a` on the big fppf site.** For an action of the additive group of the affine
line over `S` on a terminal `S`-scheme `P`, the fppf quotient stack `[P/𝔾_a]` is equivalent to the
classifying stack of the fppf sheaf of groups of points of `𝔾_a`. -/
def equivalence {P : Over S} [AddModObj (𝔸(PUnit.{u + 1}; S).asOver S) P] (hP : IsTerminal P) :
    Bicategory.Equivalence (Over.addActionQuotient (𝔸(PUnit.{u + 1}; S).asOver S) P)
      (Stack.classifying (Scheme.fppfTopology.over S)
        ((Scheme.fppfTopology.over S).yonedaAddGrpObjToGrp (𝔸(PUnit.{u + 1}; S).asOver S))) :=
  CategoryTheory.AddModObj.actionGroupoid.quotientEquivalenceClassifying _ _ hP

/-- **The automorphisms of the trivial `𝔾_a`-torsor.** Over an `S`-scheme `T`, the endomorphisms
of the trivial torsor in `B𝔾_a`, with the multiplication `φ * ψ = ψ ≫ φ`, form the additive group
of global functions on `T`, written multiplicatively. -/
def endTrivialEquiv (T : Over S) :
    End (Stack.classifying.trivial (Scheme.fppfTopology.over S)
        ((Scheme.fppfTopology.over S).yonedaAddGrpObjToGrp (𝔸(PUnit.{u + 1}; S).asOver S)) T) ≃*
      Multiplicative Γ(T.left, ⊤) :=
  (Stack.classifying.endTrivialEquiv _ _ T).trans <|
    (GrothendieckTopology.yonedaAddGrpObjToGrpObjEquiv _ _).trans <|
      AddEquiv.toMultiplicative <|
        (AffineSpace.homAsOverRingEquiv (n := PUnit.{u + 1}) T).toAddEquiv.trans
          (AddEquiv.funUnique PUnit.{u + 1} Γ(T.left, ⊤))

end TauCeti.AdditiveLineQuotientExample
