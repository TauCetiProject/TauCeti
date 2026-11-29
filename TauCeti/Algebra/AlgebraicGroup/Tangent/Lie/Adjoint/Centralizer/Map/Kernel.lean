/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.Basic

/-!
# Kernels of maps between centralizers of Lie algebra elements

For a morphism `f : H ⟶ K` of commutative Hopf algebras over a field `k` such that both `H` and
`K` have finite-dimensional cotangent spaces (`[Module.Finite k (Bialgebra.CotangentSpace k _)]`,
for which `Algebra.FiniteType k _` suffices) and an element `x` of the Lie algebra of `Spec K`,
the scheme-theoretic kernel of the induced centralizer morphism `C_K(x) → C_H(df(x))` is
canonically isomorphic to the scheme-theoretic intersection `ker(f) ∩ C_K(x)` in `Spec K` (cut
out by `CommHopfAlgCat.kernelHopfIdeal f ⊔ centralizerHopfIdeal K x`), compatibly with the closed
immersions into `C_K(x)`. When `ker(f) ⊆ C_K(x)`, this specializes to `ker(f)`.

## Main declarations

* `CommHopfAlgCat.Hom.kernelCentralizerMapIso`: canonical isomorphism
  `ker(f) ∩ C_K(x) ≅ ker(C_K(x) → C_H(df(x)))`, with compatibility law
  `quotientMapOfLe_comp_kernelCentralizerMapIso_hom`.
* `CommHopfAlgCat.Hom.kernelCentralizerMapIsoOfLe`: specialization to
  `ker(f) ≅ ker(C_K(x) → C_H(df(x)))` when
  `centralizerHopfIdeal K x ≤ CommHopfAlgCat.kernelHopfIdeal f`, with compatibility law
  `quotientMapOfLe_comp_kernelCentralizerMapIsoOfLe_hom`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §1.3.
-/

public section

open CategoryTheory TauCeti Derivation

universe u

namespace CommHopfAlgCat.Hom

variable {k : Type u} [Field k] {H K : CommHopfAlgCat.{u} k}
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Finite k (Bialgebra.CotangentSpace k K)]

/-- The scheme-theoretic kernel of `C_K(x) → C_H(df(x))` is canonically isomorphic to the
intersection `ker(f) ∩ C_K(x)` in `Spec K` (cut out by
`kernelHopfIdeal f ⊔ centralizerHopfIdeal K x`). -/
noncomputable def kernelCentralizerMapIso (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    CommHopfAlgCat.quotient K
        (CommHopfAlgCat.kernelHopfIdeal f ⊔ centralizerHopfIdeal K x) ≅
      CommHopfAlgCat.quotient
        (CommHopfAlgCat.quotient K (centralizerHopfIdeal K x))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (f.hom.centralizerMap x))) :=
  CommHopfAlgCat.kernelQuotientMapIso (centralizerHopfIdeal H (dualCotangentMap f.hom x))
      (centralizerHopfIdeal K x) f (f.hom.map_centralizerHopfIdeal_le x) ≪≫
    eqToIso (congrArg (CommHopfAlgCat.quotient _)
      (congrArg CommHopfAlgCat.kernelHopfIdeal
        (by simpa only [CommHopfAlgCat.ofHom_hom] using
          (CommHopfAlgCat.ofHom_centralizerMap f.hom x).symm)))

/-- The canonical isomorphism `ker(f) ∩ C_K(x) ≅ ker(C_K(x) → C_H(df(x)))` identifies the
closed immersion `ker(f) ∩ C_K(x) ↪ C_K(x)` with `ker(centralizerMap) ↪ C_K(x)`. -/
@[reassoc (attr := simp), simp]
theorem quotientMapOfLe_comp_kernelCentralizerMapIso_hom (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    CommHopfAlgCat.quotientMapOfLe K
        (le_sup_right : centralizerHopfIdeal K x ≤
          CommHopfAlgCat.kernelHopfIdeal f ⊔ centralizerHopfIdeal K x) ≫
        (f.kernelCentralizerMapIso x).hom =
      CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient K (centralizerHopfIdeal K x))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (f.hom.centralizerMap x))) := by
  rw [kernelCentralizerMapIso, Iso.trans_hom, ← Category.assoc,
    CommHopfAlgCat.quotientMapOfLe_comp_kernelQuotientMapIso_hom, eqToIso.hom,
    CommHopfAlgCat.mkQuotient_comp_eqToHom
      (congrArg CommHopfAlgCat.kernelHopfIdeal
        (by simpa only [CommHopfAlgCat.ofHom_hom] using
          CommHopfAlgCat.ofHom_centralizerMap f.hom x))]

/-- Whenever `ker(f)` is contained scheme-theoretically in `C_K(x)`, the scheme-theoretic kernel
of `C_K(x) → C_H(df(x))` is canonically isomorphic to `ker(f)`. -/
noncomputable def kernelCentralizerMapIsoOfLe (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hle : centralizerHopfIdeal K x ≤ CommHopfAlgCat.kernelHopfIdeal f) :
    CommHopfAlgCat.quotient K (CommHopfAlgCat.kernelHopfIdeal f) ≅
      CommHopfAlgCat.quotient
        (CommHopfAlgCat.quotient K (centralizerHopfIdeal K x))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (f.hom.centralizerMap x))) :=
  CommHopfAlgCat.kernelQuotientMapIsoOfLe (centralizerHopfIdeal H (dualCotangentMap f.hom x))
      (centralizerHopfIdeal K x) f (f.hom.map_centralizerHopfIdeal_le x) hle ≪≫
    eqToIso (congrArg (CommHopfAlgCat.quotient _)
      (congrArg CommHopfAlgCat.kernelHopfIdeal
        (by simpa only [CommHopfAlgCat.ofHom_hom] using
          (CommHopfAlgCat.ofHom_centralizerMap f.hom x).symm)))

/-- When `ker(f) ⊆ C_K(x)`, the canonical isomorphism `ker(f) ≅ ker(C_K(x) → C_H(df(x)))`
identifies the closed immersion `ker(f) ↪ C_K(x)` with `ker(centralizerMap) ↪ C_K(x)`. -/
@[reassoc (attr := simp), simp]
theorem quotientMapOfLe_comp_kernelCentralizerMapIsoOfLe_hom (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hle : centralizerHopfIdeal K x ≤ CommHopfAlgCat.kernelHopfIdeal f) :
    CommHopfAlgCat.quotientMapOfLe K hle ≫
        (f.kernelCentralizerMapIsoOfLe x hle).hom =
      CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient K (centralizerHopfIdeal K x))
        (CommHopfAlgCat.kernelHopfIdeal
          (CommHopfAlgCat.ofHom (f.hom.centralizerMap x))) := by
  rw [kernelCentralizerMapIsoOfLe, Iso.trans_hom, ← Category.assoc,
    CommHopfAlgCat.quotientMapOfLe_comp_kernelQuotientMapIsoOfLe_hom, eqToIso.hom,
    CommHopfAlgCat.mkQuotient_comp_eqToHom
      (congrArg CommHopfAlgCat.kernelHopfIdeal
        (by simpa only [CommHopfAlgCat.ofHom_hom] using
          CommHopfAlgCat.ofHom_centralizerMap f.hom x))]

end CommHopfAlgCat.Hom
