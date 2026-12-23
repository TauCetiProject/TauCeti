/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization

/-!
# Galois splitting fields of a torus, and the Galois action on its characters

A torus over a field `k` splits over a finite Galois extension of `k` inside the algebraic closure.
Once it splits over an intermediate field `E`, all its geometric characters are defined over `E`, so
the absolute Galois automorphisms fixing `E` act trivially on them, and the Galois action on the
character lattice factors through a finite quotient.

## Main results

* `TauCeti.torusCommHopfAlgProperty.exists_finiteGalois_split`: a torus splits over a finite Galois
  extension.
* `TauCeti.CommHopfAlgCat.smul_eq_self_of_split`: an absolute Galois automorphism fixing a splitting
  field of a torus fixes its geometric characters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definition 12.17 and Theorem 12.23.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

/-- **A torus splits over a finite Galois extension** of the base field, inside the algebraic
closure. -/
theorem torusCommHopfAlgProperty.exists_finiteGalois_split {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} (hT : torusCommHopfAlgProperty k T) :
    ∃ E : FiniteGaloisIntermediateField k (AlgebraicClosure k),
      splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E) T) := by
  obtain ⟨E, hE⟩ := (hT.multiplicativeType k T).exists_finiteGalois_groupLikeSpanned_baseChange
  have hTE := hT.baseChange E
  have : IsReduced (FiniteTypeCommHopfAlgCat.baseChange (K := E) T) :=
    hTE.geometricallyReduced.isReduced
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.baseChange (K := E) T)) :=
    hTE.geometricallyConnected.connectedSpace
  exact ⟨E, .of_groupLikeSetSpan_eq_top _
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hE)⟩

/-- **The geometric characters of a torus are fixed by the absolute Galois automorphisms fixing a
splitting field.** -/
theorem CommHopfAlgCat.smul_eq_self_of_split {k : Type u} [Field k]
    {T : FiniteTypeCommHopfAlgCat.{u, u} k} {K : Type u} [Field K] [Algebra k K]
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)]
    (hT : splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) T))
    {σ : Field.absoluteGaloisGroup k}
    (hσ : ∀ a : K, σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a)
    (χ : CommHopfAlgCat.additiveCharacterGroup T.obj) : σ • χ = χ := by
  apply Additive.toMul.injective
  simp only [Field.absoluteGaloisGroup.smul_def] at hσ
  rw [CommHopfAlgCat.toMul_smul, ← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
  exact GroupLike.smul_eq_self_of_span_eq_top
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp <|
      (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp (hT.groupLikeSpanned _ _)) hσ _

end TauCeti
