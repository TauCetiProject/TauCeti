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
* `TauCeti.GroupLike.smul_eq_self_of_span_eq_top`: a scalar automorphism fixing a field over which
  the group-like elements span fixes all group-like elements.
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

/-- **Characters defined over `K` are fixed by the automorphisms fixing `K`.** Let `L / K / k` be a
tower for which the group-like elements of `K ⊗[k] A` span it. Then a `k`-automorphism of `L` fixing
`K` fixes every group-like element of `L ⊗[k] A`. -/
theorem GroupLike.smul_eq_self_of_span_eq_top {k K L A : Type*} [CommRing k] [CommRing K]
    [Algebra k K] [CommRing L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [CommRing A]
    [Bialgebra k A] [IsDomain K] [ConnectedSpace (PrimeSpectrum L)]
    [Module.IsTorsionFree K (K ⊗[k] A)]
    (hspan : Submodule.span K
      (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[k] A))) = ⊤)
    {σ : L ≃ₐ[k] L} (hσ : ∀ a, σ (algebraMap K L a) = algebraMap K L a)
    (χ : _root_.GroupLike L (L ⊗[k] A)) : σ • χ = χ := by
  obtain ⟨χ, rfl⟩ := (groupLikeScalarTowerEquiv (K := L) hspan).surjective χ
  rw [← groupLikeScalarTowerEquiv_smul hspan σ 1 (by simpa using hσ), one_smul]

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
  rw [CommHopfAlgCat.toMul_smul]
  exact GroupLike.smul_eq_self_of_span_eq_top (σ := Field.absoluteGaloisGroup.toAlgEquiv σ)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp <|
      (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp (hT.groupLikeSpanned _ _)) hσ _

end TauCeti
