/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Rank.One
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Tori over a field

A finite-type affine group over a field is a torus when it becomes a finite-rank split torus
after extending scalars to an algebraic closure. On coordinate Hopf algebras, the rank-`n` split
torus has coordinate ring

```text
k[Multiplicative (Fin n →₀ ℤ)].
```

This file records both the split and geometric forms of that definition as object properties on
finite-type commutative Hopf algebras. Keeping them as properties, rather than building them into
the ambient category, leaves finite, non-smooth groups such as `μ_p` in the general theory.

Every split torus is a torus: after base change, the standard coordinate-ring comparison
identifies `K ⊗[k] k[ℤⁿ]` with `K[ℤⁿ]`. Every torus is of multiplicative type, since its
base change is a diagonalizable coordinate Hopf algebra. Thus this definition extends the
existing multiplicative-type theory while imposing the free finite-rank character lattice that
distinguishes tori from general groups of multiplicative type.

## Main declarations

* `TauCeti.splitTorusCommHopfAlgProperty`: finite-type coordinate Hopf algebras isomorphic over
  the base ring to the coordinate ring of a finite-rank split torus.
* `TauCeti.splitTorusCommHopfAlgProperty.groupLikeSpanned`: every split torus is diagonalizable.
* `TauCeti.splitTorusCommHopfAlgProperty.span_groupLike_eq_top`: the coordinate algebra of a split
  torus is spanned by the characters of the torus.
* `TauCeti.torusCommHopfAlgProperty`: finite-type coordinate Hopf algebras that become a
  finite-rank split torus over `AlgebraicClosure k`.
* `TauCeti.splitTorusCommHopfAlgProperty.baseChange`: scalar extension preserves split tori.
* `TauCeti.splitTorusCommHopfAlgProperty.torus`: every split torus is a torus.
* `TauCeti.torusCommHopfAlgProperty.multiplicativeType`: every torus is of multiplicative type.
* `TauCeti.torusCommHopfAlgProperty.isCocomm`: the coordinate Hopf algebra of a torus is
  cocommutative.
* `TauCeti.SplitTorus.splitTorus_coordinateRing`: the standard finite-rank split tori satisfy the
  split predicate.
* `TauCeti.rankZeroSplitTorusIso`: the rank-zero split torus is the trivial affine group.
* `TauCeti.splitTorusCommHopfAlgProperty_trivial`: the trivial affine group is the rank-zero
  split torus.
* `TauCeti.splitTorusCommHopfAlgProperty_laurentPolynomial`: the multiplicative group is the
  rank-one split torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 2.

Smoothness and geometric connectedness are proved in
`TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

/-- The object property selecting finite-type commutative Hopf algebras that are coordinate
rings of split tori of finite rank.

The witness `n` is the rank. The finite index type is universe-lifted so that its character group
lives in the same universe as `k`; this does not change the represented rank-`n` torus. -/
def splitTorusCommHopfAlgProperty (k : Type u) [CommRing k] :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k) :=
  fun H ↦ ∃ n : ℕ, Nonempty
    (DiagonalizableGroup.coordinateRing k
        (SplitTorus.characterGroup (ULift.{u} (Fin n))) ≅ H)

/-- Membership in the split-torus property means being isomorphic to the coordinate Hopf algebra
of a finite-rank split torus. -/
@[simp]
theorem splitTorusCommHopfAlgProperty_iff
    (k : Type u) [CommRing k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    splitTorusCommHopfAlgProperty k H ↔
      ∃ n : ℕ, Nonempty
        (DiagonalizableGroup.coordinateRing k
          (SplitTorus.characterGroup (ULift.{u} (Fin n))) ≅ H) :=
  Iff.rfl

/-- The characters of a split torus span its coordinate algebra as a module. -/
theorem splitTorusCommHopfAlgProperty.span_groupLike_eq_top
    {k : Type u} [CommRing k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : splitTorusCommHopfAlgProperty k H) :
    Submodule.span k (Set.range (_root_.GroupLike.val (R := k) (A := H))) = ⊤ := by
  obtain ⟨n, ⟨e⟩⟩ := (splitTorusCommHopfAlgProperty_iff k H).mp hH
  let e' := (finiteTypeCommHopfAlgProperty k).ι.mapIso e
  apply Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
  exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
    (_root_.CommHopfAlgCat.ofIso e').toCoalgEquiv).mp
      (MonoidAlgebra.groupLikeSetSpan_eq_top k _)

/-- **Every split torus is diagonalizable:** its coordinate Hopf algebra is spanned by its
group-like elements. -/
@[grind →]
theorem splitTorusCommHopfAlgProperty.groupLikeSpanned
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : splitTorusCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty k H :=
  (DiagonalizableGroup.groupLikeSpannedProperty_iff k H).mpr
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hH.span_groupLike_eq_top)

/-- Being a split torus is invariant under isomorphisms of finite-type commutative Hopf
algebras. -/
instance (k : Type u) [CommRing k] :
    (splitTorusCommHopfAlgProperty k).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨n, ⟨i⟩⟩
    exact ⟨n, ⟨i ≪≫ e⟩⟩

/-- The category of finite-type split-torus coordinate Hopf algebras over a commutative ring. -/
abbrev SplitTorusCommHopfAlgCat (k : Type u) [CommRing k] :=
  (splitTorusCommHopfAlgProperty k).FullSubcategory

/-- The object property selecting finite-type commutative Hopf algebras that become coordinate
rings of split tori of finite rank after base change to an algebraic closure.

This is the coordinate-Hopf-algebra definition of a not-necessarily-split torus over `k`. -/
def torusCommHopfAlgProperty (k : Type u) [Field k] :
    ObjectProperty (FiniteTypeCommHopfAlgCat.{u, u} k) :=
  (splitTorusCommHopfAlgProperty (AlgebraicClosure k)).inverseImage
    (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := AlgebraicClosure k))

/-- Membership in the torus property means becoming a finite-rank split torus after base change
to an algebraic closure. -/
@[simp]
theorem torusCommHopfAlgProperty_iff
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    torusCommHopfAlgProperty k H ↔
      ∃ n : ℕ, Nonempty
        (DiagonalizableGroup.coordinateRing (AlgebraicClosure k)
            (SplitTorus.characterGroup (ULift.{u} (Fin n))) ≅
          FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) :=
  Iff.rfl

/-- Being a torus is invariant under isomorphisms of finite-type commutative Hopf algebras. -/
instance (k : Type u) [Field k] :
    (torusCommHopfAlgProperty k).IsClosedUnderIsomorphisms := by
  unfold torusCommHopfAlgProperty
  infer_instance

/-- The coordinate Hopf algebra of a torus is cocommutative. -/
@[grind →]
theorem torusCommHopfAlgProperty.isCocomm
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k H) :
    _root_.Coalgebra.IsCocomm k H.obj := by
  rw [torusCommHopfAlgProperty_iff] at hH
  obtain ⟨n, ⟨i⟩⟩ := hH
  let hsplit : _root_.Coalgebra.IsCocomm (AlgebraicClosure k)
      (DiagonalizableGroup.coordinateRing (AlgebraicClosure k)
        (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj := inferInstance
  let hbase : _root_.Coalgebra.IsCocomm (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj :=
    let e := _root_.CommHopfAlgCat.ofIso <|
      (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k))
        (_root_.CommHopfAlgCat.{u} (AlgebraicClosure k))).mapIso i
    Coalgebra.IsCocomm.of_surjective e e.surjective (hA := hsplit)
  exact Coalgebra.IsCocomm.of_baseChange (h := hbase)

/-- The category of finite-type torus coordinate Hopf algebras over a field.

Objects need not be split over the base field; they become split after extension to an algebraic
closure. -/
abbrev TorusCommHopfAlgCat (k : Type u) [Field k] : Type _ :=
  (torusCommHopfAlgProperty k).FullSubcategory

/-- The coordinate coalgebra of a torus is cocommutative. -/
instance TorusCommHopfAlgCat.instIsCocomm {k : Type u} [Field k] (T : TorusCommHopfAlgCat.{u} k) :
    _root_.Coalgebra.IsCocomm k T.obj.obj :=
  torusCommHopfAlgProperty.isCocomm k T.obj T.property

/-- A split torus remains split after extending scalars. -/
theorem splitTorusCommHopfAlgProperty.baseChange
    {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (hH : splitTorusCommHopfAlgProperty k H) :
    splitTorusCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
  rw [splitTorusCommHopfAlgProperty_iff] at hH ⊢
  obtain ⟨n, ⟨i⟩⟩ := hH
  exact ⟨n, ⟨(DiagonalizableGroup.baseChangeCoordinateRingIso k K
    (SplitTorus.characterGroup (ULift.{u} (Fin n)))).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := K)).mapIso i⟩⟩

/-- Every split torus is a torus. -/
@[grind →]
theorem splitTorusCommHopfAlgProperty.torus
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : splitTorusCommHopfAlgProperty k H) :
    torusCommHopfAlgProperty k H := by
  rw [torusCommHopfAlgProperty_iff, ← splitTorusCommHopfAlgProperty_iff]
  exact hH.baseChange (AlgebraicClosure k)

/-- Every torus is a group of multiplicative type. -/
@[grind →]
theorem torusCommHopfAlgProperty.multiplicativeType
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k H) :
    multiplicativeTypeCommHopfAlgProperty k H := by
  rw [multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing]
  rw [torusCommHopfAlgProperty_iff] at hH
  obtain ⟨n, hn⟩ := hH
  exact ⟨SplitTorus.characterGroup (ULift.{u} (Fin n)), hn⟩

namespace SplitTorus

/-- The coordinate Hopf algebra of a finite-rank split torus satisfies the split-torus property. -/
@[grind =>]
theorem splitTorus_coordinateRing (k : Type max u v) [CommRing k] (σ : Type v)
    [Finite σ] :
    splitTorusCommHopfAlgProperty k
      (DiagonalizableGroup.coordinateRing k (characterGroup σ)) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  let eσ : σ ≃ ULift.{max u v} (Fin (Nat.card σ)) :=
    (Finite.equivFin σ).trans Equiv.ulift.symm
  let e : Multiplicative (σ →₀ ℤ) ≃*
      Multiplicative (ULift.{max u v} (Fin (Nat.card σ)) →₀ ℤ) :=
    AddEquiv.toMultiplicative (Finsupp.domCongr eσ)
  let i : DiagonalizableGroup.coordinateRing k (characterGroup σ) ≅
      DiagonalizableGroup.coordinateRing k
        (characterGroup (ULift.{max u v} (Fin (Nat.card σ)))) :=
    ObjectProperty.isoMk _ <|
      _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv k k e)
  exact ⟨Nat.card σ, ⟨i.symm⟩⟩

end SplitTorus

noncomputable section

/-- The rank-zero split torus is the trivial affine group: the group algebra of the trivial
character group is the base field. -/
def rankZeroSplitTorusIso (k : Type u) [CommRing k] :
    DiagonalizableGroup.coordinateRing k
        (SplitTorus.characterGroup (ULift.{u} (Fin 0))) ≅
      FiniteTypeCommHopfAlgCat.of k k :=
  ObjectProperty.isoMk _ <| _root_.CommHopfAlgCat.isoMk <|
    MonoidAlgebra.bialgEquivOfSubsingleton (R := k) _

/-- The rank-zero split-torus isomorphism is the counit on its coordinate ring. -/
@[simp]
theorem rankZeroSplitTorusIso_hom_apply (k : Type u) [CommRing k]
    (x : DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin 0)))) :
    (rankZeroSplitTorusIso k).hom x = Coalgebra.counit (R := k) x := by
  exact Bialgebra.counitBialgHom_apply (R := k) x

/-- The trivial affine group is the split torus of rank zero. -/
@[grind =>]
theorem splitTorusCommHopfAlgProperty_trivial (k : Type u) [CommRing k] :
    splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k k) :=
  (splitTorusCommHopfAlgProperty k).prop_of_iso (rankZeroSplitTorusIso k)
    (SplitTorus.splitTorus_coordinateRing k (ULift.{u} (Fin 0)))

/-- The multiplicative group, whose coordinate ring is the ring of Laurent polynomials, is the split
torus of rank one. -/
theorem splitTorusCommHopfAlgProperty_laurentPolynomial (k : Type u) [CommRing k] :
    splitTorusCommHopfAlgProperty k
      ⟨_root_.CommHopfAlgCat.of k (LaurentPolynomial k),
        (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ :=
  (splitTorusCommHopfAlgProperty_iff k _).mpr ⟨1, ⟨ObjectProperty.isoMk _
    (_root_.CommHopfAlgCat.isoMk (SplitTorus.rankOneBialgEquiv k (ULift.{u} (Fin 1))))⟩⟩

end

end TauCeti
