/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Frobenius.Partial.VectorBundle

/-!
# Shtukas with no legs

Let `k` be a finite field with `q` elements and let `X` and `S` be schemes over `k`. Write `Frob_S`
for the `q`-power Frobenius of `S`. A _shtuka with no legs_ over `S` is a vector bundle `E` on
`S × X` with an isomorphism `(Frob_S × id_X)^* E ≅ E`. This is the case of the empty set of legs in
the definition of a shtuka, in which no modification is allowed. The Frobenius acts on `S` and not
on `X`.

A vector bundle on `X` gives a shtuka with no legs over every `S`: its pullback to `S × X` is its
own Frobenius twist, since `Frob_S × id_X` lies over the identity of `X`. This file proves that if
`X` is proper over `k` and `S` is the spectrum of a separably closed field `Ω`, then every
shtuka with no legs arises in this way, and the functor from vector bundles on `X` to shtukas with
no legs is an equivalence. For `X` the spectrum of `k` this is a form of Lang's theorem for `GL_r`.

Full faithfulness does not need `X` to be proper. The functor is faithful for every nonempty `S`,
and it is full if `S` is the spectrum of a `k`-algebra and is connected. Essential surjectivity
fails without properness. For `X = 𝔾_m` with coordinate `x`, the trivial line bundle with the
Frobenius isomorphism given by multiplication by `x` is a shtuka with no legs. A section `∑ cᵢ xⁱ`
fixed by the Frobenius satisfies `cᵢ₊₁ = cᵢ ^ q` for all `i`, so it is zero, and the shtuka does not
come from a line bundle on `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.NoLegShtuka`: the category of shtukas with no legs over `S`. It is a
  full subcategory of Mathlib's category of algebras over the Frobenius twist, an endofunctor of the
  category of vector bundles on `S × X`. The bundle of a shtuka `E` is `E.obj.a` and its Frobenius
  isomorphism is `E.obj.str`.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.ofBundle`: the functor from vector bundles on `X` to
  shtukas with no legs over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.NoLegShtuka.full_ofBundle` and
  `TauCeti.AlgebraicGeometry.NoLegShtuka.faithful_ofBundle`: the functor is full over an affine
  base with connected spectrum, and faithful over every nonempty base.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.isEquivalence_ofBundle`: the equivalence over a geometric
  point, for `X` proper.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.isConstantRank_ofBundle_obj_iff`: the functor preserves
  and reflects the rank over a nonempty base, so the equivalence restricts to bundles and shtukas of
  rank `r`.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}}

/-- An algebra over the Frobenius twist, that is, a vector bundle `E` on `S × X` with a morphism
`(Frob_S × id_X)^* E ⟶ E`, is a **shtuka with no legs** if the morphism is an isomorphism. Here
`ha : Nat.card k = p ^ a` records the number of elements `q = p ^ a` of the finite field `k`. -/
def isNoLegShtuka (ha : Nat.card k = p ^ a) (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k))) :
    ObjectProperty (Endofunctor.Algebra (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha))) :=
  fun E ↦ IsIso E.str

/-- A shtuka with no legs is a vector bundle whose morphism from its Frobenius twist is an
isomorphism. -/
@[simp]
theorem isNoLegShtuka_iff {ha : Nat.card k = p ^ a} {f : X ⟶ Spec (.of k)}
    {S : Over (Spec (.of k))} (E : Endofunctor.Algebra (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha))) :
    isNoLegShtuka ha f S E ↔ IsIso E.str :=
  Iff.rfl

instance {ha : Nat.card k = p ^ a} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} :
    (isNoLegShtuka ha f S).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    rw [isNoLegShtuka_iff] at hA ⊢
    have : IsIso e.hom.f := inferInstanceAs (IsIso ((Endofunctor.Algebra.forget _).map e.hom))
    exact IsIso.of_isIso_fac_left e.hom.h

/-- The category of **shtukas with no legs** over `S`: vector bundles `E` on `S × X` with an
isomorphism `(Frob_S × id_X)^* E ≅ E`. A morphism is a morphism of the bundles that commutes with
these isomorphisms. -/
abbrev NoLegShtuka (ha : Nat.card k = p ^ a) (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k))) :
    Type _ :=
  (isNoLegShtuka ha f S).FullSubcategory

namespace NoLegShtuka

variable (ha : Nat.card k = p ^ a) (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))

/-- The Frobenius morphism of a shtuka with no legs is an isomorphism. -/
instance (E : NoLegShtuka ha f S) : IsIso E.obj.str :=
  E.property

/-- The shtuka with no legs over `S` defined by a vector bundle `E` on `X`: the pullback of `E` to
`S × X`, with its canonical isomorphism with its Frobenius twist. -/
-- Exposed, since the types in the component lemmas agree only by unfolding `ofBundle`.
@[expose, simps! obj_obj_a obj_obj_str map_hom_f]
def ofBundle : FiniteLocallyFreeSheaf X ⥤ NoLegShtuka ha f S :=
  (isNoLegShtuka ha f S).lift
    { obj E :=
        { a := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj E
          str := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
            (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)).hom.app E }
      map u :=
        { f := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).map u
          h := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq _).hom.naturality u } }
    fun E ↦ (isNoLegShtuka_iff _).mpr inferInstance

variable {ha f}

/-- Over a nonempty base `S`, a morphism of vector bundles on `X` is determined by the morphism of
the shtukas over `S`. -/
instance faithful_ofBundle [Nonempty S.left] : (ofBundle ha f S).Faithful where
  map_injective {E E'} u v huv := by
    have : Surjective S.hom := ⟨Function.surjective_to_subsingleton _⟩
    exact (FiniteLocallyFreeSheaf.pullback _).map_injective congr(($huv).hom.f)

/-- Over a nonempty base `S`, a vector bundle on `X` has rank `r` if and only if the shtuka over `S`
that it defines has rank `r`. -/
theorem isConstantRank_ofBundle_obj_iff [Nonempty S.left] (E : FiniteLocallyFreeSheaf X) (r : ℕ) :
    FiniteLocallyFreeSheaf.isConstantRank _ r ((ofBundle ha f S).obj E).obj.a ↔
      FiniteLocallyFreeSheaf.isConstantRank X r E := by
  have : Surjective S.hom := ⟨Function.surjective_to_subsingleton _⟩
  have h := E.forall_rank_eq_iff_forall_pullback_of_jointlySurjective
    (fun _ : Unit ↦ pullback.snd S.hom f) (fun x ↦ ⟨(), Scheme.Hom.surjective _ x⟩) r
  rw [FiniteLocallyFreeSheaf.isConstantRank_iff, FiniteLocallyFreeSheaf.isConstantRank_iff, h,
    ofBundle_obj_obj_a, forall_const]

section Spec

variable {Ω : Type u}

/-- Let `Ω` be a `k`-algebra with connected spectrum. A morphism between the shtukas over `Spec Ω`
defined by vector bundles `E` and `E'` on `X` comes from a morphism `E ⟶ E'`. No hypothesis on `X`
is needed. -/
instance full_ofBundle [CommRing Ω] [Algebra k Ω] [PreconnectedSpace (PrimeSpectrum Ω)] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).Full where
  map_surjective {E E'} β := by
    let : X.Over (Spec (.of k)) := ⟨f⟩
    let : (pullback (Over.mk (Spec.algebraMap k Ω)).hom f).Over
        (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
    obtain ⟨u, hu⟩ := FiniteLocallyFreeSheaf.exists_pullback_map_eq_of_partialFrobenius (Ω := Ω) ha
      (IsPullback.of_hasPullback _ f).flip β.hom.f β.hom.h
    exact ⟨u, ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext hu)⟩

/-- **Existence.** Let `X` be proper over `k` and let `Ω` be a separably closed extension of
`k`. Every shtuka with no legs over `Spec Ω` is defined by a vector bundle on `X`. -/
instance essSurj_ofBundle [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).EssSurj where
  mem_essImage M := by
    let : X.Over (Spec (.of k)) := ⟨f⟩
    have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
    let : (pullback (Over.mk (Spec.algebraMap k Ω)).hom f).Over
        (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
    obtain ⟨E, α, hα⟩ := FiniteLocallyFreeSheaf.exists_pullback_iso_of_partialFrobenius (Ω := Ω) ha
      (IsPullback.of_hasPullback _ f).flip M.obj.str (hψ := M.property)
    exact ⟨E, ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk α hα)⟩⟩

/-- **Shtukas with no legs are vector bundles on `X`.** Let `X` be proper over a finite field `k`
and let `Ω` be a separably closed extension of `k`. Pullback to `Spec Ω × X` is an equivalence
from the vector bundles on `X` to the shtukas with no legs over `Spec Ω`. -/
instance isEquivalence_ofBundle [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).IsEquivalence where
  faithful :=
    have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
      inferInstanceAs (Nonempty (Spec (.of Ω)))
    inferInstance

end Spec

end NoLegShtuka

end

end TauCeti.AlgebraicGeometry
