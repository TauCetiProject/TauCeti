/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.FrobeniusTwist
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Modules
import TauCeti.AlgebraicGeometry.Sites.Fpqc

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
no legs is an equivalence. So shtukas with no legs over a geometric point are the `𝔽_q`-points of
the stack of vector bundles on `X`. For `X` the spectrum of `k` this is a form of Lang's theorem for
`GL_r`.

Full faithfulness does not need `X` to be proper, and it holds for the spectrum of every
`k`-algebra whose spectrum is connected. Essential surjectivity fails without properness. For
`X = 𝔾_m` with coordinate `x`, the trivial line bundle with the Frobenius isomorphism given by
multiplication by `x` is a shtuka with no legs. A section `∑ cᵢ xⁱ` fixed by the Frobenius satisfies
`cᵢ₊₁ = cᵢ ^ q` for all `i`, so it is zero, and the shtuka does not come from a line bundle on `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.NoLegShtuka`: the category of shtukas with no legs over `S`. It is a
  full subcategory of Mathlib's category of algebras over the Frobenius twist, an endofunctor of the
  category of vector bundles on `S × X`. The bundle of a shtuka `E` is `E.obj.a` and its Frobenius
  isomorphism is `E.obj.str`.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.ofBundle`: the functor from vector bundles on `X` to
  shtukas with no legs over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.NoLegShtuka.full_ofBundle` and
  `TauCeti.AlgebraicGeometry.NoLegShtuka.faithful_ofBundle`: full faithfulness.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.isEquivalence_ofBundle`: the equivalence over a geometric
  point, for `X` proper.
* `TauCeti.AlgebraicGeometry.NoLegShtuka.isConstantRank_ofBundle_obj_iff`: the functor preserves
  and reflects the rank, so the equivalence restricts to bundles and shtukas of rank `r`.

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

namespace FiniteLocallyFreeSheaf

/-- On underlying modules, the comparison `φ^* g^* E ≅ g^* E` for an endomorphism `φ` with
`φ ≫ g = g` is `AlgebraicGeometry.Scheme.Modules.pullbackPullbackIso`. -/
private theorem pullbackCompIsoOfEq_hom_app_hom_of_comp_eq_self {P X : Scheme.{u}} {φ : P ⟶ P}
    {g : P ⟶ X} (h : φ ≫ g = g) (E : FiniteLocallyFreeSheaf X) :
    ((pullbackCompIsoOfEq h).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackPullbackIso h E.obj).hom ≫
          eqToHom (pullback_obj_obj g E).symm := by
  rw [pullbackCompIsoOfEq_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    eqToHom_pullback_obj_hom h E, Scheme.Modules.pullbackPullbackIso_hom]
  simp

section Descent

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [CharP k p] {a : ℕ}
  (ha : Nat.card k = p ^ a) {P X : Scheme.{u}} [X.Over (Spec (.of k))] {g : P ⟶ X}

/-- A morphism of finite locally free sheaves pulled back to `X ×_k Spec Ω` that is compatible with
the partial Frobenius is the pullback of a morphism on `X`. -/
private theorem exists_pullback_map_eq [CommRing Ω] [PreconnectedSpace (PrimeSpectrum Ω)]
    [Algebra k Ω] [P.Over (Spec (.of Ω))]
    (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of k))
      (Spec.algebraMap k Ω))
    {E E' : FiniteLocallyFreeSheaf X}
    (β : (pullback g).obj E ⟶ (pullback g).obj E')
    (hβ : (pullback (partialFrobenius H ha)).map β ≫
        (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E' =
      (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E ≫ β) :
    ∃ u : E ⟶ E', (pullback g).map u = β := by
  replace hβ := congr(($hβ).hom)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackCompIsoOfEq_hom_app_hom_of_comp_eq_self,
    pullbackCompIsoOfEq_hom_app_hom_of_comp_eq_self] at hβ
  obtain ⟨u, hu⟩ := Scheme.Modules.exists_pullback_map_eq_of_partialFrobenius ha H
    (E := E.obj) (E' := E'.obj)
    (eqToHom (pullback_obj_obj g E).symm ≫ β.hom ≫ eqToHom (pullback_obj_obj g E')) (by
      have h' := (eqToHom (X := (Scheme.Modules.pullback (partialFrobenius H ha)).obj
        ((Scheme.Modules.pullback g).obj E.obj)) (by simp only [pullback_obj_obj]) ≫= hβ) =≫
          eqToHom (pullback_obj_obj g E')
      simpa [eqToHom_map] using h')
  refine ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ ?_⟩
  rw [pullback_map_hom, ObjectProperty.homMk_hom, hu]
  simp

/-- A finite locally free sheaf on `X ×_k Spec Ω` with an isomorphism from its pullback along the
partial Frobenius is the pullback of a finite locally free sheaf on `X`. -/
private theorem exists_pullback_iso [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
    [IsProper (X ↘ Spec (.of k))] [P.Over (Spec (.of Ω))]
    (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of k))
      (Spec.algebraMap k Ω))
    {M : FiniteLocallyFreeSheaf P}
    (ψ : (pullback (partialFrobenius H ha)).obj M ⟶ M) [hψ : IsIso ψ] :
    ∃ (E : FiniteLocallyFreeSheaf X) (α : (pullback g).obj E ≅ M),
      (pullback (partialFrobenius H ha)).map α.hom ≫ ψ =
        (pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E ≫ α.hom := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsIso ψ.hom := inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree P).ι.map ψ))
  obtain ⟨E, _, α, hα⟩ := Scheme.Modules.exists_pullback_iso_of_partialFrobenius ha H
    (eqToHom (pullback_obj_obj _ M).symm ≫ ψ.hom)
  -- Finite local freeness descends along the fpqc cover `g`.
  have hE : Scheme.Modules.isFiniteLocallyFree X E :=
    (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
      (fun _ : Unit ↦ g) g.ofArrows_mem_fpqcTopology E).mpr fun _ ↦
        (Scheme.Modules.isFiniteLocallyFree P).prop_of_iso α.symm M.property
  refine ⟨⟨E, hE⟩, ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj g ⟨E, hE⟩) ≪≫ α),
    ObjectProperty.hom_ext _ ?_⟩
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackCompIsoOfEq_hom_app_hom_of_comp_eq_self]
  simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
    Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← hα]

end Descent

end FiniteLocallyFreeSheaf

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

section Spec

variable {ha f} {Ω : Type u}

section CommRing

variable [CommRing Ω] [Algebra k Ω]

/-- Let `Ω` be a `k`-algebra with connected spectrum. A morphism between the shtukas over `Spec Ω`
defined by vector bundles `E` and `E'` on `X` comes from a morphism `E ⟶ E'`. No hypothesis on `X`
is needed. -/
theorem full_ofBundle [PreconnectedSpace (PrimeSpectrum Ω)] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).Full where
  map_surjective {E E'} β := by
    let : X.Over (Spec (.of k)) := ⟨f⟩
    let : (pullback (Over.mk (Spec.algebraMap k Ω)).hom f).Over
        (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
    obtain ⟨u, hu⟩ := FiniteLocallyFreeSheaf.exists_pullback_map_eq (Ω := Ω) ha
      (IsPullback.of_hasPullback _ f).flip β.hom.f β.hom.h
    exact ⟨u, ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext hu)⟩

/-- For a nonzero `k`-algebra `Ω`, a morphism of vector bundles on `X` is determined by the morphism
of the shtukas over `Spec Ω`. -/
theorem faithful_ofBundle [Nontrivial Ω] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).Faithful where
  map_injective {E E'} u v huv := by
    have : Flat (Over.mk (Spec.algebraMap k Ω)).hom :=
      inferInstanceAs (Flat (Spec.algebraMap k Ω))
    have : Surjective (Over.mk (Spec.algebraMap k Ω)).hom :=
      inferInstanceAs (Surjective (Spec.algebraMap k Ω))
    exact (FiniteLocallyFreeSheaf.pullback _).map_injective congr(($huv).hom.f)

/-- For a nonzero `k`-algebra `Ω`, a vector bundle on `X` has rank `r` if and only if the shtuka
over `Spec Ω` that it defines has rank `r`. -/
theorem isConstantRank_ofBundle_obj_iff [Nontrivial Ω] (E : FiniteLocallyFreeSheaf X) (r : ℕ) :
    FiniteLocallyFreeSheaf.isConstantRank _ r
        ((ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).obj E).obj.a ↔
      FiniteLocallyFreeSheaf.isConstantRank X r E := by
  have : Surjective (Over.mk (Spec.algebraMap k Ω)).hom :=
    inferInstanceAs (Surjective (Spec.algebraMap k Ω))
  have h := E.forall_rank_eq_iff_forall_pullback_of_jointlySurjective
    (fun _ : Unit ↦ pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom f)
    (fun x ↦ ⟨(), Scheme.Hom.surjective _ x⟩) r
  rw [FiniteLocallyFreeSheaf.isConstantRank_iff, FiniteLocallyFreeSheaf.isConstantRank_iff, h,
    ofBundle_obj_obj_a, forall_const]

end CommRing

/-- **Existence.** Let `X` be proper over `k` and let `Ω` be a separably closed extension of
`k`. Every shtuka with no legs over `Spec Ω` is defined by a vector bundle on `X`. -/
theorem essSurj_ofBundle [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).EssSurj where
  mem_essImage M := by
    let : X.Over (Spec (.of k)) := ⟨f⟩
    have : IsProper (X ↘ Spec (.of k)) := ‹IsProper f›
    let : (pullback (Over.mk (Spec.algebraMap k Ω)).hom f).Over
        (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
    obtain ⟨E, α, hα⟩ := FiniteLocallyFreeSheaf.exists_pullback_iso (Ω := Ω) ha
      (IsPullback.of_hasPullback _ f).flip M.obj.str (hψ := M.property)
    exact ⟨E, ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk α hα)⟩⟩

/-- **Shtukas with no legs are vector bundles on `X`.** Let `X` be proper over a finite field `k`
and let `Ω` be a separably closed extension of `k`. Pullback to `Spec Ω × X` is an equivalence
from the vector bundles on `X` to the shtukas with no legs over `Spec Ω`. -/
theorem isEquivalence_ofBundle [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f] :
    (ofBundle ha f (Over.mk (Spec.algebraMap k Ω))).IsEquivalence :=
  have := full_ofBundle (ha := ha) (f := f) (Ω := Ω)
  have := faithful_ofBundle (ha := ha) (f := f) (Ω := Ω)
  have := essSurj_ofBundle (ha := ha) (f := f) (Ω := Ω)
  {}

end Spec

end NoLegShtuka

end

end TauCeti.AlgebraicGeometry
