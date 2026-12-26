/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Frobenius twists of vector bundles on `S × X`

Let `k` be a finite field with `q` elements and let `S` and `X` be schemes over `k`. The `q`-power
Frobenius `Frob_S` of `S` induces the endomorphism `Frob_S × id_X` of `S × X`. This is
`AlgebraicGeometry.Scheme.partialFrobenius` for `S × X` read as `X × S`. The _Frobenius twist_ of a
vector bundle on `S × X` is its pullback along this endomorphism. It enters the definition of a
shtuka over `S`. The absolute Frobenius of `S × X` is a different morphism.

A morphism `φ : S' ⟶ S` over `k` commutes with the Frobenius morphisms of `S'` and `S`, so the
Frobenius twist commutes with pullback along `φ × id_X`. This comparison is compatible with
identities and composites. A vector bundle pulled back from `X` is its own Frobenius twist: this is
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackCompIsoOfEq` for the triangle
`(Frob_S × id_X) ≫ pr_X = pr_X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso`: the Frobenius twist
  commutes with base change, compatibly with identities (`frobeniusBaseChangeIso_id`) and
  composites (`frobeniusBaseChangeIso_comp`).
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwist`: the Frobenius twist, as an
  endofunctor of the vector bundles on `S × X`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusTwistIso`: the Frobenius twist is the
  base change along the `q`-power Frobenius of `S`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isElementaryModification_frobeniusTwist_map`:
  the Frobenius twist moves the leg of an elementary modification by the Frobenius of `S`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {S S' S'' : Over (Spec (.of k))}

namespace FiniteLocallyFreeSheaf

/-- The Frobenius twist commutes with base change: for `φ : S' ⟶ S`, the pullback along
`φ × id_X` followed by the Frobenius twist over `S'` is the Frobenius twist over `S` followed by
that pullback. -/
def frobeniusBaseChangeIso (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    pullback (baseChangeMap f φ) ⋙
        pullback (partialFrobenius (IsPullback.of_hasPullback S'.hom f).flip ha) ≅
      pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) ⋙
        pullback (baseChangeMap f φ) :=
  pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_baseChangeMap ha φ⟩

variable {f} {ha : Nat.card k = p ^ a}

/-- The comparison of the Frobenius twist with base change is the comparison of pullbacks around the
commutative square of `Frob × id_X` and `φ × id_X`. -/
theorem frobeniusBaseChangeIso_def (φ : S' ⟶ S) :
    frobeniusBaseChangeIso f ha φ =
      pullbackCompIsoOfCommSq ⟨partialFrobenius_comp_baseChangeMap ha φ⟩ :=
  (rfl)

/-- The comparison of the Frobenius twist with base change along the identity is trivial. -/
@[reassoc]
theorem frobeniusBaseChangeIso_id (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app
          ((pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E) =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E) :=
  pullbackCompIsoOfCommSq_hom_app_of_eq_id _ _ _ E

/-- The comparison of the Frobenius twist with base change along a composite is the composite of the
two comparisons. -/
@[reassoc]
theorem frobeniusBaseChangeIso_comp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (pullback (partialFrobenius (IsPullback.of_hasPullback S''.hom f).flip ha)).map
          ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E =
      (frobeniusBaseChangeIso f ha ψ).hom.app ((pullback (baseChangeMap f φ)).obj E) ≫
        (pullback (baseChangeMap f ψ)).map ((frobeniusBaseChangeIso f ha φ).hom.app E) ≫
          (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app
            ((pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E) :=
  pullbackCompIsoOfCommSq_hom_app_of_comp_eq _ _ _ _ _ E

/-- The comparison of pullbacks around a commutative square whose horizontal and vertical maps are
equal is the identity, up to the transport along that equality. -/
private theorem map_eqToIso_hom_app_comp_pullbackCompIsoOfCommSq_hom_app {Z : Scheme.{u}}
    {g g' : Z ⟶ Z} (h : g = g') (sq : CommSq g g' g' g) (E : FiniteLocallyFreeSheaf Z) :
    (pullback g).map ((eqToIso (congrArg (fun g ↦ pullback g) h)).hom.app E) ≫
        (pullbackCompIsoOfCommSq sq).hom.app E =
      (eqToIso (congrArg (fun g ↦ pullback g) h)).hom.app ((pullback g).obj E) := by
  subst h
  ext1
  simp [Scheme.Modules.pullbackCongr]

variable (f S ha) in
/-- The **Frobenius twist** of vector bundles on `S × X`: the pullback along `Frob_S × id_X`. -/
abbrev frobeniusTwist :
    FiniteLocallyFreeSheaf (Limits.pullback S.hom f) ⥤
      FiniteLocallyFreeSheaf (Limits.pullback S.hom f) :=
  pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)

variable (f S ha) in
/-- The Frobenius twist is the base change along the `q`-power Frobenius `Frob_S : S ⟶ S`. -/
def frobeniusTwistIso :
    frobeniusTwist f S ha ≅ pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S)) :=
  eqToIso (congrArg (fun g ↦ pullback g) (partialFrobenius_eq_baseChangeMap ha S))

variable (f S ha) in
/-- The comparison `frobeniusTwistIso` is the transport along
`Frob_S × id_X = baseChangeMap f Frob_S`. -/
theorem frobeniusTwistIso_def :
    frobeniusTwistIso f S ha =
      eqToIso (congrArg (fun g ↦ pullback g) (partialFrobenius_eq_baseChangeMap ha S)) :=
  (rfl)

/-- For the base change along the `q`-power Frobenius of `S`, the comparison of the Frobenius twist
with base change is the identity, once base change along Frobenius is identified with the Frobenius
twist. -/
@[reassoc]
theorem map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app
    (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusTwist f S ha).map ((frobeniusTwistIso f S ha).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E =
      (frobeniusTwistIso f S ha).hom.app ((frobeniusTwist f S ha).obj E) := by
  rw [frobeniusBaseChangeIso_def, frobeniusTwistIso_def]
  exact map_eqToIso_hom_app_comp_pullbackCompIsoOfCommSq_hom_app
    (partialFrobenius_eq_baseChangeMap ha S) _ E

/-- The Frobenius twist of an elementary modification along the graph of `x : S ⟶ X` is one along
the graph of `Frob_S ≫ x`. -/
theorem isElementaryModification_frobeniusTwist_map [IsSeparated f]
    {E E' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)} {φ : E ⟶ E'} {x x' : S ⟶ Over.mk f}
    (hφ : φ.hom.IsElementaryModification (graphSection x))
    (hx : qPowerFrobeniusOver k a ha S ≫ x = x') :
    ((frobeniusTwist f S ha).map φ).hom.IsElementaryModification (graphSection x') := by
  rw [frobeniusTwist, partialFrobenius_eq_baseChangeMap]
  exact hφ.pullback_baseChangeMap _ hx

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
