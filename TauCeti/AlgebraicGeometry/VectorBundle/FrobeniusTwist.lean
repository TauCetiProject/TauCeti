/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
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
  composites (`frobeniusBaseChangeIso_comp`);
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso_id_hom_app_comp_map`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso_comp_hom_app_comp_map`:
  base change of a morphism `(Frob_S × id_X)^* E ⟶ F` along identities and composites.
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

/-! Base change of a morphism `e : (Frob_S × id_X)^* E ⟶ F` from a Frobenius twist, as in the
definition of a shtuka: the base change along `φ` is
`(frobeniusBaseChangeIso f ha φ).hom.app E ≫ (φ × id_X)^* e`. -/

/-- Endomorphisms equal to the identity commute with a morphism from a Frobenius twist. -/
theorem comp_eq_pullback_map_comp_of_eq_id {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E ⟶ F)
    {u : E ⟶ E} {v : F ⟶ F} (hu : u = 𝟙 E) (hv : v = 𝟙 F) :
    e ≫ v =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map u ≫ e := by
  rw [hu, hv, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Base change of morphisms from Frobenius twists is functorial: it preserves commutative squares.
-/
theorem frobeniusBaseChangeIso_hom_app_comp_map_naturality (φ : S' ⟶ S)
    {E E' F F' : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    {e : (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E ⟶ F}
    {e' : (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E' ⟶ F'}
    {u : E ⟶ E'} {v : F ⟶ F'}
    (h : e ≫ v =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map u ≫ e') :
    ((frobeniusBaseChangeIso f ha φ).hom.app E ≫ (pullback (baseChangeMap f φ)).map e) ≫
        (pullback (baseChangeMap f φ)).map v =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S'.hom f).flip ha)).map
          ((pullback (baseChangeMap f φ)).map u) ≫
        (frobeniusBaseChangeIso f ha φ).hom.app E' ≫ (pullback (baseChangeMap f φ)).map e' := by
  have hn := (frobeniusBaseChangeIso f ha φ).hom.naturality u
  simp only [Functor.comp_map] at hn
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, reassoc_of% hn]

/-- Base change along the identity of a morphism from a Frobenius twist is that morphism, up to the
comparison of the pullback along the identity. -/
theorem frobeniusBaseChangeIso_id_hom_app_comp_map
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E ⟶ F) :
    ((frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullback (baseChangeMap f (𝟙 S))).map e) ≫
          (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app F =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E) ≫ e := by
  rw [← frobeniusBaseChangeIso_id, Category.assoc, Category.assoc]
  exact congrArg _ ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality e)

/-- Base change along a composite of a morphism from a Frobenius twist is the iterated base change,
up to the comparison of the pullbacks. -/
theorem frobeniusBaseChangeIso_comp_hom_app_comp_map (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    {E F : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)}
    (e : (pullback (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E ⟶ F) :
    ((frobeniusBaseChangeIso f ha ψ).hom.app ((pullback (baseChangeMap f φ)).obj E) ≫
        (pullback (baseChangeMap f ψ)).map
          ((frobeniusBaseChangeIso f ha φ).hom.app E ≫ (pullback (baseChangeMap f φ)).map e)) ≫
          (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app F =
      (pullback (partialFrobenius (IsPullback.of_hasPullback S''.hom f).flip ha)).map
          ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E ≫
          (pullback (baseChangeMap f (ψ ≫ φ))).map e := by
  have h := (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality e
  simp only [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc, h, frobeniusBaseChangeIso_comp_assoc]

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
