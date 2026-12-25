/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Frobenius twists of vector bundles on `S × X`

Let `k` be a finite field with `q` elements and let `S` and `X` be schemes over `k`. The `q`-power
Frobenius `Frob_S` of `S` induces the endomorphism `Frob_S × id_X` of `S × X`
(`TauCeti.AlgebraicGeometry.frobeniusBaseChangeMap`). The _Frobenius twist_ of a vector bundle on
`S × X` is its pullback along this endomorphism. It enters the definition of a shtuka over `S`. The
absolute Frobenius of `S × X` is a different morphism.

A morphism `φ : S' ⟶ S` over `k` commutes with the Frobenius morphisms of `S'` and `S`, so the
Frobenius twist commutes with pullback along `φ × id_X`. This comparison is compatible with
identities and composites. A vector bundle pulled back from `X` is its own Frobenius twist: this is
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackCompIsoOfEq` for the triangle
`(Frob_S × id_X) ≫ pr_X = pr_X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.frobeniusBaseChangeMap`: the endomorphism `Frob_S × id_X` of `S × X`.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso`: the Frobenius twist
  commutes with base change, compatibly with identities (`frobeniusBaseChangeIso_id`) and
  composites (`frobeniusBaseChangeIso_comp`).
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {S S' S'' : Over (Spec (.of k))}

/-- The endomorphism `Frob_S × id_X` of `S × X`, for the `q`-power Frobenius `Frob_S` of `S`. -/
abbrev frobeniusBaseChangeMap (ha : Nat.card k = p ^ a) (S : Over (Spec (.of k))) :
    Limits.pullback S.hom f ⟶ Limits.pullback S.hom f :=
  baseChangeMap f (qPowerFrobeniusOver k a ha S)

/-- The endomorphism `Frob × id_X` commutes with base change along `φ : S' ⟶ S`. -/
theorem commSq_frobeniusBaseChangeMap_baseChangeMap (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    CommSq (frobeniusBaseChangeMap f ha S') (baseChangeMap f φ) (baseChangeMap f φ)
      (frobeniusBaseChangeMap f ha S) :=
  ⟨by rw [← baseChangeMap_comp, ← baseChangeMap_comp, comp_qPowerFrobeniusOver]⟩

namespace FiniteLocallyFreeSheaf

/-- The Frobenius twist commutes with base change: for `φ : S' ⟶ S`, the pullback along
`φ × id_X` followed by the Frobenius twist over `S'` is the Frobenius twist over `S` followed by
that pullback. -/
def frobeniusBaseChangeIso (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    pullback (baseChangeMap f φ) ⋙ pullback (frobeniusBaseChangeMap f ha S') ≅
      pullback (frobeniusBaseChangeMap f ha S) ⋙ pullback (baseChangeMap f φ) :=
  pullbackCompIsoOfCommSq (commSq_frobeniusBaseChangeMap_baseChangeMap f ha φ)

variable {f} {ha : Nat.card k = p ^ a}

/-- The comparison of the Frobenius twist with base change is the comparison of pullbacks around the
commutative square of `Frob × id_X` and `φ × id_X`. -/
theorem frobeniusBaseChangeIso_def (φ : S' ⟶ S) :
    frobeniusBaseChangeIso f ha φ =
      pullbackCompIsoOfCommSq (commSq_frobeniusBaseChangeMap_baseChangeMap f ha φ) :=
  (rfl)

/-- The comparison of the Frobenius twist with base change along the identity is trivial. -/
@[reassoc]
theorem frobeniusBaseChangeIso_id (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullbackBaseChangeMapId f S).hom.app
          ((pullback (frobeniusBaseChangeMap f ha S)).obj E) =
      (pullback (frobeniusBaseChangeMap f ha S)).map
        ((pullbackBaseChangeMapId f S).hom.app E) := by
  rw [pullbackBaseChangeMapId_hom_app, pullbackBaseChangeMapId_hom_app, frobeniusBaseChangeIso_def]
  exact pullbackCompIsoOfCommSq_hom_app_of_eq_id (baseChangeMap_id f S) (baseChangeMap_id f S) _ E

/-- The comparison of the Frobenius twist with base change along a composite is the composite of the
two comparisons. -/
@[reassoc]
theorem frobeniusBaseChangeIso_comp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : FiniteLocallyFreeSheaf (Limits.pullback S.hom f)) :
    (pullback (frobeniusBaseChangeMap f ha S'')).map
          ((pullbackBaseChangeMapComp f ψ φ).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E =
      (frobeniusBaseChangeIso f ha ψ).hom.app ((pullback (baseChangeMap f φ)).obj E) ≫
        (pullback (baseChangeMap f ψ)).map ((frobeniusBaseChangeIso f ha φ).hom.app E) ≫
          (pullbackBaseChangeMapComp f ψ φ).hom.app
            ((pullback (frobeniusBaseChangeMap f ha S)).obj E) := by
  simp only [pullbackBaseChangeMapComp_hom_app, frobeniusBaseChangeIso_def]
  exact pullbackCompIsoOfCommSq_hom_app_of_comp_eq (baseChangeMap_comp f ψ φ).symm
    (baseChangeMap_comp f ψ φ).symm _ _ _ E

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
