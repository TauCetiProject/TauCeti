/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.CategoryTheory.Galois.FunctorLift

/-!
# Isomorphisms of base change functors and étale paths

Let `a b : T ⟶ S` be morphisms of schemes, with `T` connected, and let `y` be a geometric point of
`T`. The base change functors `a^*` and `b^*` from finite étale `S`-schemes to finite étale
`T`-schemes are isomorphic if and only if some étale path in `S` from `a(y)` to `b(y)` intertwines
the two homomorphisms `π₁(T, y) → π₁(S, a(y))` and `π₁(T, y) → π₁(S, b(y))`
(`TauCeti.FiniteEtaleScheme.nonempty_pullback_iso_iff`). For `T` the spectrum of a field and `a` and
`b` rational points, such a path is a Galois-invariant étale path from `a` to `b`.

If `a^*` and `b^*` are isomorphic, then `a` lifts to a finite étale `S`-scheme `Y` exactly when `b`
does (`TauCeti.FiniteEtaleScheme.exists_comp_eq_iff_of_pullback_iso`), since lifts of `a` to `Y` are
sections of `a^* Y`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§5–7.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} {a b : T ⟶ S}

/-- **Base change functors and étale paths.** Let `T` be connected, with a geometric point `y`.
Base change of finite étale schemes along `a : T ⟶ S` and along `b : T ⟶ S` are isomorphic functors
exactly when some étale path in `S` from the image of `y` under `a` to its image under `b` carries
the homomorphism of étale fundamental groups induced by `a` to the one induced by `b`. -/
theorem nonempty_pullback_iso_iff [ConnectedSpace T] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {y : Spec (.of Ω) ⟶ T} {x₀ x₁ : Spec (.of Ω) ⟶ S} (ha : y ≫ a = x₀) (hb : y ≫ b = x₁) :
    Nonempty (pullback a ≅ pullback b) ↔ ∃ ε : fiber x₀ ≅ fiber x₁, ∀ σ : Aut (fiber y),
      ε.conjAut (mapAutFiber a ha σ) = mapAutFiber b hb σ := by
  subst ha hb
  -- Identify paths from `a(y)` to `b(y)` with isomorphisms of the fibres of the base changes.
  let e := (pullbackCompFiberIso a y).isoCongr (pullbackCompFiberIso b y)
  have key (δ : pullback a ⋙ fiber y ≅ pullback b ⋙ fiber y) :
      (∃ θ : pullback a ≅ pullback b, Functor.isoWhiskerRight θ (fiber y) = δ) ↔
        ∀ σ : Aut (fiber y), (e δ).conjAut (mapAutFiber a rfl σ) = mapAutFiber b rfl σ := by
    rw [exists_isoWhiskerRight_eq_iff]
    refine forall_congr' fun σ ↦ ?_
    rw [mapAutFiber_eq_conjAut, mapAutFiber_eq_conjAut, eqToIso_refl, eqToIso_refl, Iso.trans_refl,
      Iso.trans_refl, ← Iso.trans_conjAut,
      show pullbackCompFiberIso a y ≪≫ e δ = δ ≪≫ pullbackCompFiberIso b y by simp [e],
      Iso.trans_conjAut, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun ⟨θ⟩ ↦ ⟨_, (key _).1 ⟨θ, rfl⟩⟩, fun ⟨ε, hε⟩ ↦ ?_⟩
  obtain ⟨θ, -⟩ := (key (e.symm ε)).2 (by simpa using hε)
  exact ⟨θ⟩

/-- Lifts of `a : T ⟶ S` to a finite étale `S`-scheme `Y` are sections of the base change of `Y`
along `a`: there is one exactly when there is a morphism from the terminal object. -/
theorem exists_comp_hom_eq_iff_nonempty_hom (Y : FiniteEtaleScheme S) :
    (∃ l : T ⟶ Y.obj.left, l ≫ Y.obj.hom = a) ↔
      Nonempty (ofHom (𝟙 T) ⟶ (pullback a).obj Y) := by
  constructor
  · rintro ⟨l, hl⟩
    let g : Over.mk (𝟙 T) ⟶ (Over.pullback a).obj Y.obj :=
      Over.homMk (Limits.pullback.lift l (𝟙 T) (by simpa using hl)) (Limits.pullback.lift_snd _ _ _)
    exact ⟨ObjectProperty.homMk g⟩
  · rintro ⟨g⟩
    have h : g.hom.left ≫ pullbackFst a Y ≫ Y.obj.hom = (ofHom (𝟙 T)).obj.hom ≫ a := by
      rw [(isPullback_pullbackFst a Y).w, Over.w_assoc]
    exact ⟨g.hom.left ≫ pullbackFst a Y,
      (Category.assoc _ _ _).trans (h.trans (Category.id_comp a))⟩

/-- **Lifting to finite étale covers.** If base change of finite étale schemes along `a : T ⟶ S` and
along `b : T ⟶ S` are isomorphic, then for each finite étale morphism `f : Y ⟶ S`, the morphism `a`
lifts to `Y` exactly when `b` does. -/
theorem exists_comp_eq_iff_of_pullback_iso (θ : pullback a ≅ pullback b) {Y : Scheme.{u}}
    (f : Y ⟶ S) [IsFinite f] [Etale f] : (∃ l : T ⟶ Y, l ≫ f = a) ↔ ∃ l : T ⟶ Y, l ≫ f = b :=
  (exists_comp_hom_eq_iff_nonempty_hom (ofHom f)).trans <|
    ((θ.app (ofHom f)).homToEquiv.nonempty_congr).trans
      (exists_comp_hom_eq_iff_nonempty_hom (ofHom f)).symm

end TauCeti.FiniteEtaleScheme
