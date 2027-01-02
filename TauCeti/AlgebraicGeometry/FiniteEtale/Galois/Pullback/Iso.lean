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

Let `a b : T ⟶ S` be morphisms of schemes, with `T` preconnected, and let `y` be a geometric point
of `T`. The base change functors `a^*` and `b^*` from finite étale `S`-schemes to finite étale
`T`-schemes are isomorphic if and only if some étale path in `S` from `a(y)` to `b(y)` intertwines
the two homomorphisms `π₁(T, y) → π₁(S, a(y))` and `π₁(T, y) → π₁(S, b(y))`
(`TauCeti.FiniteEtaleScheme.nonempty_pullback_iso_iff`). For `T` the spectrum of a field and `a` and
`b` rational points, such a path is a Galois-invariant étale path from `a` to `b`.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§5–7.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} {a b : T ⟶ S}

/-- **Base change functors and étale paths.** Let `T` be preconnected, with a geometric point `y`.
Base change of finite étale schemes along `a : T ⟶ S` and along `b : T ⟶ S` are isomorphic functors
exactly when some étale path in `S` from the image of `y` under `a` to its image under `b` carries
the homomorphism of étale fundamental groups induced by `a` to the one induced by `b`. -/
theorem nonempty_pullback_iso_iff [PreconnectedSpace T] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {y : Spec (.of Ω) ⟶ T} {x₀ x₁ : Spec (.of Ω) ⟶ S} (ha : y ≫ a = x₀) (hb : y ≫ b = x₁) :
    Nonempty (pullback a ≅ pullback b) ↔ ∃ ε : fiber x₀ ≅ fiber x₁, ∀ σ : Aut (fiber y),
      ε.conjAut (mapAutFiber a ha σ) = mapAutFiber b hb σ := by
  subst ha hb
  have : ConnectedSpace T := { toNonempty := ⟨y default⟩ }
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

end TauCeti.FiniteEtaleScheme
