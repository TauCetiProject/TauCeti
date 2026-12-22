/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism

/-!
# The arithmetic fundamental group sequence of a scheme over a field

Let `p : X ⟶ Spec k` be a scheme over a field `k`, let `g : Spec K ⟶ Spec k` be a geometric point
with `K` separably closed, for instance an algebraic closure of `k`, and let `X_K = X ×_k K`. For
a geometric point `x : Spec Ω ⟶ X_K` the projection `X_K ⟶ X` and `p` induce continuous
homomorphisms of étale fundamental groups

`π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x)`,

whose last term is the absolute Galois group of `k`
(`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`). This file proves the parts of the
arithmetic fundamental group sequence that do not need finite étale covers of `X_K` to be
descended to finite extensions of `k`:

* the composite of the two homomorphisms is trivial, since it factors through the fundamental
  group of `Spec K`;
* if `X_K` is connected, the second homomorphism is surjective: a connected finite étale
  `k`-scheme `Y` is a point, a lift of `g` to `Y` is therefore surjective, and `X ×_k Y` is
  the image of `X_K`, so it is connected;
* a `k`-rational point `a : Spec k ⟶ X` gives a continuous section of the second homomorphism.

The section depends on an étale path. The point `a` has a canonical lift `a_K : Spec K ⟶ X_K`, and
an étale path `γ` from `a_K` to `x` in `X_K` moves the homomorphism `π₁(Spec k) → π₁(X)`
induced by `a` to the base point `x`. The image of `γ` in `Spec k` does not depend on `γ`, because
étale paths in `Spec K` are unique. Hence for a second path `γ'` the section changes by conjugation
by the image of the loop `γ⁻¹γ'` of `X_K`. Without the restriction to paths coming from `X_K`,
changing the path would also change the identification of the source.

The section is a case of the homomorphism `TauCeti.FiniteEtaleScheme.mapAutFiberSection` of a
section of a morphism of schemes, and its path dependence uses that étale paths in the spectrum
of a separably closed field are unique
(`TauCeti.FiniteEtaleScheme.subsingleton_fiber_iso_of_isSepClosed`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.rationalPointSection`: the section of `π₁(X, x) → π₁(Spec k, x)`
  given by a rational point `a` and an étale path from `a_K` to `x` in `X_K`.

## Main results

* `TauCeti.FiniteEtaleScheme.mapAutFiber_surjective_of_connectedSpace_pullback`: if `X_K` is
  connected, `π₁(X) → π₁(Spec k)` is surjective.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_mapAutFiber_fst`: the composite
  `π₁(X_K) → π₁(X) → π₁(Spec k)` is trivial.
* `TauCeti.FiniteEtaleScheme.mapFiberIso_mapFiberIso_fst_eq`: étale paths in `X_K` with the same
  ends have the same image in `Spec k`.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_rationalPointSection`: `rationalPointSection` is a
  section.
* `TauCeti.FiniteEtaleScheme.exists_rationalPointSection_eq_conj`: another path changes the
  section by conjugation by an element of `π₁(X_K, x)`.

## References

* A. Grothendieck, *SGA 1*, Exposé IX, Theorem 6.1.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

section Surjective

variable {k K : Type u} [Field k] [Field K] [IsSepClosed K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))

/-- If `X_K` is connected, base change along `X ⟶ Spec k` preserves connected finite étale
schemes. -/
theorem preservesIsConnected_pullback_of_connectedSpace_pullback
    [ConnectedSpace ↥(Limits.pullback p g)] : PreservesIsConnected (pullback p) where
  preserves {Y} hY := by
    -- `Y` is a point, as it is connected and finite over a field.
    have := (isConnected_iff_connectedSpace Y).1 hY
    have : IsLocallyArtinian Y.obj.left := .of_locallyQuasiFinite Y.obj.hom
    have : Subsingleton Y.obj.left := PreconnectedSpace.trivial_of_discrete
    -- Hence a lift `t` of the geometric point `g` to `Y` is surjective, and so is its base change
    -- `X_K ⟶ Y ×_k X`.
    obtain ⟨z⟩ := nonempty_fiber_of_isConnected (fiber g) Y
    let t := (fiberCompInclIso g).hom.app Y z
    have ht : t.left ≫ Y.obj.hom = g := Over.w t
    have : Surjective t.left :=
      ⟨Function.surjective_to_subsingleton (α := Spec (.of K)) (β := Y.obj.left) _⟩
    have sq := IsPullback.of_right (h₁₁ := Limits.pullback.lift (Limits.pullback.snd p g ≫ t.left)
        (Limits.pullback.fst p g) (by simp [ht, Limits.pullback.condition]))
      (h₁₂ := Limits.pullback.snd Y.obj.hom p) (v₁₁ := Limits.pullback.snd p g)
      (h₂₁ := t.left) (h₂₂ := Y.obj.hom) (v₁₂ := Limits.pullback.fst Y.obj.hom p) (v₁₃ := p)
      (by simpa [ht] using IsPullback.of_hasPullback p g) (by simp)
      (IsPullback.of_hasPullback Y.obj.hom p).flip
    have hq := MorphismProperty.of_isPullback (P := @Surjective) sq.flip ‹_›
    -- The base change of `Y` is the scheme `Y ×_k X`, as in
    -- `mapAutFiber_surjective_of_geometricallyConnected`.
    rw [isConnected_iff_connectedSpace,
      (congrArg Over.left (pullback_obj_obj p Y)).trans (Over.pullback_obj_left p Y.obj)]
    exact hq.surj.connectedSpace (Scheme.Hom.continuous _)

/-- **The étale fundamental group of a geometrically connected scheme over a field maps onto the
absolute Galois group.** Let `X` be a scheme over a field `k` such that `X ×_k K` is connected for
some separably closed extension `K` of `k`. Then `π₁(X, x) → π₁(Spec k, y)` is surjective. -/
theorem mapAutFiber_surjective_of_connectedSpace_pullback
    [ConnectedSpace ↥(Limits.pullback p g)] {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (h : x ≫ p = y) : Function.Surjective (mapAutFiber p h) := by
  have : ConnectedSpace X :=
    (Limits.pullback.fst p g).surjective.connectedSpace (Scheme.Hom.continuous _)
  exact (mapAutFiber_surjective_iff p h).2
    (preservesIsConnected_pullback_of_connectedSpace_pullback p g)

/-- Étale paths in `X_K` with the same ends have the same image in `Spec k`, as their images in
`Spec K` agree. -/
theorem mapFiberIso_mapFiberIso_fst_eq {x : Spec (.of Ω) ⟶ Limits.pullback p g}
    {x' : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = y)
    {x₀ : Spec (.of Ω') ⟶ Limits.pullback p g} {x₀' : Spec (.of Ω') ⟶ X}
    {y₀ : Spec (.of Ω') ⟶ Spec (.of k)} (hx₀ : x₀ ≫ Limits.pullback.fst p g = x₀')
    (hy₀ : x₀' ≫ p = y₀) (γ γ' : fiber x₀ ≅ fiber x) :
    mapFiberIso p hy₀ hy (mapFiberIso (Limits.pullback.fst p g) hx₀ hx γ) =
      mapFiberIso p hy₀ hy (mapFiberIso (Limits.pullback.fst p g) hx₀ hx γ') := by
  subst hx hy hx₀ hy₀
  -- The composite `fst ≫ p` is `snd ≫ g`. To rewrite with this equation under `mapFiberIso`, whose
  -- compatibility proofs depend on the morphism, the morphism is generalised to `q` first.
  have h : ∀ {q : Limits.pullback p g ⟶ Spec (.of k)} (_ : Limits.pullback.snd p g ≫ g = q)
      (hq₀ : x₀ ≫ q = (x₀ ≫ Limits.pullback.fst p g) ≫ p)
      (hq : x ≫ q = (x ≫ Limits.pullback.fst p g) ≫ p),
      mapFiberIso q hq₀ hq γ = mapFiberIso q hq₀ hq γ' := by
    rintro _ rfl hq₀ hq
    -- The images factor through `Spec K`, where étale paths are unique.
    rw [mapFiberIso_comp (Limits.pullback.snd p g) g rfl rfl (by simpa using hq₀)
      (by simpa using hq), mapFiberIso_comp (Limits.pullback.snd p g) g rfl rfl
      (by simpa using hq₀) (by simpa using hq)]
    exact congrArg _ (Subsingleton.elim _ _)
  have h' := h Limits.pullback.condition.symm (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm
  rwa [mapFiberIso_comp (Limits.pullback.fst p g) p rfl rfl rfl rfl,
    mapFiberIso_comp (Limits.pullback.fst p g) p rfl rfl rfl rfl] at h'

/-- **The composite `π₁(X_K) → π₁(X) → π₁(Spec k)` is trivial**, for `K` separably closed. -/
@[simp]
theorem mapAutFiber_mapAutFiber_fst {x : Spec (.of Ω) ⟶ Limits.pullback p g}
    {x' : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = y) (σ : Aut (fiber x)) :
    mapAutFiber p hy (mapAutFiber (Limits.pullback.fst p g) hx σ) = 1 := by
  ext1
  rw [mapAutFiber_apply_asIso, mapAutFiber_apply_asIso,
    mapFiberIso_mapFiberIso_fst_eq p g hx hy hx hy σ.asIso (Iso.refl _), mapFiberIso_refl,
    mapFiberIso_refl, Aut.one_asIso]

end Surjective

section RationalPoint

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k)) (a : Spec (.of k) ⟶ X)
  (ha : a ≫ p = 𝟙 _)

/-- The geometric point `a_K : Spec K ⟶ X ×_k K` over a `k`-rational point `a` of `X`. -/
noncomputable def rationalGeometricPoint : Spec (.of K) ⟶ Limits.pullback p g :=
  Limits.pullback.lift (g ≫ a) (𝟙 _)
    (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])

/-- The geometric point `a_K` lies over the rational point `a`. -/
@[reassoc (attr := simp)]
theorem rationalGeometricPoint_fst :
    rationalGeometricPoint p g a ha ≫ Limits.pullback.fst p g = g ≫ a :=
  Limits.pullback.lift_fst _ _ _

/-- The geometric point `a_K` is a point over the identity of `Spec K`. -/
@[reassoc (attr := simp)]
theorem rationalGeometricPoint_snd :
    rationalGeometricPoint p g a ha ≫ Limits.pullback.snd p g = 𝟙 _ :=
  Limits.pullback.lift_snd _ _ _

variable [IsSepClosed K] {x : Spec (.of Ω) ⟶ Limits.pullback p g} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)} (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = y)

/-- **The section given by a rational point.** A `k`-rational point `a` of `X` and an étale path
`γ` in `X_K` from the geometric point `a_K` over `a` to `x` give a continuous homomorphism
`s_a : π₁(Spec k, x) → π₁(X, x)`, which is a section of the homomorphism induced by
`X ⟶ Spec k` (`mapAutFiber_rationalPointSection`). -/
noncomputable def rationalPointSection (γ : fiber (rationalGeometricPoint p g a ha) ≅ fiber x) :
    Aut (fiber y) →ₜ* Aut (fiber x') :=
  mapAutFiberSection p a (y₀ := g) rfl (by rw [Category.assoc, ha, Category.comp_id]) hy
    (mapFiberIso (Limits.pullback.fst p g) (rationalGeometricPoint_fst p g a ha) hx γ)

/-- `rationalPointSection` is `mapAutFiberSection` for the image in `X` of the path in `X_K`. -/
theorem rationalPointSection_def (γ : fiber (rationalGeometricPoint p g a ha) ≅ fiber x) :
    rationalPointSection p g a ha hx hy γ =
      mapAutFiberSection p a (y₀ := g) rfl (by rw [Category.assoc, ha, Category.comp_id]) hy
        (mapFiberIso (Limits.pullback.fst p g) (rationalGeometricPoint_fst p g a ha) hx γ) :=
  (rfl)

/-- **The homomorphism `s_a` of a rational point is a section** of
`π₁(X, x) → π₁(Spec k, x)`. -/
@[simp]
theorem mapAutFiber_rationalPointSection
    (γ : fiber (rationalGeometricPoint p g a ha) ≅ fiber x) (σ : Aut (fiber y)) :
    mapAutFiber p hy (rationalPointSection p g a ha hx hy γ σ) = σ :=
  mapAutFiber_mapAutFiberSection p a _ _ hy ha _ σ

/-- **The section of a rational point is unique up to conjugation by the geometric fundamental
group.** For a fixed rational point `a`, replacing the étale path `γ` in `X_K` by `γ'` changes the
section `s_a` by conjugation by the image of an element of `π₁(X_K, x)`. -/
theorem exists_rationalPointSection_eq_conj
    (γ γ' : fiber (rationalGeometricPoint p g a ha) ≅ fiber x) :
    ∃ δ : Aut (fiber x), ∀ σ : Aut (fiber y),
      rationalPointSection p g a ha hx hy γ' σ =
        mapAutFiber (Limits.pullback.fst p g) hx δ * rationalPointSection p g a ha hx hy γ σ *
          (mapAutFiber (Limits.pullback.fst p g) hx δ)⁻¹ := by
  refine ⟨.of (γ.symm ≪≫ γ'), fun σ ↦ ?_⟩
  have hδ : mapAutFiber (Limits.pullback.fst p g) hx (.of (γ.symm ≪≫ γ')) =
      .of ((mapFiberIso (Limits.pullback.fst p g) (rationalGeometricPoint_fst p g a ha) hx γ).symm
        ≪≫ mapFiberIso (Limits.pullback.fst p g) (rationalGeometricPoint_fst p g a ha) hx γ') := by
    ext1
    rw [mapAutFiber_apply_asIso]
    simp only [← mapFiberIso_symm]
    exact mapFiberIso_trans _ hx (rationalGeometricPoint_fst p g a ha) hx _ _
  rw [hδ]
  exact mapAutFiberSection_eq_conj p a _ _ hy (mapFiberIso_mapFiberIso_fst_eq p g hx hy _ _ γ γ') σ

end RationalPoint

end TauCeti.FiniteEtaleScheme
