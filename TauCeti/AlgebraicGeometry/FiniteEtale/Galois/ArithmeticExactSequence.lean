/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FieldExtension
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Homomorphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ShortExact

/-!
# The arithmetic fundamental group sequence of a scheme over a field

Let `p : X ⟶ Spec k` be a scheme over a field `k`, let `g : Spec K ⟶ Spec k` be a geometric point
with `K` separably closed, for instance an algebraic closure of `k`, and let `X_K = X ×_k K`. For
a geometric point `x : Spec Ω ⟶ X_K` the projection `X_K ⟶ X` and `p` induce continuous
homomorphisms of étale fundamental groups

`π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x)`,

whose last term is the absolute Galois group of `k`
(`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`). This file proves:

* the composite of the two homomorphisms is trivial, since it factors through the fundamental
  group of `Spec K`;
* if `X_K` is connected, the second homomorphism is surjective: a connected finite étale
  `k`-scheme `Y` is a point, a lift of `g` to `Y` is therefore surjective, and `X ×_k Y` is
  the image of `X_K`, so it is connected;
* if moreover `K` is algebraic over `k` and `X` is quasi-compact and quasi-separated, then
  `1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x) → 1` is a short exact sequence of topological groups.
  The remaining parts, injectivity of the first homomorphism and that its image contains the kernel
  of the second, need finite étale covers of `X_K` to be descended to finite extensions of `k`. They
  are proved in `TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FieldExtension`;
* a `k`-rational point `a : Spec k ⟶ X` gives a continuous section of the second homomorphism.

The exact sequence defines a continuous outer action of `Gal(k^sep/k)` on `π₁(X_K, x)`, without
choosing a section. The class of conjugation by the section of any rational point gives the same
outer action.

The section depends on an étale path. The point `a` has a canonical lift `a_K : Spec K ⟶ X_K`, the
section `CategoryTheory.Limits.pullbackSection` of `X_K ⟶ Spec K` with first projection `g ≫ a`, and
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
* `TauCeti.FiniteEtaleScheme.outerGaloisAction`: the outer action of the absolute Galois group on
  the étale fundamental group of `X_K`.

## Main results

* `TauCeti.FiniteEtaleScheme.mapAutFiber_surjective_of_connectedSpace_pullback`: if `X_K` is
  connected, `π₁(X) → π₁(Spec k)` is surjective.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_mapAutFiber_fst`: the composite
  `π₁(X_K) → π₁(X) → π₁(Spec k)` is trivial.
* `TauCeti.FiniteEtaleScheme.arithmeticExactSequence`: the short exact sequence
  `1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x) → 1` of topological groups.
* `TauCeti.FiniteEtaleScheme.arithmeticExactSequence_gal`: the same sequence with last term the
  absolute Galois group.
* `TauCeti.FiniteEtaleScheme.outerGaloisAction_apply`: the outer Galois action in terms of the outer
  action of `π₁(Spec k, x)`.
* `TauCeti.FiniteEtaleScheme.continuous_outerGaloisAction`: the outer action is continuous.
* `TauCeti.FiniteEtaleScheme.outerAction_eq_mk_conjAct_rationalPointSection`: the outer action is
  given by conjugation by the section of a rational point.
* `TauCeti.FiniteEtaleScheme.mapFiberIso_mapFiberIso_fst_eq`: étale paths in `X_K` with the same
  ends have the same image in `Spec k`.
* `TauCeti.FiniteEtaleScheme.mapAutFiber_rationalPointSection`: `rationalPointSection` is a
  section.
* `TauCeti.FiniteEtaleScheme.rationalPointSection_eq_conj`: another path `γ'` changes the
  section by conjugation by the image of the loop `γ⁻¹γ'` of `X_K`.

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

/-- The image in `Spec k` of an étale path of `X_K` is constant if the ends of the path have the
same image in `Spec K`. -/
theorem mapFiberIso_mapFiberIso_fst_eq_refl {x x₀ : Spec (.of Ω) ⟶ Limits.pullback p g}
    {x' x₀' : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ Spec (.of k)}
    (h : x₀ ≫ Limits.pullback.snd p g = x ≫ Limits.pullback.snd p g)
    (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = y)
    (hx₀ : x₀ ≫ Limits.pullback.fst p g = x₀') (hy₀ : x₀' ≫ p = y) (γ : fiber x₀ ≅ fiber x) :
    mapFiberIso p hy₀ hy (mapFiberIso (Limits.pullback.fst p g) hx₀ hx γ) = Iso.refl _ := by
  have hz : (x ≫ Limits.pullback.snd p g) ≫ g = y := by
    rw [Category.assoc, ← Limits.pullback.condition, reassoc_of% hx, hy]
  rw [mapFiberIso_mapFiberIso rfl hx₀ hx hy₀ hy (by rw [reassoc_of% hx₀, hy₀])
      (by rw [reassoc_of% hx, hy]),
    ← mapFiberIso_mapFiberIso Limits.pullback.condition.symm h rfl hz hz,
    Subsingleton.elim (mapFiberIso (Limits.pullback.snd p g) h rfl γ) (Iso.refl _),
    mapFiberIso_refl]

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

variable [IsSepClosed K] {x : Spec (.of Ω) ⟶ Limits.pullback p g} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)} (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = y)

/-- **The section given by a rational point.** A `k`-rational point `a` of `X` and an étale path
`γ` in `X_K` from the geometric point `a_K` over `a` to `x` give a continuous homomorphism
`s_a : π₁(Spec k, x) → π₁(X, x)`, which is a section of the homomorphism induced by
`X ⟶ Spec k` (`mapAutFiber_rationalPointSection`). -/
noncomputable def rationalPointSection
    (γ : fiber (Limits.pullbackSection p g (g ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    Aut (fiber y) →ₜ* Aut (fiber x') :=
  mapAutFiberSection p a (y₀ := g) rfl (by rw [Category.assoc, ha, Category.comp_id]) hy
    (mapFiberIso (Limits.pullback.fst p g) (Limits.pullbackSection_fst p g _ _) hx γ)

/-- `rationalPointSection` is `mapAutFiberSection` for the image in `X` of the path in `X_K`. -/
theorem rationalPointSection_def
    (γ : fiber (Limits.pullbackSection p g (g ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) :
    rationalPointSection p g a ha hx hy γ =
      mapAutFiberSection p a (y₀ := g) rfl (by rw [Category.assoc, ha, Category.comp_id]) hy
        (mapFiberIso (Limits.pullback.fst p g) (Limits.pullbackSection_fst p g _ _) hx γ) :=
  (rfl)

/-- **The homomorphism `s_a` of a rational point is a section** of
`π₁(X, x) → π₁(Spec k, x)`. -/
@[simp]
theorem mapAutFiber_rationalPointSection
    (γ : fiber (Limits.pullbackSection p g (g ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) (σ : Aut (fiber y)) :
    mapAutFiber p hy (rationalPointSection p g a ha hx hy γ σ) = σ :=
  mapAutFiber_mapAutFiberSection p a _ _ hy ha _ σ

/-- **The section of a rational point is unique up to conjugation by the geometric fundamental
group.** For a fixed rational point `a`, replacing the étale path `γ` in `X_K` by `γ'` changes the
section `s_a` by conjugation by the image in `π₁(X, x)` of the loop `γ⁻¹γ'` of `X_K` at `x`. -/
theorem rationalPointSection_eq_conj
    (γ γ' : fiber (Limits.pullbackSection p g (g ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) (σ : Aut (fiber y)) :
    rationalPointSection p g a ha hx hy γ' σ =
      mapAutFiber (Limits.pullback.fst p g) hx (.of (γ.symm ≪≫ γ')) *
        rationalPointSection p g a ha hx hy γ σ *
          (mapAutFiber (Limits.pullback.fst p g) hx (.of (γ.symm ≪≫ γ')))⁻¹ := by
  have hδ : mapAutFiber (Limits.pullback.fst p g) hx (.of (γ.symm ≪≫ γ')) =
      .of ((mapFiberIso (Limits.pullback.fst p g) (Limits.pullbackSection_fst p g _ _) hx γ).symm
        ≪≫ mapFiberIso (Limits.pullback.fst p g) (Limits.pullbackSection_fst p g _ _) hx γ') := by
    ext1
    rw [mapAutFiber_apply_asIso]
    simp only [← mapFiberIso_symm]
    exact mapFiberIso_trans _ hx (Limits.pullbackSection_fst p g _ _) hx _ _
  rw [hδ]
  exact mapAutFiberSection_eq_conj p a _ _ hy (mapFiberIso_mapFiberIso_fst_eq p g hx hy _ _ γ γ') σ

/-- Let the base point be a `K`-valued point `x` of `X_K` over the identity of `Spec K`. Then
`s_a σ` is the image under `a` of the loop `σ` of `Spec k`, transported along the image in `X` of
the étale path `γ`. -/
theorem rationalPointSection_apply {x : Spec (.of K) ⟶ Limits.pullback p g}
    {x' x₀ : Spec (.of K) ⟶ X} (hx : x ≫ Limits.pullback.fst p g = x') (hy : x' ≫ p = g)
    (hx₂ : x ≫ Limits.pullback.snd p g = 𝟙 _) (hx₀ : g ≫ a = x₀)
    (γ : fiber (Limits.pullbackSection p g (g ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) (σ : Aut (fiber g)) :
    rationalPointSection p g a ha hx hy γ σ =
      (mapFiberIso (Limits.pullback.fst p g) ((Limits.pullbackSection_fst p g _ _).trans hx₀) hx
        γ).conjAut (mapAutFiber a hx₀ σ) := by
  subst hx₀
  rw [rationalPointSection_def, mapAutFiberSection_apply,
    mapFiberIso_mapFiberIso_fst_eq_refl p g ((Limits.pullbackSection_snd p g _ _).trans hx₂.symm)]
  congr 2

end RationalPoint

section Exact

variable {k K : Type u} [Field k] [Field K] [IsSepClosed K] [Algebra k K]
  [Algebra.IsAlgebraic k K] {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (p : X ⟶ Spec (.of k)) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)

/-- **The arithmetic fundamental group sequence.** Let `X` be a quasi-compact quasi-separated scheme
over a field `k`, let `K` be a separably closed algebraic extension of `k`, for instance an
algebraic closure, such that `X_K = X ×_k K` is connected, and let `x` be a geometric point of
`X_K`. Then `1 → π₁(X_K, x) → π₁(X, x) → π₁(Spec k, x) → 1` is a short exact sequence of topological
groups. -/
theorem arithmeticExactSequence : TopologicalGroup.IsSES
    (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx).toMonoidHom
    (mapAutFiber p hy).toMonoidHom :=
  .of_compactSpace (mapAutFiber_fst_injective p hx)
    (mapAutFiber_surjective_of_connectedSpace_pullback p (Spec.algebraMap k K) hy) fun _ ↦
      ⟨mem_range_mapAutFiber_fst_of_mapAutFiber_eq_one p hx hy, by
        rintro ⟨σ, rfl⟩
        exact mapAutFiber_mapAutFiber_fst p _ hx hy σ⟩

/-- **The outer action is conjugation by the section of a rational point.** For a rational point `a`
of `X` and an étale path `γ` in `X_K` from `a_K` to `x`, the outer action of `σ` on `π₁(X_K, x)`
defined by the arithmetic fundamental group sequence is the class of conjugation by `s_a σ`. -/
theorem outerAction_eq_mk_conjAct_rationalPointSection (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _)
    (γ : fiber (Limits.pullbackSection p (Spec.algebraMap k K) (Spec.algebraMap k K ≫ a)
      (by rw [Category.assoc, ha, Category.comp_id])) ≅ fiber x) (σ : Aut (fiber y)) :
    (arithmeticExactSequence p hx hy).outerAction σ =
      ((arithmeticExactSequence p hx hy).conjAct
        (rationalPointSection p (Spec.algebraMap k K) a ha hx hy γ σ) :
          ContinuousOut (Aut (fiber x))) :=
  (arithmeticExactSequence p hx hy).outerAction_eq_mk_conjAct
    (mapAutFiber_rationalPointSection p _ a ha hx hy γ σ)

section Galois

variable {F : Type u} [Field F] [IsSepClosed F] [Algebra k F] [IsGalois k F]

/-- **The arithmetic fundamental group sequence with the absolute Galois group.** In the situation
of `arithmeticExactSequence`, let `F` be a separable closure of `k` and `δ` an étale path in
`Spec k` from `Spec F ⟶ Spec k` to the image `y` of `x`. Then
`1 → π₁(X_K, x) → π₁(X, x) → Gal(F/k) → 1` is a short exact sequence of topological groups. -/
theorem arithmeticExactSequence_gal (δ : fiber (Spec.algebraMap k F) ≅ fiber y) :
    TopologicalGroup.IsSES
      (mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx).toMonoidHom
      ((autFiberEquivGal δ).toMulEquiv.toMonoidHom.comp (mapAutFiber p hy).toMonoidHom) :=
  (arithmeticExactSequence p hx hy).comp_continuousMulEquiv _

/-- **The outer Galois action** of the absolute Galois group `Gal(F/k)` on the étale fundamental
group of `X_K`: an automorphism `σ` acts by the class of conjugation by any element of `π₁(X, x)`
over `σ`. -/
noncomputable def outerGaloisAction (δ : fiber (Spec.algebraMap k F) ≅ fiber y) :
    Gal(F/k) →* ContinuousOut (Aut (fiber x)) :=
  (arithmeticExactSequence_gal p hx hy δ).outerAction

/-- The outer Galois action is the outer action of `π₁(Spec k, y)` defined by
`arithmeticExactSequence`, under the identification `autFiberEquivGal δ` of `π₁(Spec k, y)` with
`Gal(F/k)`. -/
theorem outerGaloisAction_apply (δ : fiber (Spec.algebraMap k F) ≅ fiber y) (σ : Gal(F/k)) :
    outerGaloisAction p hx hy δ σ =
      (arithmeticExactSequence p hx hy).outerAction ((autFiberEquivGal δ).symm σ) := by
  rw [← (arithmeticExactSequence p hx hy).outerAction_comp_continuousMulEquiv (autFiberEquivGal δ),
    ContinuousMulEquiv.apply_symm_apply, outerGaloisAction]

/-- An element `τ` of `π₁(X, x)` with Galois automorphism `σ` represents the outer action of `σ`: if
an automorphism `α` of `π₁(X_K, x)` is conjugation by `τ` in `π₁(X, x)`, then `σ` acts by the class
of `α`. -/
theorem outerGaloisAction_eq_mk (δ : fiber (Spec.algebraMap k F) ≅ fiber y) {σ : Gal(F/k)}
    {τ : Aut (fiber x')} (hτ : autFiberEquivGal δ (mapAutFiber p hy τ) = σ)
    {α : ContinuousAut (Aut (fiber x))}
    (hα : ∀ ρ, mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx (α ρ) =
      τ * mapAutFiber (Limits.pullback.fst p (Spec.algebraMap k K)) hx ρ * τ⁻¹) :
    outerGaloisAction p hx hy δ σ = (α : ContinuousOut (Aut (fiber x))) :=
  ((arithmeticExactSequence_gal p hx hy δ).outerAction_eq_mk_conjAct hτ).trans
    (congrArg _ ((arithmeticExactSequence_gal p hx hy δ).eq_conjAct hα).symm)

/-- The outer Galois action is continuous for the quotient of the congruence topology. -/
theorem continuous_outerGaloisAction (δ : fiber (Spec.algebraMap k F) ≅ fiber y) :
    Continuous (outerGaloisAction p hx hy δ) :=
  (arithmeticExactSequence_gal p hx hy δ).continuous_outerAction

end Galois

end Exact

end TauCeti.FiniteEtaleScheme
