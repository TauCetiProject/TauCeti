/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.CategoryTheory.Aut.Torsor

/-!
# Homomorphisms of étale fundamental groups along a morphism and an étale path

Let `f : T ⟶ S` be a morphism of schemes, `x` a geometric point of `T` and `y` a geometric point of
`S`, which need not be the image of `x` and may be defined over another separably closed field. An
étale path `γ` in `S` from the image of `x` to `y` gives a continuous homomorphism

`mapAutFiberPath f hx γ : π₁(T, x) →ₜ* π₁(S, y)`,

the homomorphism `mapAutFiber` induced by `f`, followed by conjugation by `γ`. Another path changes
it by conjugation by an element of `π₁(S, y)` (`mapAutFiberPath_eq_conj`), and these homomorphisms
compose, with the evident composite of paths (`mapAutFiberPath_mapAutFiberPath`).

The image of `mapAutFiberPath f hx γ` acts transitively on the geometric fibre of a finite étale
`S`-scheme `Y` exactly when `π₁(T, x)` does so on that of the base change `Y ×_S T`
(`isPretransitive_range_mapAutFiberPath_iff`), for instance when `T` and `Y ×_S T` are connected.

If `f` has a section `s`, an étale path `γ` in `T` from a point of `s` to `x` gives a section
`mapAutFiberSection f s hs hf hx γ` of `π₁(T, x) → π₁(S, y)`, with the same image as
`mapAutFiberPath s hs γ` (`range_mapAutFiberSection`). For a morphism `g` of schemes with
sections, the homomorphism `mapAutFiberPath g` carries the section for one path to the section for
the composite path (`mapAutFiberPath_mapAutFiberSection`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.mapAutFiberPath`: the homomorphism of étale fundamental groups given
  by a morphism of schemes and an étale path in the target.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §7.
-/

public section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T U : Scheme.{u}} {Ω Ω' Ω'' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω']
  [IsSepClosed Ω'] [Field Ω''] [IsSepClosed Ω'']

/-- The continuous homomorphism `π₁(T, x) →ₜ* π₁(S, y)` given by a morphism `f : T ⟶ S` and an
étale path `γ` in `S` from the image `y₀` of `x` to `y`: the homomorphism induced by `f`, followed
by conjugation by `γ`. -/
noncomputable def mapAutFiberPath (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y₀ : Spec (.of Ω) ⟶ S}
    (hx : x ≫ f = y₀) {y : Spec (.of Ω') ⟶ S} (γ : fiber y₀ ≅ fiber y) :
    Aut (fiber x) →ₜ* Aut (fiber y) :=
  γ.continuousConjAut.toContinuousMonoidHom.comp (mapAutFiber f hx)

section Path

variable (f : T ⟶ S) {x : Spec (.of Ω) ⟶ T} {y₀ : Spec (.of Ω) ⟶ S} (hx : x ≫ f = y₀)
  {y : Spec (.of Ω') ⟶ S}

theorem mapAutFiberPath_apply (γ : fiber y₀ ≅ fiber y) (σ : Aut (fiber x)) :
    mapAutFiberPath f hx γ σ = γ.conjAut (mapAutFiber f hx σ) := by
  simp [mapAutFiberPath]

/-- For the constant path, `mapAutFiberPath` is `mapAutFiber`. -/
@[simp]
theorem mapAutFiberPath_refl : mapAutFiberPath f hx (Iso.refl _) = mapAutFiber f hx := by
  ext σ : 2
  rw [mapAutFiberPath_apply]
  ext1
  rw [Iso.conjAut_apply, Iso.refl_symm, Iso.trans_refl, Iso.refl_trans]

/-- For the identity of `S`, `mapAutFiberPath` is conjugation by the path. -/
@[simp]
theorem mapAutFiberPath_id {y₁ : Spec (.of Ω) ⟶ S} (h : y₁ ≫ 𝟙 S = y₁) (γ : fiber y₁ ≅ fiber y) :
    mapAutFiberPath (𝟙 S) h γ = γ.continuousConjAut.toContinuousMonoidHom := by
  ext σ : 2
  rw [mapAutFiberPath_apply, mapAutFiber_id]
  simp

/-- **Dependence on the path.** Another path from `y₀` to `y` changes `mapAutFiberPath` by
conjugation by a loop at `y`. -/
theorem mapAutFiberPath_eq_conj (γ γ' : fiber y₀ ≅ fiber y) (σ : Aut (fiber x)) :
    mapAutFiberPath f hx γ' σ =
      .of (γ.symm ≪≫ γ') * mapAutFiberPath f hx γ σ * (.of (γ.symm ≪≫ γ'))⁻¹ := by
  rw [mapAutFiberPath_apply, mapAutFiberPath_apply, Iso.conjAut_eq_conj γ γ', Iso.sdiv_def]

/-- Following the path `γ` by a loop `τ` at `y` conjugates `mapAutFiberPath` by `τ`. -/
theorem mapAutFiberPath_trans_asIso (γ : fiber y₀ ≅ fiber y) (τ : Aut (fiber y))
    (σ : Aut (fiber x)) :
    mapAutFiberPath f hx (γ ≪≫ τ.asIso) σ = τ * mapAutFiberPath f hx γ σ * τ⁻¹ := by
  rw [mapAutFiberPath_eq_conj f hx γ, Iso.symm_self_id_assoc]

/-- **Dependence on the point of the source.** For an étale path `β` in `T` from `x` to `x₂`, the
homomorphism of `f` with the path `γ` at `x₂`, preceded by conjugation by `β`, is the homomorphism
at `x` with the path `f(β)` followed by `γ`. -/
theorem mapAutFiberPath_conjAut {x₂ : Spec (.of Ω'') ⟶ T} {y₂ : Spec (.of Ω'') ⟶ S}
    (hx₂ : x₂ ≫ f = y₂) (β : fiber x ≅ fiber x₂) (γ : fiber y₂ ≅ fiber y) (σ : Aut (fiber x)) :
    mapAutFiberPath f hx₂ γ (β.conjAut σ) =
      mapAutFiberPath f hx (mapFiberIso f hx hx₂ β ≪≫ γ) σ := by
  rw [mapAutFiberPath_apply, mapAutFiberPath_apply, mapAutFiber_conjAut f hx hx₂,
    Iso.trans_conjAut]

/-- **Composition.** The homomorphisms of `f` with the path `γ` and of `g` with the path `δ` compose
to the homomorphism of `f ≫ g` with the path `g(γ)` followed by `δ`. -/
theorem mapAutFiberPath_mapAutFiberPath {g : S ⟶ U} {h : T ⟶ U} (hfg : f ≫ g = h)
    {z₀ : Spec (.of Ω) ⟶ U} {z₁ : Spec (.of Ω') ⟶ U} {z : Spec (.of Ω'') ⟶ U} (hy₀ : y₀ ≫ g = z₀)
    (hy : y ≫ g = z₁) (hxz : x ≫ h = z₀) (γ : fiber y₀ ≅ fiber y) (δ : fiber z₁ ≅ fiber z)
    (σ : Aut (fiber x)) :
    mapAutFiberPath g hy δ (mapAutFiberPath f hx γ σ) =
      mapAutFiberPath h hxz (mapFiberIso g hy₀ hy γ ≪≫ δ) σ := by
  rw [mapAutFiberPath_apply, mapAutFiberPath_apply, mapAutFiberPath_apply,
    mapAutFiber_conjAut g hy₀ hy, mapAutFiber_mapAutFiber hfg hx hy₀ hxz, Iso.trans_conjAut]

/-- The image under `g` of the homomorphism of `f` with the path `γ`. -/
theorem mapAutFiber_mapAutFiberPath {g : S ⟶ U} {h : T ⟶ U} (hfg : f ≫ g = h)
    {z₀ : Spec (.of Ω) ⟶ U} {z₁ : Spec (.of Ω') ⟶ U} (hy₀ : y₀ ≫ g = z₀) (hy : y ≫ g = z₁)
    (hxz : x ≫ h = z₀) (γ : fiber y₀ ≅ fiber y) (σ : Aut (fiber x)) :
    mapAutFiber g hy (mapAutFiberPath f hx γ σ) =
      (mapFiberIso g hy₀ hy γ).conjAut (mapAutFiber h hxz σ) := by
  rw [mapAutFiberPath_apply, mapAutFiber_conjAut g hy₀ hy, mapAutFiber_mapAutFiber hfg hx hy₀ hxz]

/-- The image of `π₁(T, x)` in `π₁(S, y)`, for any étale path from the image of `x` to `y`, acts
transitively on the geometric fibre at `y` of a finite étale `S`-scheme `Y` if and only if
`π₁(T, x)` acts transitively on the geometric fibre at `x` of the base change `Y ×_S T`. -/
theorem isPretransitive_range_mapAutFiberPath_iff (γ : fiber y₀ ≅ fiber y)
    (Y : FiniteEtaleScheme S) :
    MulAction.IsPretransitive (mapAutFiberPath f hx γ).toMonoidHom.range ((fiber y).obj Y) ↔
      MulAction.IsPretransitive (Aut (fiber x)) ((fiber x).obj ((pullback f).obj Y)) := by
  subst hx
  let e : (fiber x).obj ((pullback f).obj Y) ≅ (fiber y).obj Y :=
    (pullbackCompFiberIso f x ≪≫ γ).app Y
  -- The bijection `e` is equivariant along `mapAutFiberPath f _ γ`.
  have he (σ : Aut (fiber x)) (w : (fiber x).obj ((pullback f).obj Y)) :
      mapAutFiberPath f rfl γ σ • e.hom w = e.hom (σ • w) := by
    rw [mapAutFiberPath_apply, mapAutFiber_eq_conjAut, eqToIso_refl, Iso.trans_refl,
      ← Iso.trans_conjAut]
    -- On the fibre of `(pullback f).obj Y` the restriction of `σ` along `pullback f` acts as `σ` by
    -- definition of whiskering.
    exact Iso.conjAut_smul_hom_app _
      (((Functor.whiskeringLeft _ _ _).obj (pullback f)).mapAut (fiber x) σ) w
  let e' : (fiber x).obj ((pullback f).obj Y)
      →ₑ[(mapAutFiberPath f rfl γ).toMonoidHom.rangeRestrict] (fiber y).obj Y :=
    ⟨e.hom, fun σ w ↦ (he σ w).symm⟩
  exact (MulAction.isPretransitive_congr (f := e') (MonoidHom.rangeRestrict_surjective _)
    (ConcreteCategory.bijective_of_isIso e.hom)).symm

/-- For a section `s` of `f` and an étale path `γ` in `T` from a point of `s` to `x`, the section
`π₁(S, y) →ₜ* π₁(T, x)` of `mapAutFiber f` given by `s` and `γ` has the same image as the
homomorphism of `s` with the path `γ`. -/
theorem range_mapAutFiberSection (s : S ⟶ T) {z₀ : Spec (.of Ω') ⟶ S} {x₀ : Spec (.of Ω') ⟶ T}
    (hs : z₀ ≫ s = x₀) (hf : x₀ ≫ f = z₀) (γ : fiber x₀ ≅ fiber x) :
    (mapAutFiberSection f s hs hf hx γ).toMonoidHom.range =
      (mapAutFiberPath s hs γ).toMonoidHom.range := by
  ext τ
  rw [MonoidHom.mem_range, MonoidHom.mem_range]
  -- The two homomorphisms differ by the conjugation along the image of `γ` in `S`.
  exact (mapFiberIso f hf hx γ).symm.conjAut.toEquiv.exists_congr fun σ ↦ Eq.congr_left <|
    (mapAutFiberSection_apply f s hs hf hx γ σ).trans (mapAutFiberPath_apply s hs γ _).symm

end Path

/-- **Naturality of sections of fundamental groups.** Let `f : T ⟶ S` and `f' : T' ⟶ S'` be
morphisms with sections `s` and `s'`, and let `g : T' ⟶ T` and `r : S' ⟶ S` be compatible with
`f`, `f'` and with `s`, `s'`. Let `α` be an étale path in `T'` from `s'(y₀)` to `x'`, and `γ` one in
`T` from `g(x')` to `x`. The homomorphisms of `g` with the path `γ`, and of `r` with the image of
`γ`, carry the section of `s'` with the path `α` to the section of `s` with the path `g(α)` followed
by `γ`. -/
theorem mapAutFiberPath_mapAutFiberSection {T' S' : Scheme.{u}} {f : T ⟶ S} {s : S ⟶ T}
    {f' : T' ⟶ S'} {s' : S' ⟶ T'} {g : T' ⟶ T} {r : S' ⟶ S} (hg : g ≫ f = f' ≫ r)
    (hsg : s' ≫ g = r ≫ s) {y₀ : Spec (.of Ω'') ⟶ S'} {x₀ : Spec (.of Ω'') ⟶ T'}
    {z₀ : Spec (.of Ω'') ⟶ S} {w₀ : Spec (.of Ω'') ⟶ T} (hs' : y₀ ≫ s' = x₀) (hf' : x₀ ≫ f' = y₀)
    (hr₀ : y₀ ≫ r = z₀) (hg₀ : x₀ ≫ g = w₀) (hs : z₀ ≫ s = w₀) (hf : w₀ ≫ f = z₀)
    {x' : Spec (.of Ω') ⟶ T'} {y' : Spec (.of Ω') ⟶ S'} (hx' : x' ≫ f' = y')
    {w₁ : Spec (.of Ω') ⟶ T} {z₁ : Spec (.of Ω') ⟶ S} (hg₁ : x' ≫ g = w₁) (hr₁ : y' ≫ r = z₁)
    (hw₁ : w₁ ≫ f = z₁) {x : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (hx : x ≫ f = y)
    (α : fiber x₀ ≅ fiber x') (γ : fiber w₁ ≅ fiber x) (σ : Aut (fiber y')) :
    mapAutFiberPath g hg₁ γ (mapAutFiberSection f' s' hs' hf' hx' α σ) =
      mapAutFiberSection f s hs hf hx (mapFiberIso g hg₀ hg₁ α ≪≫ γ)
        (mapAutFiberPath r hr₁ (mapFiberIso f hw₁ hx γ) σ) := by
  have h₀ : x₀ ≫ f' ≫ r = z₀ := by rw [reassoc_of% hf', hr₀]
  have h₁ : x' ≫ f' ≫ r = z₁ := by rw [reassoc_of% hx', hr₁]
  -- The image in `S` of the path `g(α)` is the image under `r` of the path `f'(α)`.
  have hα : mapFiberIso f hf hw₁ (mapFiberIso g hg₀ hg₁ α) =
      mapFiberIso r hr₀ hr₁ (mapFiberIso f' hf' hx' α) := by
    rw [mapFiberIso_mapFiberIso hg hg₀ hg₁ hf hw₁ h₀ h₁,
      mapFiberIso_mapFiberIso rfl hf' hx' hr₀ hr₁ h₀ h₁]
  -- On the source, moving `σ` back along the image of `g(α)γ` cancels the image of `γ`, and leaves
  -- the image under `r` of `σ` moved back along `f'(α)`.
  have hsource : (mapFiberIso f hf hx (mapFiberIso g hg₀ hg₁ α ≪≫ γ)).symm.conjAut
      (mapAutFiberPath r hr₁ (mapFiberIso f hw₁ hx γ) σ) =
        mapAutFiber r hr₀ ((mapFiberIso f' hf' hx' α).symm.conjAut σ) := by
    rw [mapAutFiber_conjAut r hr₁ hr₀, mapFiberIso_symm r hr₀ hr₁, ← hα, mapAutFiberPath_apply,
      ← Iso.trans_conjAut, mapFiberIso_trans f hf hw₁ hx, Iso.trans_symm, Iso.self_symm_id_assoc]
  -- On the target, `g ∘ s' = s ∘ r`, and conjugating by `g(α)` and then by `γ` is conjugating by
  -- the composite path.
  have htarget (τ : Aut (fiber y₀)) : mapAutFiberPath g hg₁ γ (α.conjAut (mapAutFiber s' hs' τ)) =
      (mapFiberIso g hg₀ hg₁ α ≪≫ γ).conjAut (mapAutFiber s hs (mapAutFiber r hr₀ τ)) := by
    have hrs : y₀ ≫ r ≫ s = w₀ := by rw [reassoc_of% hr₀, hs]
    rw [mapAutFiberPath_apply, mapAutFiber_conjAut g hg₀ hg₁, ← Iso.trans_conjAut,
      mapAutFiber_mapAutFiber hsg hs' hg₀ hrs, mapAutFiber_mapAutFiber rfl hr₀ hs hrs]
  rw [mapAutFiberSection_apply, mapAutFiberSection_apply, htarget, hsource]

end TauCeti.FiniteEtaleScheme
