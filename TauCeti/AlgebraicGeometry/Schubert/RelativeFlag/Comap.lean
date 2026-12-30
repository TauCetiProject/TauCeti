/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Classified
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified

import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Pullback
import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product

/-!
# Flag bundles along a surjection

Let `p : E' ⟶ E` be an epimorphism of quasi-coherent modules on a scheme `X`, and let
`q : Fin n → ℕ` be a list of quotient ranks, which may be empty or have repeated entries. A nested
family of quotients of `E` becomes a nested family of quotients of `E'` with the same ranks by
composing with `p`. This defines a morphism `E.flagBundle q ⟶ E'.flagBundle q` over `X`,
`AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap`, which on every step is the morphism of
relative Grassmannians `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianComap`. It is
contravariantly functorial in `p`. In particular isomorphic modules have isomorphic flag bundles.

The construction is natural with respect to base change along any `f : Y ⟶ X`. It also compares
the base change maps `AlgebraicGeometry.Scheme.Hom.pullbackFlagBundleHom` of `f`, of `h : Z ⟶ Y` and
of `h ≫ f`, whose sources are the flag bundles of the different but isomorphic modules `h^* f^* E`
and `(h ≫ f)^* E`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap p q`: the morphism
  `E.flagBundle q ⟶ E'.flagBundle q` induced by an epimorphism `p : E' ⟶ E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap_flagBundleπ`: the morphism on each step.
* `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap_flagBundleForget`: it commutes with
  forgetting steps.
* `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleClassifyingHom_flagBundleComap`: on points it
  composes every quotient with the pullback of `p`.
* `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap_id`,
  `AlgebraicGeometry.Scheme.Modules.Hom.flagBundleComap_comp` and
  `AlgebraicGeometry.Scheme.Modules.Hom.isIso_flagBundleComap`: functoriality, and an isomorphism
  of modules induces an isomorphism of flag bundles.
* `AlgebraicGeometry.Scheme.Hom.isPullback_flagBundleComap_pullbackFlagBundleHom`: the morphism
  commutes with base change.
* `AlgebraicGeometry.Scheme.Hom.flagBundleComap_pullbackComp_pullbackFlagBundleHom`: base change of
  flag bundles along a composite.
* `AlgebraicGeometry.Scheme.Hom.isPullback_flagBundleComap_comp_pullbackFlagBundleHom`: for any
  module `M ≅ f^* E`, the flag bundle of `M` is the base change of the flag bundle of `E`.
* `AlgebraicGeometry.Scheme.Hom.flagBundleι_flagBundleComap_pullbackFlagBundleHom`: for an
  epimorphism `φ : f^* E ⟶ M`, the morphism from the flag bundle of `M` to that of `E` on affine
  charts over which the map of sections `s ↦ φ (f^* s)` is a base change.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), (9.9.6),
  p. 398, for the morphism of flag bundles along an epimorphism, and (9.9.4.1), p. 398, for base
  change. That the morphism is a closed immersion, (9.9.7), is not proved here.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

namespace Modules.Hom

variable {X : Scheme.{u}} {E E' E'' : X.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]
  [E''.IsQuasicoherent] (p : E' ⟶ E) [Epi p] {n : ℕ} (q : Fin n → ℕ)

/-- **The morphism of flag bundles along a surjection.** An epimorphism `p : E' ⟶ E` of
quasi-coherent modules induces a morphism `E.flagBundle q ⟶ E'.flagBundle q` over `X`, which
composes every quotient in a flag with `p`. -/
def flagBundleComap : E.flagBundle q ⟶ E'.flagBundle q :=
  let g := E.flagBundleToBase q
  -- These are the quotients of the family `𝟙 (E.flagBundle q)`, so they are nested.
  flagBundleClassifyingHom
    (fun i ↦ (Modules.pullback g).map p ≫
      g.grassmannianClassifiedQuotientπ (𝟙 _ ≫ E.flagBundleπ q i) (by simp [g]))
    (fun _ ↦ g.rank_grassmannianClassifiedQuotient _ _)
    fun i j hij ↦ by
      obtain ⟨r, hr⟩ := g.exists_grassmannianClassifiedQuotientπ_comp_eq (𝟙 _)
        (Category.id_comp g) hij
      exact ⟨r, (Category.assoc _ _ _).trans (congrArg ((Modules.pullback g).map p ≫ ·) hr)⟩

/-- The morphism of flag bundles induced by `p` lies over `X`. -/
@[reassoc (attr := simp)]
theorem flagBundleComap_toBase :
    p.flagBundleComap q ≫ E'.flagBundleToBase q = E.flagBundleToBase q :=
  flagBundleClassifyingHom_toBase _ _ _

/-- On step `i` the morphism of flag bundles induced by `p` is the morphism of relative
Grassmannians induced by `p`. -/
@[reassoc (attr := simp)]
theorem flagBundleComap_flagBundleπ (i : Fin n) :
    p.flagBundleComap q ≫ E'.flagBundleπ q i = E.flagBundleπ q i ≫ p.grassmannianComap (q i) := by
  rw [flagBundleComap, flagBundleClassifyingHom_flagBundleπ,
    ← p.comp_grassmannianComap_eq_grassmannianClassifyingHom, Category.id_comp]

/-- If `p` is an isomorphism on sections over an affine open `U`, then over `U` the morphism of
flag bundles is the comparison of the flag schemes of the modules of sections. -/
@[reassoc]
theorem flagBundleι_flagBundleComap (U : X.affineOpens) (h : IsBaseChange Γ(X, U) (p.appₗ U)) :
    E.flagBundleι q U ≫ p.flagBundleComap q = h.flagSchemeHom q ≫ E'.flagBundleι q U :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) fun i ↦ by
    simp [h.grassmannianSchemeHom_eq_grassmannianComap
      (p.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property)]

/-- The morphisms of flag bundles induced by `p` commute with forgetting steps. -/
@[reassoc (attr := simp)]
theorem flagBundleComap_flagBundleForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    p.flagBundleComap q ≫ E'.flagBundleForget q he =
      E.flagBundleForget q he ≫ p.flagBundleComap (q ∘ e) :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) fun i ↦ by simp

/-- The morphism of flag bundles induced by `p` sends the flag classifying a nested family of
quotients of `g^* E` to the flag classifying their composites with `g^* p`. -/
@[reassoc (attr := simp)]
theorem flagBundleClassifyingHom_flagBundleComap {T : Scheme.{u}} {g : T ⟶ X}
    {Q : Fin n → FiniteLocallyFreeSheaf T} (u : ∀ i, (Modules.pullback g).obj E ⟶ (Q i).obj)
    [∀ i, Epi (u i)] {q : Fin n → ℕ} (hq : ∀ i x, (Q i).rank x = q i)
    (hu : ∀ i j, i ≤ j → ∃ r, u i ≫ r = u j) :
    flagBundleClassifyingHom u hq hu ≫ p.flagBundleComap q =
      flagBundleClassifyingHom (fun i ↦ (Modules.pullback g).map p ≫ u i) hq
        fun i j hij ↦ (hu i j hij).imp fun r hr ↦ by rw [Category.assoc, hr] :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) fun i ↦ by simp

/-- The identity of `E` induces the identity of its flag bundle. -/
@[simp]
theorem flagBundleComap_id : flagBundleComap (𝟙 E) q = 𝟙 _ :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) (by simp)

/-- **Functoriality.** The morphisms of flag bundles induced by epimorphisms `p' : E'' ⟶ E'` and
`p : E' ⟶ E` compose to the morphism induced by `p' ≫ p`. -/
@[reassoc (attr := simp)]
theorem flagBundleComap_comp (p' : E'' ⟶ E') [Epi p'] :
    p.flagBundleComap q ≫ p'.flagBundleComap q = (p' ≫ p).flagBundleComap q :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) (by simp)

/-- An isomorphism of modules induces an isomorphism of flag bundles. -/
instance isIso_flagBundleComap [IsIso p] : IsIso (p.flagBundleComap q) :=
  ⟨flagBundleComap (inv p) q, by simp, by simp⟩

/-- The inverse of the isomorphism of flag bundles induced by `p` is induced by the inverse
of `p`. -/
@[simp]
theorem inv_flagBundleComap [IsIso p] : inv (p.flagBundleComap q) = flagBundleComap (inv p) q :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

end Modules.Hom

namespace Hom

open Modules

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) {E E' : X.Modules} [E.IsQuasicoherent]
  [E'.IsQuasicoherent] (p : E' ⟶ E) [Epi p] {n : ℕ} (q : Fin n → ℕ)

/-- **The morphism of flag bundles along a surjection commutes with base change.** For
`f : Y ⟶ X`, the base change maps of the flag bundles of `E` and `E'` intertwine the morphisms
induced by `f^* p` and `p`. -/
@[reassoc]
theorem pullbackFlagBundleHom_flagBundleComap :
    f.pullbackFlagBundleHom E q ≫ p.flagBundleComap q =
      ((Modules.pullback f).map p).flagBundleComap q ≫ f.pullbackFlagBundleHom E' q :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) fun i ↦ by
    simp [f.pullbackGrassmannianHom_grassmannianComap]

/-- The morphism of flag bundles induced by `f^* p` is the base change along `f : Y ⟶ X` of the
morphism induced by `p`. -/
theorem isPullback_flagBundleComap_pullbackFlagBundleHom :
    IsPullback (f.pullbackFlagBundleHom E q) (((Modules.pullback f).map p).flagBundleComap q)
      (p.flagBundleComap q) (f.pullbackFlagBundleHom E' q) := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := flagBundleToBase _ q) ?_
    (f.pullbackFlagBundleHom_flagBundleComap p q) (f.isPullback_pullbackFlagBundleHom E' q).flip
  rw [Modules.Hom.flagBundleComap_toBase, Modules.Hom.flagBundleComap_toBase]
  exact (f.isPullback_pullbackFlagBundleHom E q).flip

/-- **Base change of flag bundles to a model of the pullback.** If `φ : f^* E ≅ M`, then the flag
bundle of `M` is the fibre product of the flag bundle of `E` with `Y` over `X`. Its projection to
the flag bundle of `E` is the isomorphism induced by `φ` followed by `f.pullbackFlagBundleHom`. -/
theorem isPullback_flagBundleComap_comp_pullbackFlagBundleHom {M : Y.Modules} [M.IsQuasicoherent]
    (φ : (Modules.pullback f).obj E ⟶ M) [IsIso φ] :
    IsPullback (M.flagBundleToBase q) (φ.flagBundleComap q ≫ f.pullbackFlagBundleHom E q) f
      (E.flagBundleToBase q) :=
  .of_iso (f.isPullback_pullbackFlagBundleHom E q) (asIso (φ.flagBundleComap q)).symm
    (.refl _) (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)

variable (E) in
/-- **Base change of flag bundles along a composite.** For `h : Z ⟶ Y` and `f : Y ⟶ X`, the base
change map of the flag bundle of `E` along `h ≫ f` is the isomorphism induced by
`h^* f^* E ≅ (h ≫ f)^* E`, followed by the base change maps along `h` and along `f`. -/
@[reassoc (attr := simp)]
theorem flagBundleComap_pullbackComp_pullbackFlagBundleHom (h : Z ⟶ Y) :
    Modules.Hom.flagBundleComap (E' := (Modules.pullback h).obj ((Modules.pullback f).obj E))
        ((Modules.pullbackComp h f).hom.app E) q ≫
      h.pullbackFlagBundleHom ((Modules.pullback f).obj E) q ≫ f.pullbackFlagBundleHom E q =
    (h ≫ f).pullbackFlagBundleHom E q :=
  flagBundle_hom_ext_of_flagBundleπ (by simp) fun i ↦ by simp [h.pullbackGrassmannianHom_comp f]

variable (E) in
/-- The base change map of the flag bundle of `E` along `k = h ≫ f` is the isomorphism induced by
`h^* f^* E ≅ k^* E`, followed by the base change maps along `h` and along `f`. -/
@[reassoc]
theorem flagBundleComap_pullbackComp_pullbackCongr_pullbackFlagBundleHom (h : Z ⟶ Y) {k : Z ⟶ X}
    (w : h ≫ f = k) :
    Modules.Hom.flagBundleComap (E' := (Modules.pullback h).obj ((Modules.pullback f).obj E))
        ((Modules.pullbackComp h f ≪≫ Modules.pullbackCongr w).hom.app E) q ≫
      h.pullbackFlagBundleHom ((Modules.pullback f).obj E) q ≫ f.pullbackFlagBundleHom E q =
    k.pullbackFlagBundleHom E q := by
  subst w
  simp

/-- **The chart formula for a model of the pullback.** Let `φ : f^* E ⟶ M` be an epimorphism,
and suppose that over affine opens `V ≤ f⁻¹ U` the map `s ↦ φ (f^* s)` from sections of `E` to
sections of `M` is a base change. Then the morphism `M.flagBundle q ⟶ E.flagBundle q` is over `V`
and `U` the comparison of flag schemes for this map. -/
@[reassoc]
theorem flagBundleι_flagBundleComap_pullbackFlagBundleHom {M : Y.Modules} [M.IsQuasicoherent]
    (φ : (Modules.pullback f).obj E ⟶ M) [Epi φ] {U : X.affineOpens} {V : Y.affineOpens}
    (hVU : V.val ≤ f ⁻¹ᵁ U.val) [Algebra Γ(X, U) Γ(Y, V)]
    (hA : ∀ r, algebraMap Γ(X, U) Γ(Y, V) r = f.appLE U V hVU r)
    [Module Γ(X, U) Γ(M, V)] [IsScalarTower Γ(X, U) Γ(Y, V) Γ(M, V)]
    {a : Γ(E, U) →ₗ[Γ(X, U)] Γ(M, V)} (ha : IsBaseChange Γ(Y, V) a)
    (h : ∀ s, a s = φ.app V (f.pullbackSectionsLE E U V hVU s)) :
    M.flagBundleι q V ≫ φ.flagBundleComap q ≫ f.pullbackFlagBundleHom E q =
      ha.flagSchemeHom q ≫ E.flagBundleι q U := by
  obtain rfl : ‹Algebra Γ(X, U) Γ(Y, V)› = (f.appLE U V hVU).hom.toAlgebra :=
    Algebra.algebra_ext _ _ hA
  let := (f.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V) (f.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((Modules.pullback f).obj E, V)
  have hb := f.isBaseChange_pullbackSectionsLE_appLE E U.property V.property hVU
  have hφ : IsBaseChange Γ(Y, V) (φ.appₗ V) := .of_comp hb <| by
    convert ha
    ext s
    simpa using (h s).symm
  rw [Modules.Hom.flagBundleι_flagBundleComap_assoc _ _ _ hφ,
    flagBundleι_pullbackFlagBundleHom _ _ _ hVU, pullbackFlagBundleChartHom_eq, ← Category.assoc]
  congr 1
  exact hb.flagSchemeHom_comp hφ ha q fun s ↦ by simpa using (h s).symm

end Hom

end AlgebraicGeometry.Scheme
