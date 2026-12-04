/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Extensions of finite locally free sheaves

Let `0 → E → M → G → 0` be a short exact sequence of `𝒪_X`-modules on a scheme `X` whose end terms
`E` and `G` are finite locally free. Then `M` is finite locally free, and its rank is the sum of the
ranks of `E` and `G` at every point.

Over an affine open `U`, taking sections gives a short exact sequence
`0 → Γ(E, U) → Γ(M, U) → Γ(G, U) → 0` of modules over `Γ(X, U)`
(`AlgebraicGeometry.Scheme.Modules.shortExact_map_sectionsFunctor`), which splits since `Γ(G, U)`
is projective. So `Γ(M, U) ≅ Γ(E, U) × Γ(G, U)` is finitely generated and projective, and the rank
of `M` at a point of `U`, being the rank of `Γ(M, U)` at the corresponding prime
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankAtStalk_sections`), is the sum of the ranks.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree`: finite locally
  free `𝒪_X`-modules are closed under extensions;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_of_shortExact`: the rank is additive
  on short exact sequences.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Over an affine open, the sections of an extension of quasi-coherent sheaves whose quotient has
projective sections split: `Γ(M₂, U) ≅ Γ(M₁, U) × Γ(M₃, U)`. -/
private lemma nonempty_sectionsEquivProd {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) [Module.Projective Γ(X, U) Γ(S.X₃, U)] :
    Nonempty (Γ(S.X₂, U) ≃ₗ[Γ(X, U)] Γ(S.X₁, U) × Γ(S.X₃, U)) := by
  have hs := Scheme.Modules.shortExact_map_sectionsFunctor hS hU
  obtain ⟨l, hl⟩ := Module.projective_lifting_property
    ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    (LinearMap.id : Γ(S.X₃, U) →ₗ[Γ(X, U)] Γ(S.X₃, U)) hs.moduleCat_surjective_g
  exact ⟨((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact
    |>.splitSurjectiveEquiv hs.moduleCat_injective_f ⟨l, hl⟩).val⟩

/-- **Extensions of finite locally free sheaves.** Finite locally free `𝒪_X`-modules are closed
under extensions: in a short exact sequence `0 → E → M → G → 0` of `𝒪_X`-modules with `E` and `G`
finite locally free, `M` is finite locally free. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree
    (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderExtensions (Scheme.Modules.isFiniteLocallyFree X) where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    -- Finite locally free sheaves are quasi-coherent; Mathlib's instance is stated for sheaves of
    -- modules, so the underlying object is rebound with that type.
    have hq (A : X.Modules) (hA : Scheme.Modules.isFiniteLocallyFree X A) : A.IsQuasicoherent :=
      let A' : SheafOfModules X.ringCatSheaf := A
      have : A'.IsLocallyFree := hA.1
      inferInstanceAs A'.IsQuasicoherent
    have := hq _ h₁
    have := hq _ h₃
    have : S.X₂.IsQuasicoherent :=
      (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
    refine S.X₂.isFiniteLocallyFree_iff_forall_isAffineOpen.2 fun U hU ↦ ?_
    obtain ⟨_, _⟩ := S.X₁.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₁ U hU
    obtain ⟨_, _⟩ := S.X₃.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₃ U hU
    obtain ⟨e⟩ := nonempty_sectionsEquivProd hS hU
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

namespace FiniteLocallyFreeSheaf

/-- **Additivity of the rank.** In a short exact sequence `0 → E → F → G → 0` of finite locally free
sheaves, the rank of `F` at every point is the sum of the ranks of `E` and `G`. -/
theorem rank_apply_of_shortExact {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
    {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0} (h : (ShortComplex.mk f g hz).ShortExact) (x : X) :
    F.rank x = E.rank x + G.rank x := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U hU
  obtain ⟨_, _⟩ := G.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 G.property U hU
  obtain ⟨e⟩ := nonempty_sectionsEquivProd h hU
  have hx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  rw [← hx, ← F.rankAtStalk_sections hU, ← E.rankAtStalk_sections hU,
    ← G.rankAtStalk_sections hU, Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod]
  rfl

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
