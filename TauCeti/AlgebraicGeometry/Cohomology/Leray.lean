/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Sheafify
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.FiveTerm.Basic
public import TauCeti.Topology.Sheaves.Functors
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Stalk

/-!
# The five-term exact sequence of the Leray spectral sequence of a morphism of schemes

Let `g : Y ⟶ X` be a morphism of schemes and `N` a sheaf of modules on `Y`. The Leray spectral
sequence `E₂^{p,q} = Hᵖ(X, R^q g_* N) ⇒ H^{p+q}(Y, N)` of the underlying abelian sheaf of `N`, on
the small Zariski sites, has the five-term exact sequence

`0 ⟶ H¹(X, g_* N) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N) ⟶ H²(X, g_* N) ⟶ H²(Y, N)`.

This file states it for scheme modules, with `Hⁱ(X, g_* N)` the cohomology
`Scheme.Modules.Cohomology` of the module pushforward: its underlying abelian sheaf is the
pushforward of the underlying abelian sheaf of `N`. Here `R¹ g_* N` is the higher direct image
`AlgebraicGeometry.Scheme.Hom.higherDirectImage` of sheaves of modules. The maps are the site-level
ones of `CategoryTheory.Sheaf.H.lerayEdge`, `CategoryTheory.Sheaf.H.lerayFiveTermMap` and
`CategoryTheory.Sheaf.H.lerayTransgression`, for the adjunction `g⁻¹ ⊣ g_*` and the chosen
injective presentation `0 ⟶ N ⟶ I ⟶ I / N ⟶ 0` of the underlying abelian sheaf of `N`,
transported along the identification of the underlying abelian sheaf of `R¹ g_* N` with the
higher direct image of abelian sheaves along `Opens.map g.base`
(`AlgebraicGeometry.Scheme.Hom.toSheafHigherDirectImageObjIsoSheafHigherDirectImage`).
The middle two maps are thus constructed from an injective presentation, and the sequence is
proved exact; their agreement with the maps of the spectral sequence is not proved here.

In particular, when `H²(X, g_* N) = 0` the map `H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` is surjective
(`AlgebraicGeometry.Scheme.Hom.lerayFiveTermMap_surjective`). For an isomorphism `M ≅ g_* N`, the
sequence `0 ⟶ H¹(X, M) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` is exact
(`AlgebraicGeometry.Scheme.Hom.lerayEdge_comp_cohomologyMap_one_injective` and
`AlgebraicGeometry.Scheme.Hom.exact_lerayEdge_comp_cohomologyMap_lerayFiveTermMap`); for the
structure sheaf this is the exactness on the left and in the middle of the short exact sequence of
Stacks, Lemma 54.8.1 (0AXF). Its surjectivity on the right is proved in
`TauCeti.AlgebraicGeometry.Morphisms.Modification.Cohomology` for `X` a reduced scheme that is a
modification of the spectrum of a Noetherian local domain of dimension at most two, with an affine
morphism to a projective spectrum.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.lerayEdge g N n`: the edge map `Hⁿ(X, g_* N) →+ Hⁿ(Y, N)`.
* `AlgebraicGeometry.Scheme.Hom.lerayFiveTermMap g N`: the map `H¹(Y, N) →+ H⁰(X, R¹ g_* N)`.
* `AlgebraicGeometry.Scheme.Hom.lerayTransgression g N`: the map `H⁰(X, R¹ g_* N) →+ H²(X, g_* N)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.lerayEdge_one_injective`,
  `AlgebraicGeometry.Scheme.Hom.exact_lerayEdge_one_lerayFiveTermMap`,
  `AlgebraicGeometry.Scheme.Hom.exact_lerayFiveTermMap_lerayTransgression` and
  `AlgebraicGeometry.Scheme.Hom.exact_lerayTransgression_lerayEdge_two`: exactness of the
  five-term sequence.
* `AlgebraicGeometry.Scheme.Hom.lerayFiveTermMap_surjective`: `H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` is
  surjective when `H²(X, g_* N) = 0`.
* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_one_of_surjective_lerayEdge`: if moreover
  the degree-one edge map is surjective, `g` is affine away from one point and `N` is
  quasi-coherent, then `R¹ g_* N = 0`.
* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict`: if
  moreover `g` is affine over an open containing every point other than one and `N` is
  quasi-coherent, then `R¹ g_* N` vanishes as soon as `H¹(Y, N)` does.
* `AlgebraicGeometry.Scheme.Hom.lerayEdge_cohomologyMap`,
  `AlgebraicGeometry.Scheme.Hom.lerayEdge_cohomologyδ`: the edge map is natural in `N` and commutes
  with the connecting maps of a short exact sequence whose direct image is exact.
* `AlgebraicGeometry.Scheme.Hom.lerayEdge_bijective_of_isZero_higherDirectImage`: the edge map in
  degree `n` is bijective if `Rᵠ g_* N = 0` for `1 ≤ q ≤ n`.

## References

* [The Stacks Project, Lemma 21.14.5 (0732)](https://stacks.math.columbia.edu/tag/0732), the
  Leray spectral sequence.
-/

public section

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (N : Y.Modules)

/-- **The Leray edge map** `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` of a morphism of schemes `g : Y ⟶ X` and a
sheaf of modules `N` on `Y`: the edge map of the Leray spectral sequence of the underlying abelian
sheaf of `N`, on the Zariski sites. -/
def lerayEdge (n : ℕ) :
    Cohomology ((Scheme.Modules.pushforward g).obj N) n →+ Cohomology N n :=
  CategoryTheory.Sheaf.H.lerayEdge
    ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
    ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N) n

/-- The scheme-level edge map is the site-level edge map `CategoryTheory.Sheaf.H.lerayEdge` for
the adjunction `g⁻¹ ⊣ g_*` of abelian sheaves. -/
lemma lerayEdge_eq (n : ℕ) :
    g.lerayEdge N n = CategoryTheory.Sheaf.H.lerayEdge
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N) n :=
  (rfl)

/-- The edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` is natural in the sheaf of modules `N`. -/
theorem lerayEdge_cohomologyMap {N N' : Y.Modules} (φ : N ⟶ N') (n : ℕ)
    (x : Cohomology ((Scheme.Modules.pushforward g).obj N) n) :
    g.lerayEdge N' n (cohomologyMap ((Scheme.Modules.pushforward g).map φ) n x) =
      cohomologyMap φ n (g.lerayEdge N n x) := by
  simp only [lerayEdge_eq, cohomologyMap_eq]
  exact CategoryTheory.Sheaf.H.lerayEdge_naturality _ _ ((toSheaf Y).map φ) _

/-- **The edge maps commute with connecting maps.** If `S` and `g_* S` are short exact, the edge
maps `Hⁿ(X, g_* S.Xᵢ) ⟶ Hⁿ(Y, S.Xᵢ)` for `i = 3, 1` commute with the connecting maps of `g_* S` and
`S`. -/
theorem lerayEdge_cohomologyδ {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (hgS : (S.map (Scheme.Modules.pushforward g)).ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : Cohomology ((Scheme.Modules.pushforward g).obj S.X₃) n₀) :
    g.lerayEdge S.X₁ n₁ (cohomologyδ hgS n₀ n₁ h x) =
      cohomologyδ hS n₀ n₁ h (g.lerayEdge S.X₃ n₀ x) := by
  rw [lerayEdge_eq, lerayEdge_eq, cohomologyδ_eq, cohomologyδ_eq]
  exact CategoryTheory.Sheaf.H.lerayEdge_δ _ _ (shortExact_map_toSheaf hS) _ n₀ n₁ h _

/-- The edge map `Hⁿ(X, g_* N) ⟶ Hⁿ(Y, N)` is bijective if `Rᵠ g_* N = 0` for `1 ≤ q ≤ n`. -/
theorem lerayEdge_bijective_of_isZero_higherDirectImage {n : ℕ}
    (hN : ∀ q < n, Limits.IsZero ((g.higherDirectImage (q + 1)).obj N)) :
    Function.Bijective (g.lerayEdge N n) := by
  rw [lerayEdge_eq]
  exact CategoryTheory.Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived _ _ fun q hq ↦
    ((toSheaf X).map_isZero (hN q hq)).of_iso
      (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N _).symm

/-- **A map `H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` for the five-term exact sequence** of a morphism of
schemes `g : Y ⟶ X` and a sheaf of modules `N` on `Y`. It is defined using the chosen injective
presentation of the underlying abelian sheaf of `N` and the identification of the underlying
abelian sheaf of `R¹ g_* N` with the higher direct image of abelian sheaves, and it fits into the
exact sequence of this file. Its agreement with the map of the Leray spectral sequence is not
proved here. -/
def lerayFiveTermMap : Cohomology N 1 →+ Cohomology ((g.higherDirectImage 1).obj N) 0 :=
  (CategoryTheory.Sheaf.H.map (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1).inv
    0).comp <| CategoryTheory.Sheaf.H.lerayFiveTermMap
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      (TauCeti.cokernelSequence_shortExact
        (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N)))

/-- The scheme-level five-term map is the site-level `CategoryTheory.Sheaf.H.lerayFiveTermMap`,
for the adjunction `g⁻¹ ⊣ g_*` and the chosen injective presentation of the underlying abelian
sheaf of `N`, followed by the identification of its target with `H⁰(X, R¹ g_* N)`. -/
lemma lerayFiveTermMap_eq :
    g.lerayFiveTermMap N =
      (CategoryTheory.Sheaf.H.map (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1).inv
        0).comp (CategoryTheory.Sheaf.H.lerayFiveTermMap
          ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
          ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
          (TauCeti.cokernelSequence_shortExact
            (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N)))) :=
  (rfl)

/-- **A transgression `H⁰(X, R¹ g_* N) ⟶ H²(X, g_* N)`** for the five-term exact sequence of a
morphism of schemes `g : Y ⟶ X` and a sheaf of modules `N` on `Y`: a composite of connecting
homomorphisms built from the chosen injective presentation of the underlying abelian sheaf of `N`,
after identifying the underlying abelian sheaf of `R¹ g_* N` with the higher direct image of
abelian sheaves. Its agreement with the transgression of the Leray spectral sequence is not proved
here. -/
def lerayTransgression :
    Cohomology ((g.higherDirectImage 1).obj N) 0 →+
      Cohomology ((Scheme.Modules.pushforward g).obj N) 2 :=
  (CategoryTheory.Sheaf.H.lerayTransgression
    (pf := (Opens.map g.base).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    (TauCeti.cokernelSequence_shortExact
      (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N)))).comp
    (CategoryTheory.Sheaf.H.map (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1).hom 0)

/-- The scheme-level transgression is the identification of `H⁰(X, R¹ g_* N)` with the
cohomology of the higher direct image of abelian sheaves, followed by the site-level
`CategoryTheory.Sheaf.H.lerayTransgression` for the pushforward of abelian sheaves and the chosen
injective presentation of the underlying abelian sheaf of `N`. -/
lemma lerayTransgression_eq :
    g.lerayTransgression N = (CategoryTheory.Sheaf.H.lerayTransgression
      (pf := (Opens.map g.base).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      (TauCeti.cokernelSequence_shortExact
        (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N)))).comp
      (CategoryTheory.Sheaf.H.map
        (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1).hom 0) :=
  (rfl)

/-- The edge map `H¹(X, g_* N) ⟶ H¹(Y, N)` is injective: it is the first map of the five-term
exact sequence `0 ⟶ H¹(X, g_* N) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)`. -/
theorem lerayEdge_one_injective : Function.Injective (g.lerayEdge N 1) :=
  CategoryTheory.Sheaf.H.lerayEdge_one_injective _ _ _

/-- **Exactness of `H¹(X, g_* N) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` at `H¹(Y, N)`.** -/
theorem exact_lerayEdge_one_lerayFiveTermMap :
    Function.Exact (g.lerayEdge N 1) (g.lerayFiveTermMap N) :=
  -- The site-level sequence, with its second map followed by the injection `H⁰(i.inv)`, where
  -- `i` is the comparison iso `g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1`. The
  -- result is about the function composite of `H⁰(i.inv)` and the site-level map, which is the
  -- coercion of `g.lerayFiveTermMap N` once that definition is unfolded. It is matched by
  -- unfolding and not by `rw [lerayFiveTermMap_eq]`: the cohomology groups are stated through
  -- `SheafOfModules.toSheaf`, while `i` uses `Scheme.Modules.toSheaf`. The two agree only after
  -- unfolding `Scheme.Modules.toSheaf`, so rewriting cannot match the composite.
  (CategoryTheory.Sheaf.H.exact_lerayEdge_one_lerayFiveTermMap
    ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
    ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
    (TauCeti.cokernelSequence_shortExact
      (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N)))).comp_injective _
    (CategoryTheory.Sheaf.H.map_bijective_of_isIso
      (g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1).inv 0).injective (map_zero _)

/-- **Exactness of `H¹(Y, N) ⟶ H⁰(X, R¹ g_* N) ⟶ H²(X, g_* N)` at `H⁰(X, R¹ g_* N)`.** -/
theorem exact_lerayFiveTermMap_lerayTransgression :
    Function.Exact (g.lerayFiveTermMap N) (g.lerayTransgression N) := by
  let i := g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1
  refine Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _)
    (AddEquiv.ofBijective (Sheaf.H.map i.hom 0) (Sheaf.H.map_bijective_of_isIso _ 0))
    (AddEquiv.refl _) ?_ ?_ (Sheaf.H.exact_lerayFiveTermMap_lerayTransgression
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      (TauCeti.cokernelSequence_shortExact
        (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N))))
  -- Both squares hold by unfolding definitions. They are not proved with `rw`/`simp` because
  -- the cohomology groups are stated through `SheafOfModules.toSheaf`, while `i` uses
  -- `Scheme.Modules.toSheaf`. These agree only after unfolding the latter, so rewriting cannot
  -- match the composites `H⁰(i.inv) ∘ _` and `_ ∘ H⁰(i.hom)` in `g.lerayFiveTermMap N` and
  -- `g.lerayTransgression N`.
  · -- At `x`, the left side is the site-level map at `x`, since `AddEquiv.refl` is the identity.
    -- The right side applies `AddEquiv.ofBijective (H⁰(i.hom)) _`, which is `H⁰(i.hom)`, to
    -- `g.lerayFiveTermMap N x`. That unfolds to `H⁰(i.inv)` of the site-level map at `x`
    -- (the definition recorded by `lerayFiveTermMap_eq`), so `hi` closes the square.
    ext x
    have hi (y : Sheaf.H _ 0) : Sheaf.H.map i.hom 0 (Sheaf.H.map i.inv 0 y) = y := by
      rw [← Sheaf.H.map_comp_apply, i.inv_hom_id, Sheaf.H.map_id_apply]
    exact (hi _).symm
  · -- At `x`, the left side is the site-level transgression of `H⁰(i.hom) x`, since
    -- `AddEquiv.ofBijective (H⁰(i.hom)) _` applies `H⁰(i.hom)`. The right side is
    -- `g.lerayTransgression N x`, which is that same element once the definition is unfolded
    -- (the definition recorded by `lerayTransgression_eq`).
    ext x
    rfl

/-- **Exactness of `H⁰(X, R¹ g_* N) ⟶ H²(X, g_* N) ⟶ H²(Y, N)` at `H²(X, g_* N)`.** -/
theorem exact_lerayTransgression_lerayEdge_two :
    Function.Exact (g.lerayTransgression N) (g.lerayEdge N 2) := by
  let i := g.toSheafHigherDirectImageObjIsoSheafHigherDirectImage N 1
  refine Function.Exact.of_ladder_addEquiv_of_exact'
    (AddEquiv.ofBijective (Sheaf.H.map i.hom 0) (Sheaf.H.map_bijective_of_isIso _ 0))
    (AddEquiv.refl _) (AddEquiv.refl _) ?_ ?_
    (Sheaf.H.exact_lerayTransgression_lerayEdge_two
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y))
      ((Opens.map g.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      (TauCeti.cokernelSequence_shortExact
        (Injective.ι ((SheafOfModules.toSheaf Y.ringCatSheaf).obj N))))
  -- As in `exact_lerayFiveTermMap_lerayTransgression`, both squares hold by unfolding
  -- definitions. The scheme-level cohomology groups and the site-level ones agree only after
  -- unfolding `Scheme.Modules.toSheaf` and the module pushforward, so `rw`/`simp` with
  -- `lerayTransgression_eq` or `lerayEdge_eq` cannot match them.
  · -- At `x`, the left side is the site-level transgression of `H⁰(i.hom) x`, since
    -- `AddEquiv.ofBijective (H⁰(i.hom)) _` applies `H⁰(i.hom)`. The right side is
    -- `g.lerayTransgression N x`, since `AddEquiv.refl` is the identity, and that is the same
    -- element once the definition is unfolded (the definition recorded by
    -- `lerayTransgression_eq`).
    ext x
    rfl
  · -- At `x`, both sides are the site-level edge map at `x`: `AddEquiv.refl` is the identity, and
    -- `g.lerayEdge N 2` is the site-level edge map by definition (`lerayEdge_eq`).
    ext x
    rfl

variable {g N}

/-- If `α : M ⟶ g_* N` is an isomorphism, the composite `H¹(X, M) ≅ H¹(X, g_* N) ⟶ H¹(Y, N)` of
the map induced by `α` and the edge map is injective. -/
theorem lerayEdge_comp_cohomologyMap_one_injective {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward g).obj N) [IsIso α] :
    Function.Injective ((g.lerayEdge N 1).comp (cohomologyMap α 1)) := by
  rw [AddMonoidHom.coe_comp]
  exact (g.lerayEdge_one_injective N).comp (cohomologyMap_bijective_of_isIso α 1).injective

/-- **Exactness of `H¹(X, M) ⟶ H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` at `H¹(Y, N)`** for an isomorphism
`α : M ⟶ g_* N`, the first map being the map induced by `α` followed by the edge map. -/
theorem exact_lerayEdge_comp_cohomologyMap_lerayFiveTermMap {M : X.Modules}
    (α : M ⟶ (Scheme.Modules.pushforward g).obj N) [IsIso α] :
    Function.Exact ((g.lerayEdge N 1).comp (cohomologyMap α 1)) (g.lerayFiveTermMap N) := by
  intro y
  rw [AddMonoidHom.coe_comp, (cohomologyMap_bijective_of_isIso α 1).surjective.range_comp]
  exact g.exact_lerayEdge_one_lerayFiveTermMap N y

variable (g N)

/-- **`H¹(Y, N) ⟶ H⁰(X, R¹ g_* N)` is surjective when `H²(X, g_* N) = 0`**: the next map of the
five-term exact sequence, the transgression, then vanishes. -/
theorem lerayFiveTermMap_surjective
    [Subsingleton (Cohomology ((Scheme.Modules.pushforward g).obj N) 2)] :
    Function.Surjective (g.lerayFiveTermMap N) := fun x ↦
  ((g.exact_lerayFiveTermMap_lerayTransgression N) x).mp (Subsingleton.elim _ _)

/-- If `g` is affine away from one point, `H²(X, g_* N) = 0`, and the degree-one Leray edge
map is surjective, then `R¹ g_* N = 0` for quasi-coherent `N`. -/
theorem isZero_higherDirectImage_one_of_surjective_lerayEdge [N.IsQuasicoherent]
    {U : X.Opens} {x : X} (hU : (U : Set X)ᶜ ⊆ {x}) [IsAffineHom (g ∣_ U)]
    [Subsingleton (Cohomology ((Scheme.Modules.pushforward g).obj N) 2)]
    (hs : Function.Surjective (g.lerayEdge N 1)) :
    Limits.IsZero ((g.higherDirectImage 1).obj N) := by
  have : Subsingleton (Cohomology ((g.higherDirectImage 1).obj N) 0) := by
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨y, rfl⟩ := g.lerayFiveTermMap_surjective N z
    obtain ⟨w, rfl⟩ := hs y
    exact (g.exact_lerayEdge_one_lerayFiveTermMap N _).mpr ⟨w, rfl⟩
  have : Subsingleton Γ((g.higherDirectImage 1).obj N, ⊤) :=
    (cohomologyZeroEquiv _).symm.injective.subsingleton
  exact g.isZero_higherDirectImage_succ_of_isAffineHom_morphismRestrict N 0 hU

/-- **`R¹` along a morphism affine away from one fibre vanishes with `H¹`.** Let `g` be affine over
an open `U` of `X` containing every point other than `x`, and `N` quasi-coherent with
`H²(X, g_* N) = 0`. If `H¹(Y, N) = 0`, then `R¹ g_* N = 0`. -/
theorem isZero_higherDirectImage_one_of_isAffineHom_morphismRestrict [N.IsQuasicoherent]
    {U : X.Opens} {x : X} (hU : (U : Set X)ᶜ ⊆ {x}) [IsAffineHom (g ∣_ U)]
    [Subsingleton (Cohomology ((Scheme.Modules.pushforward g).obj N) 2)]
    [Subsingleton (Cohomology N 1)] :
    Limits.IsZero ((g.higherDirectImage 1).obj N) := by
  exact g.isZero_higherDirectImage_one_of_surjective_lerayEdge N hU
    (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)

end AlgebraicGeometry.Scheme.Hom
