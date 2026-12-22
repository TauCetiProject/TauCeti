/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Relative

/-!
# Shriek maps of maps of pairs and the long exact sequences

Let `X` and `Y` be compact Hausdorff spaces with interiors `ι : M → X` and `κ : V → Y`, oriented
manifolds of dimensions `m` and `l`, whose complements `∂X` and `∂Y` are collared, and let
`g : Y → X` be a continuous map sending `∂Y` into `∂X`. The two Lefschetz dualities of `X`,

`D_X : Hᵖ(X; L) → H_{m-p}(X, ∂X; L)` and `D'_X : Hᵖ(X, ∂X; L) → H_{m-p}(X; L)`,

(`TauCeti.HomologicalOrientation.absoluteCapFundamentalClassRel` and
`TauCeti.HomologicalOrientation.capFundamentalClassRel`), together with Poincaré duality of the
boundary for the class `[∂X] = ∂[X, ∂X]`, which is
`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel`,
give a shriek map on each of the three terms of the long exact sequence of the pair `(X, ∂X)`:

* on relative homology, `g_! = D_Y ∘ g^* ∘ D_X⁻¹ : H_q(X, ∂X; L) → H_{q'}(Y, ∂Y; L)`
  (`TauCeti.HomologicalOrientation.shriekRel`, which does not need `g(∂Y) ⊆ ∂X`);
* on absolute homology, `g_! = D'_Y ∘ g^* ∘ D'_X⁻¹ : H_q(X; L) → H_{q'}(Y; L)`, through the map
  `g^*` that `g` induces on relative cohomology as a map of pairs
  (`TauCeti.HomologicalOrientation.shriekAbsolute`);
* on the boundary, `(g|_{∂Y})_! = D_{∂Y} ∘ (g|_{∂Y})^* ∘ D_{∂X}⁻¹ : H_q(∂X; L) → H_{q'}(∂Y; L)`
  for the restriction of `g` to the boundaries, capping with `[∂X]` and `[∂Y]`
  (`TauCeti.HomologicalOrientation.shriekBoundary`).

Here `p + q = m` and `p + q' = l` for the first two, `p + q + 1 = m` and `p + q' + 1 = l` for the
third. The absolute shriek map needs no hypothesis on `∂X`, since `D'_X` is bijective for every
collared boundary; the other two need `∂X` to be a manifold. None of them needs `∂Y` to be one.
Each is characterized by its value on cap products, for instance `g_!([X, ∂X] ⌢ β) =
[Y, ∂Y] ⌢ g^*β` for `β ∈ Hᵖ(X, ∂X)`, and the absolute and boundary ones are functorial.

**Boundary naturality.** The three shriek maps commute with the maps of the long exact sequences
of the pairs `(X, ∂X)` and `(Y, ∂Y)`: for the maps `j_*` from absolute to relative homology, the
connecting morphisms `∂` and the maps `i_*` induced by the inclusions of the boundaries,

* `j_* ∘ g_! = g_! ∘ j_*` (`TauCeti.HomologicalOrientation.singularHomologyπ_shriekAbsolute`);
* `∂ ∘ g_! = (g|_{∂Y})_! ∘ ∂` (`TauCeti.HomologicalOrientation.singularHomologyδ_shriekRel`);
* `i_* ∘ (g|_{∂Y})_! = g_! ∘ i_*` (`TauCeti.HomologicalOrientation.map_shriekBoundary`).

So the shriek maps form a morphism, in the wrong direction, from the long exact sequence of
`(X, ∂X)` to that of `(Y, ∂Y)`. The three squares come from the ladder between the long exact
sequences in cohomology and in homology formed by the two Lefschetz dualities and Poincaré duality
of the boundary, which commutes up to the sign `(-1)ᵖ` in its connecting square
(`TauCeti.HomologicalOrientation.singularHomologyδ_absoluteCapFundamentalClassRel`), and from the
naturality of the cohomology sequence in maps of pairs. The sign appears on both sides of the
connecting square, so the second square commutes on the nose.

## Main definitions

* `TauCeti.HomologicalOrientation.shriekAbsolute`: the shriek map `H_q(X; L) → H_{q'}(Y; L)` of a
  map of pairs `(Y, ∂Y) → (X, ∂X)`.
* `TauCeti.HomologicalOrientation.shriekBoundary`: the shriek map `H_q(∂X; L) → H_{q'}(∂Y; L)` of
  its restriction to the boundaries.

## Main results

* `TauCeti.HomologicalOrientation.shriekAbsolute_capFundamentalClassRel`,
  `TauCeti.HomologicalOrientation.shriekAbsolute_unique`: the characteristic property of the
  absolute shriek map, which determines it.
* `TauCeti.HomologicalOrientation.shriekAbsolute_id`,
  `TauCeti.HomologicalOrientation.shriekAbsolute_comp`: functoriality.
* `TauCeti.HomologicalOrientation.shriekBoundary_singularCapAddHom`,
  `TauCeti.HomologicalOrientation.shriekBoundary_unique`: the characteristic property of the
  boundary shriek map.
* `TauCeti.HomologicalOrientation.shriekBoundary_id`,
  `TauCeti.HomologicalOrientation.shriekBoundary_comp`: functoriality.
* `TauCeti.HomologicalOrientation.singularHomologyπ_shriekAbsolute`,
  `TauCeti.HomologicalOrientation.singularHomologyδ_shriekRel`,
  `TauCeti.HomologicalOrientation.map_shriekBoundary`: boundary naturality.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 11.3.2 (shriek maps
  as `D ∘ f^* ∘ D⁻¹`).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 and its proof (the ladder of Lefschetz duality).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Topology Set AlgebraicTopology

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
  (o : HomologicalOrientation M E m) (hm : finrank ℝ E = m) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)
  {Y V : Type} {N' : Type*} [TopologicalSpace Y] [TopologicalSpace N'] {κ : V → Y}
  {f' : N' → Y} [TopologicalSpace V] [T2Space Y] [CompactSpace Y] [T2Space V] {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' V] {l : ℕ}
  (oV : HomologicalOrientation V E' l) (hl : finrank ℝ E' = l) (hκ : IsOpenEmbedding κ)
  (hκf : range κ = (range f')ᶜ) (hf' : IsCollared f') (L : ModuleCat.{0} ℤ) {p q q' : ℕ}

/-! ### The shriek map on absolute homology -/

/-- **The shriek map on absolute homology** `g_! = D'_Y ∘ g^* ∘ D'_X⁻¹ : H_q(X; L) →+ H_{q'}(Y; L)`
of a continuous map `g : Y → X` sending `∂Y` into `∂X`, between compact spaces with collared
boundaries and oriented interiors of dimensions `m` and `l`, for `p + q = m` and `p + q' = l`.
Here `D'_X` and `D'_Y` cap relative cohomology with the fundamental classes relative to the
boundary (`TauCeti.HomologicalOrientation.capFundamentalClassRel`), `D'_X` is invertible by
Lefschetz duality (`TauCeti.HomologicalOrientation.bijective_capFundamentalClassRel`), and `g^*` is
the map induced on relative cohomology by `g` as a map of pairs `(Y, ∂Y) → (X, ∂X)`. -/
def shriekAbsolute (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (hq : p + q = m)
    (hq' : p + q' = l) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of X) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of Y) :=
  (oV.capFundamentalClassRel hl hκ hκf hf' L p q' hq').hom.toAddMonoidHom.comp <|
    (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L)
      (TopPair.ofSubsetMap (TopCat.ofHom g) hg) p).hom.toAddMonoidHom.comp
      (AddEquiv.ofBijective (o.capFundamentalClassRel hm hι hιf hf L p q hq).hom
        (o.bijective_capFundamentalClassRel hm hι hιf hf L p q hq)).symm.toAddMonoidHom

/-- **Characteristic property of the shriek map on absolute homology** of a map of pairs
`g : (Y, ∂Y) → (X, ∂X)`: `g_!([X, ∂X] ⌢ β) = [Y, ∂Y] ⌢ g^*β` for `β ∈ Hᵖ(X, ∂X; L)`. -/
@[simp]
theorem shriekAbsolute_capFundamentalClassRel (g : C(Y, X))
    (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (hq : p + q = m) (hq' : p + q' = l)
    (β : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg hq hq'
        (o.capFundamentalClassRel hm hι hιf hf L p q hq β) =
      oV.capFundamentalClassRel hl hκ hκf hf' L p q' hq'
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg) p β) := by
  have hβ : (AddEquiv.ofBijective (o.capFundamentalClassRel hm hι hιf hf L p q hq).hom
      (o.bijective_capFundamentalClassRel hm hι hιf hf L p q hq)).symm
      (o.capFundamentalClassRel hm hι hιf hf L p q hq β) = β :=
    (AddEquiv.ofBijective _ _).symm_apply_apply β
  -- Unfolded, `g_!([X, ∂X] ⌢ β)` is `D'_Y(g^*(D'_X⁻¹([X, ∂X] ⌢ β)))`.
  exact congrArg (fun b ↦ oV.capFundamentalClassRel hl hκ hκf hf' L p q' hq'
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg) p b)) hβ

/-- The shriek map on absolute homology of a map of pairs `g : (Y, ∂Y) → (X, ∂X)` is determined by
its characteristic property: an additive map `φ` with `φ([X, ∂X] ⌢ β) = [Y, ∂Y] ⌢ g^*β` for every
`β ∈ Hᵖ(X, ∂X; L)` is `g_!`. -/
theorem shriekAbsolute_unique (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ)
    (hq : p + q = m) (hq' : p + q' = l)
    {φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of X) →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of Y)}
    (hφ : ∀ β : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      φ (o.capFundamentalClassRel hm hι hιf hf L p q hq β) =
        oV.capFundamentalClassRel hl hκ hκf hf' L p q' hq'
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg) p β)) :
    φ = o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg hq hq' := by
  ext y
  obtain ⟨β, rfl⟩ := (o.bijective_capFundamentalClassRel hm hι hιf hf L p q hq).2 y
  exact (hφ β).trans
    (o.shriekAbsolute_capFundamentalClassRel hm hι hιf hf oV hl hκ hκf hf' L g hg hq hq' β).symm

/-- **The shriek map on absolute homology of the identity** is the identity. -/
@[simp]
theorem shriekAbsolute_id (hq : p + q = m) :
    o.shriekAbsolute hm hι hιf hf o hm hι hιf hf L (ContinuousMap.id X) (mapsTo_id _) hq hq =
      AddMonoidHom.id _ := by
  refine (shriekAbsolute_unique o hm hι hιf hf o hm hι hιf hf L _ _ hq hq fun β ↦ ?_).symm
  have h : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id X)) (mapsTo_id _) =
      𝟙 (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) :=
    TopPair.ofSubsetMap_id _
  rw [AddMonoidHom.id_apply, h, TopPair.singularCohomologyMap_id, ModuleCat.id_apply]

/-- **Functoriality of the shriek map on absolute homology**: `(g ∘ h)_! = h_! ∘ g_!` for maps of
pairs `h : (Z, ∂Z) → (Y, ∂Y)` and `g : (Y, ∂Y) → (X, ∂X)` between compact spaces with collared
boundaries and oriented interiors. -/
theorem shriekAbsolute_comp {Z U : Type} {N'' : Type*} [TopologicalSpace Z] [TopologicalSpace N'']
    {ζ : U → Z} {f'' : N'' → Z} [TopologicalSpace U] [T2Space Z] [CompactSpace Z] [T2Space U]
    {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [ChartedSpace E'' U] {k : ℕ} (oU : HomologicalOrientation U E'' k) (hk : finrank ℝ E'' = k)
    (hζ : IsOpenEmbedding ζ) (hζf : range ζ = (range f'')ᶜ) (hf'' : IsCollared f'') {q'' : ℕ}
    (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (h : C(Z, Y))
    (hh : MapsTo h (range ζ)ᶜ (range κ)ᶜ) (hq : p + q = m) (hq' : p + q' = l)
    (hq'' : p + q'' = k) :
    o.shriekAbsolute hm hι hιf hf oU hk hζ hζf hf'' L (g.comp h) (hg.comp hh) hq hq'' =
      (oV.shriekAbsolute hl hκ hκf hf' oU hk hζ hζf hf'' L h hh hq' hq'').comp
        (o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg hq hq') := by
  refine (shriekAbsolute_unique o hm hι hιf hf oU hk hζ hζf hf'' L (g.comp h) (hg.comp hh) hq
    hq'' fun β ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, shriekAbsolute_capFundamentalClassRel,
    shriekAbsolute_capFundamentalClassRel, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (hg.comp hh) (TopCat.ofHom_comp h g).symm]

/-! ### The shriek map on the boundary -/

section Boundary

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F N] (hF : finrank ℝ F + 1 = m) {r r' : ℕ}

/-- **The shriek map on the boundary** `(g|_{∂Y})_! : H_q(∂X; L) →+ H_{q'}(∂Y; L)` of a continuous
map `g : Y → X` sending `∂Y` into `∂X`, between compact spaces with collared boundaries and oriented
interiors of dimensions `m = r + 1` and `l = r' + 1`, for `p + q = r` and `p + q' = r'`. It is the
shriek map `D_{∂Y} ∘ (g|_{∂Y})^* ∘ D_{∂X}⁻¹` (`TopCat.shriek`) of the restriction of `g` to the
boundaries, for capping with the boundaries `[∂X] = ∂[X, ∂X]` and `[∂Y] = ∂[Y, ∂Y]` of the relative
fundamental classes. Here `D_{∂X}` is invertible by Poincaré duality, since `∂X` is a manifold of
dimension `r`: this is
`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel`.
-/
def shriekBoundary (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (hr : r + 1 = m)
    (hr' : r' + 1 = l) (hq : p + q = r) (hq' : p + q' = r') :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
        (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj
        (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).snd :=
  TopCat.shriek ℤ (ρ_ _).inv (ρ_ L).hom
    (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) hq' hq
    ((TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) l r' hr' (oV.fundamentalClassRel hl hκ hκf hf'))
    ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) m r hr (o.fundamentalClassRel hm hι hιf hf))
    (o.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel hm hι hιf hf L hF hr p q
      hq)

/-- Unfolding `TauCeti.HomologicalOrientation.shriekBoundary` to the shriek map `TopCat.shriek` of
the restriction of `g` to the boundaries, for the classes `[∂X] = ∂[X, ∂X]` and
`[∂Y] = ∂[Y, ∂Y]`. -/
theorem shriekBoundary_def (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (hr : r + 1 = m)
    (hr' : r' + 1 = l) (hq : p + q = r) (hq' : p + q' = r') :
    o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg hr hr' hq hq' =
      TopCat.shriek ℤ (ρ_ _).inv (ρ_ L).hom
        (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) hq' hq
        ((TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) l r' hr' (oV.fundamentalClassRel hl hκ hκf hf'))
        ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) m r hr (o.fundamentalClassRel hm hι hιf hf))
        (o.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel hm hι hιf hf L hF hr p
          q hq) :=
  (rfl)

/-- **Characteristic property of the shriek map on the boundary**:
`(g|_{∂Y})_!([∂X] ⌢ β) = [∂Y] ⌢ (g|_{∂Y})^*β` for `β ∈ Hᵖ(∂X; L)`. -/
-- Not `simp`: the type of the class `[∂X]` in the statement is the homology of the subspace of
-- the pair as `TopPair.singularHomologyδ` writes it, which `simp` rewrites by
-- `TopPair.toSSetPair_obj_left`.
theorem shriekBoundary_singularCapAddHom (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ)
    (hr : r + 1 = m) (hr' : r' + 1 = l) (hq : p + q = r) (hq' : p + q' = r')
    (β : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd.singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg hr hr' hq hq'
        ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd.singularCapAddHom ℤ (ρ_ _).inv
          (ρ_ L).hom hq ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) m r hr (o.fundamentalClassRel hm hι hιf hf)) β) =
      (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).snd.singularCapAddHom ℤ (ρ_ _).inv
        (ρ_ L).hom hq' ((TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) l r' hr' (oV.fundamentalClassRel hl hκ hκf hf'))
        ((TopCat.singularCohomologyMap
          (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) p).hom β) :=
  TopCat.shriek_singularCapAddHom ..

/-- The shriek map on the boundary is determined by its characteristic property: an additive map
`φ` with `φ([∂X] ⌢ β) = [∂Y] ⌢ (g|_{∂Y})^*β` for every `β ∈ Hᵖ(∂X; L)` is `(g|_{∂Y})_!`. -/
theorem shriekBoundary_unique (g : C(Y, X)) (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ)
    (hr : r + 1 = m) (hr' : r' + 1 = l) (hq : p + q = r) (hq' : p + q' = r')
    {φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
        (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj
        (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).snd}
    (hφ : ∀ β : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd.singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      φ ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd.singularCapAddHom ℤ (ρ_ _).inv
          (ρ_ L).hom hq ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) m r hr (o.fundamentalClassRel hm hι hιf hf)) β) =
        (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).snd.singularCapAddHom ℤ (ρ_ _).inv
          (ρ_ L).hom hq' ((TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyδ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) l r' hr' (oV.fundamentalClassRel hl hκ hκf hf'))
          ((TopCat.singularCohomologyMap
            (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) p).hom β)) :
    φ = o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg hr hr' hq hq' :=
  TopCat.shriek_unique _ _ _ _ _ _ hφ

/-- **The shriek map on the boundary of the identity** is the identity. -/
@[simp]
theorem shriekBoundary_id (hr : r + 1 = m) (hq : p + q = r) :
    o.shriekBoundary hm hι hιf hf o hm hι hιf hf L hF (ContinuousMap.id X) (mapsTo_id _) hr hr hq
      hq = AddMonoidHom.id _ := by
  have h : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id X)) (mapsTo_id _) =
      𝟙 (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) :=
    TopPair.ofSubsetMap_id _
  refine (shriekBoundary_def ..).trans ?_
  rw [h]
  exact TopCat.shriek_id hq _ _

/-- **Functoriality of the shriek map on the boundary**: `(g ∘ h)|_{∂Z}_! = h|_{∂Z}_! ∘ g|_{∂Y}_!`
for maps of pairs `h : (Z, ∂Z) → (Y, ∂Y)` and `g : (Y, ∂Y) → (X, ∂X)` between compact spaces with
collared boundaries and oriented interiors, `∂X` and `∂Y` being manifolds. -/
theorem shriekBoundary_comp {Z U : Type} {N'' : Type*} [TopologicalSpace Z] [TopologicalSpace N'']
    {ζ : U → Z} {f'' : N'' → Z} [TopologicalSpace U] [T2Space Z] [CompactSpace Z] [T2Space U]
    {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [ChartedSpace E'' U] {k : ℕ} (oU : HomologicalOrientation U E'' k) (hk : finrank ℝ E'' = k)
    (hζ : IsOpenEmbedding ζ) (hζf : range ζ = (range f'')ᶜ) (hf'' : IsCollared f'') {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' N']
    (hF' : finrank ℝ F' + 1 = l) {r'' q'' : ℕ} (g : C(Y, X))
    (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ) (h : C(Z, Y)) (hh : MapsTo h (range ζ)ᶜ (range κ)ᶜ)
    (hr : r + 1 = m) (hr' : r' + 1 = l) (hr'' : r'' + 1 = k) (hq : p + q = r) (hq' : p + q' = r')
    (hq'' : p + q'' = r'') :
    o.shriekBoundary hm hι hιf hf oU hk hζ hζf hf'' L hF (g.comp h) (hg.comp hh) hr hr'' hq hq'' =
      (oV.shriekBoundary hl hκ hκf hf' oU hk hζ hζf hf'' L hF' h hh hr' hr'' hq' hq'').comp
        (o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg hr hr' hq hq') := by
  rw [shriekBoundary_def, ← TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hh hg (hg.comp hh)
    (TopCat.ofHom_comp h g).symm]
  exact TopCat.shriek_comp _ _ hq'' hq' hq _ _ _
    (oV.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel hl hκ hκf hf' L hF' hr' p
      q' hq') _

end Boundary

/-! ### Boundary naturality -/

section Naturality

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F N] (hF : finrank ℝ F + 1 = m) (g : C(Y, X))
  (hg : MapsTo g (range κ)ᶜ (range ι)ᶜ)

/-- **The shriek maps commute with the maps from absolute to relative homology**:
`j_*(g_! y) = g_!(j_* y)` for `y ∈ H_q(X; L)`, where `j_*` is the map `H_q(X) → H_q(X, ∂X)` and
its analogue for `Y`, the shriek map on the left is
`TauCeti.HomologicalOrientation.shriekAbsolute` and the one on the right is
`TauCeti.HomologicalOrientation.shriekRel`. -/
theorem singularHomologyπ_shriekAbsolute (hq : p + q = m) (hq' : p + q' = l)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of X)) :
    (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyπ L q'
        (o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg hq hq' y) =
      o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq'
        ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyπ L q y) := by
  obtain ⟨β, rfl⟩ := (o.bijective_capFundamentalClassRel hm hι hιf hf L p q hq).2 y
  rw [shriekAbsolute_capFundamentalClassRel,
    ← absoluteCapFundamentalClassRel_singularCohomologyπ,
    ← absoluteCapFundamentalClassRel_singularCohomologyπ]
  -- Both sides cap `[Y, ∂Y]` with the image of `β` in `Hᵖ(Y)`, which can be formed before or
  -- after pulling back along `g`.
  refine Eq.trans ?_ (o.shriekRel_absoluteCapFundamentalClassRel hm hι hιf hf oV hl hκ hκf hf' L hF
    g hq hq' _).symm
  exact congrArg _ (TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap _ hg p β)

/-- **The shriek maps commute with the connecting morphisms**: `∂(g_! y) = (g|_{∂Y})_!(∂y)` for
`y ∈ H_{q+1}(X, ∂X; L)`, where `∂` is the connecting morphism `H_{q+1}(X, ∂X) → H_q(∂X)` and its
analogue for `Y`, the shriek map on the left is `TauCeti.HomologicalOrientation.shriekRel` and the
one on the right is `TauCeti.HomologicalOrientation.shriekBoundary`. -/
theorem singularHomologyδ_shriekRel (hq : p + (q + 1) = m) (hq' : p + (q' + 1) = l)
    (y : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
      (C := ModuleCat.{0} ℤ) L (q + 1)) :
    (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomologyδ L (q' + 1) q' rfl
        (o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq' y) =
      o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg (r := p + q) (r' := p + q')
        (by omega) (by omega) rfl rfl
        ((TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomologyδ L (q + 1) q rfl
          y) := by
  obtain ⟨α, rfl⟩ := (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hF p (q + 1)
    hq).2 y
  -- Restricting to `∂X` and pulling back along `g|_{∂Y}` is pulling back along `g` and restricting
  -- to `∂Y`, since `g|_{∂Y}` followed by the inclusion of `∂X` is the inclusion of `∂Y` followed
  -- by `g`.
  have hres : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L)
      (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg)) p).hom
        ((TopCat.singularCohomologyMap (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).map
          p).hom α) =
      (TopCat.singularCohomologyMap (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).map p).hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom α) := by
    have hw := congrArg (fun φ ↦ TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := L) φ p) (TopPair.Hom.w (TopPair.ofSubsetMap (TopCat.ofHom g) hg))
    rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp,
      TopPair.ofSubsetMap_fst] at hw
    have hα := ConcreteCategory.congr_hom hw α
    simp only [ConcreteCategory.comp_apply] at hα
    exact hα
  -- The connecting squares of the Lefschetz ladders of `Y` and of `X`, each with the sign `(-1)ᵖ`.
  have hY := oV.singularHomologyδ_absoluteCapFundamentalClassRel hl hκ hκf hf' L (m := p + q')
    (by omega) p q' hq' rfl ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom α)
  have hX := o.singularHomologyδ_absoluteCapFundamentalClassRel hm hι hιf hf L (m := p + q)
    (by omega) p q hq rfl α
  -- The characteristic property of `g_!` on `H_*(X, ∂X)`.
  have hshriek := o.shriekRel_absoluteCapFundamentalClassRel hm hι hιf hf oV hl hκ hκf hf' L hF g
    hq hq' α
  -- By these, both sides are `(-1)ᵖ` times a cap product with `[∂Y]`, of `α` pulled back to `∂Y`
  -- in the two possible orders.
  refine (congrArg _ hshriek).trans <| hY.trans <| Eq.trans ?_ (congrArg _ hX).symm
  -- These agree by the characteristic property of `(g|_{∂Y})_!` and the restriction square.
  rw [map_zsmul]
  refine congrArg (((-1 : ℤ) ^ p) • ·) ((TopCat.singularCapAddHom_apply ..).symm.trans ?_)
  refine Eq.trans ?_ (congrArg _ (TopCat.singularCapAddHom_apply ..))
  rw [shriekBoundary_singularCapAddHom]
  exact congrArg _ hres.symm

/-- **The shriek maps commute with the maps induced by the inclusions of the boundaries**:
`i_*((g|_{∂Y})_! y) = g_!(i_* y)` for `y ∈ H_q(∂X; L)`, where `i_*` is the map
`H_q(∂X) → H_q(X)` induced by the inclusion and its analogue for `Y`, the shriek map on the left is
`TauCeti.HomologicalOrientation.shriekBoundary` and the one on the right is
`TauCeti.HomologicalOrientation.shriekAbsolute`. -/
theorem map_shriekBoundary {r r' : ℕ} (hr : r + 1 = m) (hr' : r' + 1 = l) (hq : p + q = r)
    (hq' : p + q' = r')
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj
      (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).snd) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).map
        (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).map).hom
        (o.shriekBoundary hm hι hιf hf oV hl hκ hκf hf' L hF g hg hr hr' hq hq' y) =
      o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg (p := p + 1) (by omega) (by omega)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
          (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).map).hom y) := by
  obtain ⟨β, rfl⟩ := (o.bijective_singularCapAddHom_singularHomologyδ_fundamentalClassRel hm hι hιf
    hf L hF hr p q hq).2 y
  -- The squares of the Lefschetz ladders of `Y` and of `X` between the connecting morphisms in
  -- cohomology and the maps induced by the inclusions of the boundaries: `[Y, ∂Y] ⌢ δγ` is
  -- `i_*([∂Y] ⌢ γ)`, and likewise for `X`.
  have hY := oV.capFundamentalClassRel_singularCohomologyδ hl hκ hκf hf' L hr' p q' hq'
    ((TopCat.singularCohomologyMap (TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom g) hg))
      p).hom β)
  have hX := o.capFundamentalClassRel_singularCohomologyδ hm hι hιf hf L hr p q hq β
  -- The naturality of the connecting morphism in cohomology in the map of pairs `g`.
  have hδ := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyδ_naturality (TopPair.ofSubsetMap (TopCat.ofHom g) hg) p (p + 1) rfl)
    β
  simp only [ConcreteCategory.comp_apply] at hδ
  -- By the characteristic property of `(g|_{∂Y})_!` and the two squares, both sides cap `[Y, ∂Y]`
  -- with the image under `δ` of `β` pulled back to `∂Y`, before or after `g^*`.
  rw [shriekBoundary_singularCapAddHom]
  refine ((congrArg _ (TopCat.singularCapAddHom_apply ..)).trans hY.symm).trans ?_
  refine Eq.trans ?_ (congrArg (o.shriekAbsolute hm hι hιf hf oV hl hκ hκf hf' L g hg
    (p := p + 1) (by omega) (by omega)) ((congrArg _ (TopCat.singularCapAddHom_apply ..)).trans
      hX.symm)).symm
  rw [shriekAbsolute_capFundamentalClassRel]
  exact congrArg _ hδ.symm

end Naturality

end HomologicalOrientation

end TauCeti
