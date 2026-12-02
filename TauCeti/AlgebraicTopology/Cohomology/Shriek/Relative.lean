/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Lefschetz
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Subdomain

/-!
# Shriek maps between compact manifolds with collared boundary

Let `X` and `Y` be compact Hausdorff spaces with interiors `ι : M → X` and `κ : V → Y`, oriented
manifolds of dimensions `m` and `l`, whose complements `∂X` and `∂Y` are collared. Capping
absolute cohomology with the fundamental classes relative to the boundary gives the maps
`D_X : Hᵖ(X; L) → H_{m-p}(X, ∂X; L)` and `D_Y : Hᵖ(Y; L) → H_{l-p}(Y, ∂Y; L)`
(`TauCeti.HomologicalOrientation.absoluteCapFundamentalClassRel`), and `D_X` is bijective by
Lefschetz duality when `∂X` is itself a manifold
(`TauCeti.HomologicalOrientation.bijective_absoluteCapFundamentalClassRel`). For a continuous map
`g : Y → X` the **shriek map** (`TauCeti.HomologicalOrientation.shriekRel`) is

`g_! = D_Y ∘ g^* ∘ D_X⁻¹ : H_q(X, ∂X; L) → H_{q'}(Y, ∂Y; L)`,  `p + q = m`, `p + q' = l`,

characterized by `g_!([X, ∂X] ⌢ β) = [Y, ∂Y] ⌢ g^*β`
(`TauCeti.HomologicalOrientation.shriekRel_absoluteCapFundamentalClassRel`). The map `g` need not
send `∂Y` into `∂X`. This is the description `f_! = D ∘ f^* ∘ D⁻¹` of shriek maps by duality
(Barraud–Damian–Humilière–Oancea, Proposition 11.3.2 of their book on Morse homology with DG
coefficients), for compact manifolds with collared boundary and coefficients in an abelian group.
It is functorial, `id_! = id` and `(g ∘ h)_! = h_! ∘ g_!`
(`TauCeti.HomologicalOrientation.shriekRel_id`, `TauCeti.HomologicalOrientation.shriekRel_comp`),
and compatible with the shriek maps between such a space and closed manifolds of
`TauCeti.AlgebraicTopology.Cohomology.Shriek.Lefschetz`: for `π : X → Q` with `Q` closed,
`g_! ∘ π_! = (π ∘ g)_!` (`TauCeti.HomologicalOrientation.shriekRel_comp_shriekIntoRel`), and for
`φ : S → Y` with `S` closed, `φ_! ∘ g_! = (g ∘ φ)_!`
(`TauCeti.HomologicalOrientation.shriekFromRel_comp_shriekRel`).

## The codimension-zero shriek map

Let `W` be a compact space with collared boundary and oriented interior `M`, and let `g : Y → W`
embed a compact space with collared boundary, mapping its interior into `M` through an open
embedding `j : V → M`, as the inclusion of the closure `Ū` of a domain `U` with collared boundary
in the interior of `W`. Then the shriek map `j_{U!} : H_*(W, ∂W) → H_*(Ū, ∂U)` is also defined by
excision, as `TauCeti.subdomainShriek`, with no hypothesis on `∂W`. It commutes with capping,

`j_{U!}([W, ∂W] ⌢ β) = [Ū, ∂U] ⌢ g^*β`

(`TauCeti.HomologicalOrientation.subdomainShriek_absoluteCapFundamentalClassRel`), for `Ū` oriented
by restriction: `j_{U!}[W, ∂W] = [Ū, ∂U]`
(`TauCeti.HomologicalOrientation.subdomainShriek_fundamentalClassRel`), so, composed with
`TauCeti.subdomainShriek_comp_localHomologyMap`, the excision map `H_*(Ū, ∂U) → H_*(W, W ∖ U)`
induced by `g` carries `[Ū, ∂U]` to the restriction of `[W, ∂W]`, and both sides are capped with
`β` by naturality of the cap product. So `j_{U!}` is the shriek map
`g_!` when `∂W` is a manifold (`TauCeti.HomologicalOrientation.shriekRel_eq_subdomainShriek`). For
any `∂W`, following the shriek map `π_!` of a map `π : W → Q` to a closed oriented manifold by
`j_{U!}` gives the shriek map of `π ∘ g`,

`j_{U!} ∘ π_! = (π ∘ g)_!`

(`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`). In the cotangent criterion of
Barraud, Damian, Humilière and Oancea, `W` is a codisc bundle `D*Q`, `π` its projection and `π_!`
its Thom isomorphism, and the map `π_{U!}` of a domain `U ⊆ D*Q` is `j_{U!} ∘ π_!`; this identifies
it with the shriek map of the projection `π ∘ g : Ū → Q`. With the composite through `Ū` this gives
their Proposition 5.13 for `π_{U!}`: for a map `φ : S → Ū` from a closed oriented manifold with
`(π ∘ g ∘ φ)_*[S] = d • [Q]`, the kernel of `j_{U!} ∘ π_!` is `d`-torsion
(`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_subdomainShriek_shriekIntoRel_eq_zero`).

## Main definitions

* `TauCeti.HomologicalOrientation.shriekRel`: the shriek map `H_q(X, ∂X; L) → H_{q'}(Y, ∂Y; L)` of
  a map `Y → X`.

## Main results

* `TauCeti.HomologicalOrientation.shriekRel_absoluteCapFundamentalClassRel`,
  `TauCeti.HomologicalOrientation.shriekRel_unique`: the characteristic property, which determines
  the shriek map.
* `TauCeti.HomologicalOrientation.shriekRel_id`, `TauCeti.HomologicalOrientation.shriekRel_comp`:
  functoriality.
* `TauCeti.HomologicalOrientation.shriekRel_comp_shriekIntoRel`,
  `TauCeti.HomologicalOrientation.shriekFromRel_comp_shriekRel`: compatibility with the shriek maps
  to and from closed manifolds.
* `TauCeti.HomologicalOrientation.subdomainShriek_absoluteCapFundamentalClassRel`: the excision
  shriek map of a codimension-zero subdomain commutes with capping.
* `TauCeti.HomologicalOrientation.shriekRel_eq_subdomainShriek`: it is the shriek map of the
  inclusion.
* `TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`: `j_{U!} ∘ π_! = (π ∘ g)_!`.
* `TauCeti.HomologicalOrientation.zsmul_eq_zero_of_subdomainShriek_shriekIntoRel_eq_zero`: the
  kernel of `j_{U!} ∘ π_!` is `d`-torsion.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.9 and 5.13 and their
  proofs.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 11.3.2.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Topology Set AlgebraicTopology

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HomologicalOrientation

/-! ### The shriek map of a map between manifolds with collared boundary -/

section Pair

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
  (o : HomologicalOrientation M E m) (hm : finrank ℝ E = m) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)
  {Y V : Type} {N' : Type*} [TopologicalSpace Y] [TopologicalSpace N'] {κ : V → Y}
  {f' : N' → Y} [TopologicalSpace V] [T2Space Y] [CompactSpace Y] [T2Space V] {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' V] {l : ℕ}
  (oV : HomologicalOrientation V E' l) (hl : finrank ℝ E' = l) (hκ : IsOpenEmbedding κ)
  (hκf : range κ = (range f')ᶜ) (hf' : IsCollared f') (L : ModuleCat.{0} ℤ)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (hF : finrank ℝ F + 1 = m) {p q q' q'' : ℕ}

/-- **The shriek map** `g_! = D_Y ∘ g^* ∘ D_X⁻¹ : H_q(X, ∂X; L) →+ H_{q'}(Y, ∂Y; L)` of a continuous
map `g : Y → X` between compact spaces with collared boundaries and oriented interiors of dimensions
`l` and `m`, for `p + q = m` and `p + q' = l`. Here `D_X` and `D_Y` cap absolute cohomology with the
fundamental classes relative to the boundary
(`TauCeti.HomologicalOrientation.absoluteCapFundamentalClassRel`), and `D_X` is invertible by
Lefschetz duality since `∂X` is a manifold of dimension `m - 1`
(`TauCeti.HomologicalOrientation.bijective_absoluteCapFundamentalClassRel`). -/
def shriekRel (g : C(Y, X)) (hq : p + q = m) (hq' : p + q' = l) :
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q →+
      (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomology
        (C := ModuleCat.{0} ℤ) L q' :=
  (oV.absoluteCapFundamentalClassRel hl hκ hκf hf' L p q' hq').hom.toAddMonoidHom.comp <|
    (TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom.toAddMonoidHom.comp
      (AddEquiv.ofBijective (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq).hom
        (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hF p q hq)).symm.toAddMonoidHom

/-- **Characteristic property of the shriek map** of `g : Y → X`:
`g_!([X, ∂X] ⌢ β) = [Y, ∂Y] ⌢ g^*β`. -/
@[simp]
theorem shriekRel_absoluteCapFundamentalClassRel (g : C(Y, X)) (hq : p + q = m)
    (hq' : p + q' = l)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq'
        (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) =
      oV.absoluteCapFundamentalClassRel hl hκ hκf hf' L p q' hq'
        ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom β) := by
  have hβ : (AddEquiv.ofBijective (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq).hom
      (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hF p q hq)).symm
      (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) = β :=
    (AddEquiv.ofBijective _ _).symm_apply_apply β
  -- Unfolded, `g_!([X, ∂X] ⌢ β)` is `D_Y(g^*(D_X⁻¹([X, ∂X] ⌢ β)))`.
  exact congrArg (fun b ↦ oV.absoluteCapFundamentalClassRel hl hκ hκf hf' L p q' hq'
    ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom b)) hβ

/-- The shriek map of `g : Y → X` is determined by its characteristic property: an additive map
`φ` with `φ([X, ∂X] ⌢ β) = [Y, ∂Y] ⌢ g^*β` for every `β` is `g_!`. -/
theorem shriekRel_unique (g : C(Y, X)) (hq : p + q = m) (hq' : p + q' = l)
    {φ : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q →+
      (TopPair.ofSubset ((range κ)ᶜ : Set (TopCat.of Y))).singularHomology
        (C := ModuleCat.{0} ℤ) L q'}
    (hφ : ∀ β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      φ (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) =
        oV.absoluteCapFundamentalClassRel hl hκ hκf hf' L p q' hq'
          ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom β)) :
    φ = o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq' := by
  ext y
  obtain ⟨β, rfl⟩ := (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hF p q hq).2 y
  exact (hφ β).trans
    (o.shriekRel_absoluteCapFundamentalClassRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq' β).symm

/-- **The shriek map of the identity** is the identity. -/
@[simp]
theorem shriekRel_id (hq : p + q = m) :
    o.shriekRel hm hι hιf hf o hm hι hιf hf L hF (ContinuousMap.id X) hq hq =
      AddMonoidHom.id _ := by
  refine (shriekRel_unique o hm hι hιf hf o hm hι hιf hf L hF _ hq hq fun β ↦ ?_).symm
  rw [AddMonoidHom.id_apply, TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ModuleCat.id_apply]

/-- **Compatibility with the shriek maps of maps to closed manifolds**: `g_! ∘ π_! = (π ∘ g)_!` for
continuous maps `g : Y → X` and `π : X → Q`, with `Q` a closed oriented manifold. -/
theorem shriekRel_comp_shriekIntoRel {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Q]
    {n : ℕ} (oQ : HomologicalOrientation Q G n) (hn : finrank ℝ G = n) (π : C(X, Q)) (g : C(Y, X))
    (hq : p + q = n) (hq' : p + q' = m) (hq'' : p + q'' = l) :
    (o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq' hq'').comp
        (o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq') =
      oV.shriekIntoRel hl hκ hκf hf' oQ hn L (π.comp g) hq hq'' := by
  refine oV.shriekIntoRel_unique hl hκ hκf hf' oQ hn L (π.comp g) hq hq'' fun α ↦ ?_
  rw [AddMonoidHom.comp_apply, shriekIntoRel_singularCapAddHom,
    shriekRel_absoluteCapFundamentalClassRel, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

/-- **Compatibility with the shriek maps of maps from closed manifolds**: `φ_! ∘ g_! = (g ∘ φ)_!`
for continuous maps `φ : S → Y` and `g : Y → X`, with `S` a closed oriented manifold, `∂X` and `∂Y`
being manifolds. -/
theorem shriekFromRel_comp_shriekRel {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H S]
    {d : ℕ} (oS : HomologicalOrientation S H d) (hd : finrank ℝ H = d) {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' N']
    (hF' : finrank ℝ F' + 1 = l) (g : C(Y, X)) (φ : C(S, Y)) (hq : p + q = m) (hq' : p + q' = l)
    (hq'' : p + q'' = d) :
    (oV.shriekFromRel hl hκ hκf hf' oS hd L hF' φ hq' hq'').comp
        (o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq') =
      o.shriekFromRel hm hι hιf hf oS hd L hF (g.comp φ) hq hq'' := by
  refine o.shriekFromRel_unique hm hι hιf hf oS hd L hF (g.comp φ) hq hq'' fun β ↦ ?_
  rw [AddMonoidHom.comp_apply, shriekRel_absoluteCapFundamentalClassRel,
    shriekFromRel_absoluteCapFundamentalClassRel, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

/-- **Functoriality**: `(g ∘ h)_! = h_! ∘ g_!` for continuous maps `h : Z → Y` and `g : Y → X`
between compact spaces with collared boundaries and oriented interiors, `∂X` and `∂Y` being
manifolds. -/
theorem shriekRel_comp {Z U : Type} {N'' : Type*} [TopologicalSpace Z] [TopologicalSpace N'']
    {ζ : U → Z} {f'' : N'' → Z} [TopologicalSpace U] [T2Space Z] [CompactSpace Z] [T2Space U]
    {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    [ChartedSpace E'' U] {k : ℕ} (oU : HomologicalOrientation U E'' k) (hk : finrank ℝ E'' = k)
    (hζ : IsOpenEmbedding ζ) (hζf : range ζ = (range f'')ᶜ) (hf'' : IsCollared f'') {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' N']
    (hF' : finrank ℝ F' + 1 = l) (g : C(Y, X)) (h : C(Z, Y)) (hq : p + q = m) (hq' : p + q' = l)
    (hq'' : p + q'' = k) :
    o.shriekRel hm hι hιf hf oU hk hζ hζf hf'' L hF (g.comp h) hq hq'' =
      (oV.shriekRel hl hκ hκf hf' oU hk hζ hζf hf'' L hF' h hq' hq'').comp
        (o.shriekRel hm hι hιf hf oV hl hκ hκf hf' L hF g hq hq') := by
  refine (shriekRel_unique o hm hι hιf hf oU hk hζ hζf hf'' L hF (g.comp h) hq hq''
    fun β ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, shriekRel_absoluteCapFundamentalClassRel,
    shriekRel_absoluteCapFundamentalClassRel, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

end Pair

/-! ### The shriek map of a codimension-zero subdomain -/

section Subdomain

variable {W M Y V : Type} {N N' : Type*} [TopologicalSpace W] [TopologicalSpace M]
  [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace N] [TopologicalSpace N']
  [T2Space W] [CompactSpace W] [T2Space M] [T2Space Y] [CompactSpace Y] [T2Space V] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [ChartedSpace E V] {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n)
  {ι : M → W} {f : N → W} (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ)
  (hf : IsCollared f) {g : C(Y, W)} (hg : Function.Injective g) {κ : V → Y} {f' : N' → Y}
  (hκ : IsOpenEmbedding κ) (hκf : range κ = (range f')ᶜ) (hf' : IsCollared f') {j : V → M}
  (hj : IsOpenEmbedding j) (hjκ : ι ∘ j = g ∘ κ) (L : ModuleCat.{0} ℤ) {p q : ℕ}

/-- **The excision shriek map commutes with capping.** Let `g : Y → W` embed a compact space with
collared boundary into `W`, mapping the interior of `Y` into that of `W` through an open embedding
`j : V → M`, as the inclusion of the closure `Ū` of a domain `U` with collared boundary in the
interior of a compact manifold `W`. Then the excision shriek map
`j_{U!} : H_q(W, ∂W; L) → H_q(Ū, ∂U; L)` (`TauCeti.subdomainShriek`) satisfies
`j_{U!}([W, ∂W] ⌢ β) = [Ū, ∂U] ⌢ g^*β`, for `Ū` oriented by restriction. -/
theorem subdomainShriek_absoluteCapFundamentalClassRel (hq : p + q = n)
    (β : (TopCat.of W).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    subdomainShriek L (g.continuous.isClosedEmbedding hg) hκ hf' hκf (hjκ ▸ hι.comp hj)
        (hjκ ▸ range_comp_subset_range j ι) q
        (o.absoluteCapFundamentalClassRel hn hι hιf hf L p q hq β) =
      (o.comap hj).absoluteCapFundamentalClassRel hn hκ hκf hf' L p q hq
        ((TopCat.singularCohomologyMap (TopCat.ofHom g) p).hom β) := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hgκ : IsOpenEmbedding (g ∘ κ) := hjκ ▸ hι.comp hj
  have hS : range (g ∘ κ) ⊆ range ι := hjκ ▸ range_comp_subset_range j ι
  have h : g ⁻¹' range (g ∘ κ) ⊆ range κ := (hg.preimage_range_comp κ).subset
  have := isIso_localHomologyMap_of_isCollared L (g.continuous.isClosedEmbedding hg) hκ hf' hκf
    hgκ h q
  -- Compare the images in `H_q(W, W ∖ g(κ(V)))`, into which `localHomologyMap` is injective by
  -- excision.
  apply ConcreteCategory.injective_of_mono_of_preservesPullback (localHomologyMap L g h q)
  -- Both sides are the restriction of `[W, ∂W]` capped with `β`.
  have hW := ConcreteCategory.congr_hom (TopPair.absoluteSingularCap_naturality
    (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W) (B := (range ι)ᶜ)
      (B' := (range (g ∘ κ))ᶜ) (𝟙 _) (compl_subset_compl.2 hS)) ℤ (ρ_ R).inv (ρ_ L).hom p q n hq β)
    (o.fundamentalClassRel hn hι hιf hf)
  have hY := ConcreteCategory.congr_hom (TopPair.absoluteSingularCap_naturality
    (TopPair.ofSubsetMap (X := TopCat.of Y) (Y := TopCat.of W) (B := (range κ)ᶜ)
      (B' := (range (g ∘ κ))ᶜ) (TopCat.ofHom g)
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) ℤ (ρ_ R).inv (ρ_ L).hom p q n hq
      β) ((o.comap hj).fundamentalClassRel hn hκ hκf hf')
  have hclass : localHomologyMap R g h n ((o.comap hj).fundamentalClassRel hn hκ hκf hf') =
      localHomologyRestriction R hS n (o.fundamentalClassRel hn hι hιf hf) := by
    rw [← o.subdomainShriek_fundamentalClassRel hn hι hιf hf hg hκ hκf hf' hj hjκ,
      ← ConcreteCategory.comp_apply, subdomainShriek_comp_localHomologyMap]
  simp only [ConcreteCategory.comp_apply] at hW hY
  -- The restriction is induced by the identity of `W`, which pulls `β` back to itself.
  have hid : TopCat.singularCohomologyMap (R := R) (k := ℤ) (M := L) (TopPair.Hom.fst
      (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W) (B := (range ι)ᶜ)
        (B' := (range (g ∘ κ))ᶜ) (𝟙 _) (compl_subset_compl.2 hS))) p β = β := by
    rw [TopPair.ofSubsetMap_fst (X := TopCat.of W) (Y := TopCat.of W) (B := (range ι)ᶜ)
      (B' := (range (g ∘ κ))ᶜ) (𝟙 _) (compl_subset_compl.2 hS)]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ p) β
  rw [hid] at hW
  rw [TopPair.ofSubsetMap_fst] at hY
  rw [localHomologyRestriction_def, localHomologyMap_def] at hclass
  rw [← ConcreteCategory.comp_apply, subdomainShriek_comp_localHomologyMap,
    localHomologyRestriction_def, localHomologyMap_def]
  -- `absoluteCapFundamentalClassRel_apply` is stated for the cohomology of the ambient space of the
  -- pair, which is that of `TopCat.of W` only up to unfolding, so it is applied by unification
  -- rather than by `rw`.
  refine (congrArg _ (absoluteCapFundamentalClassRel_apply o hn hι hιf hf L p q hq β)).trans ?_
  refine (hW.trans ?_).trans (congrArg _ (absoluteCapFundamentalClassRel_apply (o.comap hj) hn hκ
    hκf hf' L p q hq _)).symm
  rw [← hclass]
  exact hY.symm

/-- **The excision shriek map is the shriek map of the inclusion.** When the boundary of `W` is a
manifold, the excision shriek map `j_{U!} : H_q(W, ∂W; L) → H_q(Ū, ∂U; L)` of a codimension-zero
subdomain is the shriek map `g_! = D_Ū ∘ g^* ∘ D_W⁻¹` of its inclusion `g`, for `Ū` oriented by
restriction. -/
theorem shriekRel_eq_subdomainShriek {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F N] (hF : finrank ℝ F + 1 = n) (hq : p + q = n) :
    o.shriekRel hn hι hιf hf (o.comap hj) hn hκ hκf hf' L hF g hq hq =
      (subdomainShriek L (g.continuous.isClosedEmbedding hg) hκ hf' hκf (hjκ ▸ hι.comp hj)
        (hjκ ▸ range_comp_subset_range j ι) q).hom.toAddMonoidHom :=
  (shriekRel_unique o hn hι hιf hf (o.comap hj) hn hκ hκf hf' L hF g hq hq fun β ↦
    o.subdomainShriek_absoluteCapFundamentalClassRel hn hι hιf hf hg hκ hκf hf' hj hjκ L hq β).symm

section Closed

variable {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] {G : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [ChartedSpace G Q] {l : ℕ}
  (oQ : HomologicalOrientation Q G l) (hl : finrank ℝ G = l) {q' : ℕ}

/-- **The excision shriek map after the shriek map of a map to a closed manifold**: for
`π : W → Q` with `Q` a closed oriented manifold, `j_{U!}(π_! y) = (π ∘ g)_! y`. For the projection
`π` of a codisc bundle `W = D*Q`, `π_!` is its Thom isomorphism and `j_{U!} ∘ π_!` is the map
`π_{U!}` of the cotangent criterion of Barraud–Damian–Humilière–Oancea: it is the shriek map of the
projection `π ∘ g : Ū → Q`. -/
theorem subdomainShriek_shriekIntoRel (π : C(W, Q)) (hq : p + q = l) (hq' : p + q' = n)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)) :
    subdomainShriek L (g.continuous.isClosedEmbedding hg) hκ hf' hκf (hjκ ▸ hι.comp hj)
        (hjκ ▸ range_comp_subset_range j ι) q' (o.shriekIntoRel hn hι hιf hf oQ hl L π hq hq' y) =
      (o.comap hj).shriekIntoRel hn hκ hκf hf' oQ hl L (π.comp g) hq hq' y := by
  obtain ⟨α, rfl⟩ := (oQ.bijective_singularCapAddHom_fundamentalClass hl L p q hq).2 y
  rw [shriekIntoRel_singularCapAddHom, shriekIntoRel_singularCapAddHom,
    o.subdomainShriek_absoluteCapFundamentalClassRel hn hι hιf hf hg hκ hκf hf' hj hjκ L hq',
    ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

/-- **The kernel of `j_{U!} ∘ π_!` is `d`-torsion** (Barraud–Damian–Humilière–Oancea, Proposition
5.13, for the map `π_{U!} = j_{U!} ∘ π_!` of their cotangent criterion): for `π : W → Q` and a map
`φ : S → Ū` with `S` and `Q` closed oriented manifolds of the same dimension and
`(π ∘ g ∘ φ)_*[S] = d • [Q]`, every class `y ∈ H_q(Q; L)` with `j_{U!}(π_! y) = 0` satisfies
`d • y = 0`. -/
theorem zsmul_eq_zero_of_subdomainShriek_shriekIntoRel_eq_zero {F' : Type} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' N'] (hF' : finrank ℝ F' + 1 = n)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H S] (oS : HomologicalOrientation S H l)
    (hH : finrank ℝ H = l) (π : C(W, Q)) (φ : C(S, Y)) (hq : p + q = l) (hq' : p + q' = n)
    {d : ℤ} (hd : oS.mapFundamentalClass hH (π.comp (g.comp φ)) = d • oQ.fundamentalClass hl)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : subdomainShriek L (g.continuous.isClosedEmbedding hg) hκ hf' hκf (hjκ ▸ hι.comp hj)
      (hjκ ▸ range_comp_subset_range j ι) q' (o.shriekIntoRel hn hι hιf hf oQ hl L π hq hq' y) =
        0) :
    d • y = 0 := by
  rw [o.subdomainShriek_shriekIntoRel hn hι hιf hf hg hκ hκf hf' hj hjκ L oQ hl π hq hq'] at hy
  exact (o.comap hj).zsmul_eq_zero_of_shriekIntoRel_eq_zero hn hκ hκf hf' oQ hl L hF' oS hH
    (π.comp g) φ hq hq' hd hy

end Closed

end Subdomain

end HomologicalOrientation

end TauCeti
