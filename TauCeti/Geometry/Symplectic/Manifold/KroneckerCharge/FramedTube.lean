/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.Cap
public import TauCeti.Geometry.Manifold.PontryaginThom.ClosedTube
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic

/-!
# Relative classes on the cores of framed tubes are determined by their charges

Let `τ : S × ℂ → Y` be a framed tube around `f : S → Y` (`TauCeti.IsFramedTube`) whose core `f(S)`
is closed, as it is when `S` is compact and `Y` Hausdorff. Its **normal discs**
`z ↦ τ (x, z)`, for `x ∈ S` (`TauCeti.IsFramedTube.normalDisc`), meet the core exactly at their
centre, so every class `c ∈ H²(Y, Y ∖ f(S); ℤ)` has a charge on each of them
(`TauCeti.relativeCharge`, the relative Euler degree of `c` along the disc). This file shows that
these charges determine `c`, and computes `c` from them.

* **The charge of a normal disc is read on the fibre.** The tube is a map of pairs from the Thom
  pair `(S × ℂ, S × (ℂ ∖ {0}))` of the product bundle to `(Y, Y ∖ f(S))`, and the normal disc at
  `x` is the unit disc of the fibre over `x`. So the charge of `c` on it is the charge on the unit
  disc of `ℂ` of the restriction of `c` to the fibre pair `(ℂ, ℂ ∖ {0})` over `x`
  (`TauCeti.IsFramedTube.framingPairMap`), that is, its pairing with the local orientation of `ℂ`
  (`TauCeti.relativeCharge_coe_eq_singularKronecker_localOrientation`,
  `TauCeti.IsFramedTube.relativeCharge_normalDisc_eq_singularKronecker`).
* **Classes are determined by their charges on normal discs.** By excision along the open tube,
  `H²(Y, Y ∖ f(S))` is the second cohomology of the Thom pair of the product bundle, whose classes
  are determined on the fibres (`TauCeti.singularCohomology_prodThomPair_ext`), and a class of
  `H²(ℂ, ℂ ∖ {0}; ℤ)` is determined by its pairing with the local orientation. Hence two classes
  with the same charges on all normal discs are equal
  (`TauCeti.IsFramedTube.singularCohomology_ext_relativeCharge`).
* **Charges are constant along a connected core.** A path in `S` moves one normal disc to another
  through discs meeting the core only at their centres, so when `S` is path-connected every
  normal disc has the same charge (`TauCeti.IsFramedTube.relativeCharge_normalDisc_eq`).
* **The Thom class of the tube has charge one.** Assume now that `S` is compact and `Y` Hausdorff,
  so that the collapse below is defined. Let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting
  to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation, and
  `c_τ : (Y, Y ∖ f(S)) → (ℂ⁺, ℂ⁺ ∖ 0)` the Pontryagin–Thom collapse of the tube. Then `c_τ^* θ`
  has charge `1` on every normal disc
  (`TauCeti.IsFramedTube.relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap`),
  since the collapse reads on the normal disc as the inclusion of the unit disc into `ℂ`.

Consequently, for a compact path-connected `S` and a Hausdorff `Y`, every class of
`H²(Y, Y ∖ f(S); ℤ)` is its charge on any normal disc times the Thom class `c_τ^* θ`
(`TauCeti.IsFramedTube.eq_relativeCharge_normalDisc_smul`).

**Finitely many tubes.** Let `τ i : S i × ℂ → Y` be framed tubes around path-connected compact
cores `f i (S i)` in a Hausdorff space, the image of each tube missing the cores of the others, and
let `Z = ⋃ i, f i (S i)`. A relative class
supported on `Z` splits as a sum of classes supported on the separate cores
(`TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint`), and the normal discs
of one tube miss the other cores. So every `c ∈ H²(Y, Y ∖ Z; ℤ)` is

`c = ∑ i, m i • c_(τ i)^* θ`,   `m i` the charge of `c` on a normal disc of `τ i`

(`TauCeti.eq_sum_relativeCharge_normalDisc_smul`), and its image in `H²(Y; ℤ)` is the same sum of
the absolute Thom classes of the tubes
(`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul`). The Thom class of `τ i` has
charge `1` on the normal discs of `τ i` and charge `0` on those of the other tubes
(`TauCeti.relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self`,
`TauCeti.relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne`), so
the charges of `c` are constant along each core (`TauCeti.relativeCharge_normalDisc_iUnion_eq`).

**Closed tubes.** When the tubes have pairwise disjoint images, the same expansion holds for a class
supported only on the closed tubes `N = ⋃ i, τ i (S i × closedBall 0 r)` of a radius `r < 1`,
rather than on the cores: the image in `H²(Y; ℤ)` of `c ∈ H²(Y, Y ∖ N; ℤ)` is the sum of the
absolute Thom classes of the tubes, weighted by the charges of `c` on their normal discs
(`TauCeti.singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul_of_closedBall`). A normal disc
meets `N` in its closed subdisc of radius `r`
(`TauCeti.preimage_normalDisc_iUnion_image_closedBall`), so these charges are defined. And `c`
comes from a class supported on the cores, with the same charges, because restricting from the
complement of the cores to the complement of the closed tubes is an isomorphism
(`TauCeti.isIso_singularCohomologyComplRestrict_iUnion`).

For a complex line bundle with a section whose zero set is `Z`, given framed tubes as above around
the components of `Z`, the relative Euler class of the section has as charges the zero charges of
the section (`ContinuousMap.sectionZeroCharge_eq_relativeCharge`), and its image in `H²(Y; ℤ)` is
the Euler class. Combining this with the results above expresses the Euler class as the sum of the
Thom classes of the tubes, each weighted by the winding number of the section around the
corresponding component
(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §6 (the Thom class of a tubular neighbourhood).
-/

public section

noncomputable section

open CategoryTheory Function Set Topology AlgebraicTopology TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace TauCeti

namespace IsFramedTube

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {f : S → Y} {τ : S × ℂ → Y}

/-! ### Normal discs -/

/-- The **normal disc** of a framed tube `τ : S × ℂ → Y` at `x ∈ S`: the unit disc
`z ↦ τ (x, z)` of the fibre of the tube over `x`. It meets the core `f(S)` only at its centre
(`TauCeti.IsFramedTube.preimage_normalDisc_range`). -/
def normalDisc (h : IsFramedTube f τ) (x : S) : C(𝔻, Y) :=
  (h.framing x).comp ⟨(↑), Complex.UnitDisc.continuous_coe⟩

/-- The normal disc at `x` sends `z` to `τ (x, z)`. -/
@[simp]
theorem normalDisc_apply (h : IsFramedTube f τ) (x : S) (z : 𝔻) :
    h.normalDisc x z = τ (x, (z : ℂ)) :=
  h.framing_apply x z

/-- A normal disc meets the core exactly at its centre. -/
theorem preimage_normalDisc_range (h : IsFramedTube f τ) (x : S) :
    h.normalDisc x ⁻¹' range f = {0} := by
  ext z
  rw [mem_preimage, normalDisc_apply, h.apply_mem_range_iff, Complex.UnitDisc.coe_eq_zero,
    mem_singleton_iff]

/-- A normal disc meets the core in a compact set. -/
theorem isCompact_preimage_normalDisc_range (h : IsFramedTube f τ) (x : S) :
    IsCompact (h.normalDisc x ⁻¹' range f) := by
  rw [h.preimage_normalDisc_range]
  exact isCompact_singleton

/-! ### The charge of a normal disc -/

/-- The framed tube as a map of pairs from the Thom pair `(S × ℂ, S × (ℂ ∖ {0}))` of the product
bundle to `(Y, Y ∖ f(S))`. -/
private def prodThomPairTubeMap (h : IsFramedTube f τ) :
    prodThomPair S ℂ ⟶ TopPair.ofSubset (X := TopCat.of Y) (range f)ᶜ :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨τ, h.isOpenEmbedding.continuous⟩) fun ⟨_, _⟩ hp hpf ↦ hp <|
    h.apply_mem_range_iff.1 <| by
      simpa only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk] using hpf

/-- The tube restricted to the fibre pair over `x` is the framing at `x`. -/
private theorem prodThomPairFiberMap_comp_prodThomPairTubeMap (h : IsFramedTube f τ) (x : S) :
    prodThomPairFiberMap ℂ x ≫ h.prodThomPairTubeMap = h.framingPairMap x :=
  TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun v ↦ by
    simp only [prodThomPairTubeMap, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      prodThomPairFiberMap_fst_apply, framingPairMap_fst, ConcreteCategory.hom_ofHom,
      framing_apply]
    exact TopPair.ofSubsetMap_fst_apply _ _ _)

/-- By excision along the open tube, pulling back to the Thom pair of the product bundle is an
isomorphism on relative cohomology. -/
private theorem isIso_singularCohomologyMap_prodThomPairTubeMap (h : IsFramedTube f τ)
    (hf : IsClosed (range f)) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) h.prodThomPairTubeMap 2) :=
  TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding
    (f := TopCat.ofHom ⟨τ, h.isOpenEmbedding.continuous⟩) (S := {p : S × ℂ | p.2 ≠ 0})
    (T := (range f)ᶜ) h.isOpenEmbedding _
    (fun ⟨_, _⟩ hp hp0 ↦ hp <| by
      simpa only [ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk] using
        h.apply_mem_range_iff.2 hp0)
    hf.isOpen_compl
    (fun y hy ↦ by
      obtain ⟨x, rfl⟩ := not_not.1 hy
      exact ⟨(x, 0), h.apply_zero x⟩) 2

/-- The charge of a class of `(ℂ, ℂ ∖ {0})` on the unit disc `𝔻 ↪ ℂ`, written as a pairing with the
fundamental class of the disc along any set `A` equal to its centre. This transports
`TauCeti.relativeCharge_eq_singularKronecker_singularCohomologyMap` along the equation for `A`: the
preimage of the core under a normal disc is the centre of the disc only propositionally. -/
private theorem singularKronecker_ofSubsetMap_coe {A : Set 𝔻}
    (hA : A = (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0}) (hAc : IsCompact A)
    (hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) Aᶜ
      ({0}ᶜ : Set (TopCat.of ℂ)))
    (β : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (((TopPair.ofSubset (Aᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap
          (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps) 2 β)).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex hAc)).down =
      relativeCharge β ⟨(↑), Complex.UnitDisc.continuous_coe⟩ (hA ▸ hAc) := by
  subst hA
  exact (relativeCharge_eq_singularKronecker_singularCohomologyMap _ _ _).symm

variable (a : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
  (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)

/-- **The charge of a normal disc is read on the fibre.** The charge of a class
`a ∈ H²(Y, Y ∖ f(S); ℤ)` on the normal disc at `x` is the pairing of the restriction of `a` to the
fibre pair `(ℂ, ℂ ∖ {0})` over `x` with the local orientation of `ℂ`. -/
theorem relativeCharge_normalDisc_eq_singularKronecker (h : IsFramedTube f τ) (x : S) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (h.framingPairMap x) 2 a)).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  have hA : h.normalDisc x ⁻¹' range f =
      (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0} := by
    rw [h.preimage_normalDisc_range]
    ext z
    simp
  have hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩)
      (h.normalDisc x ⁻¹' range f)ᶜ ({0}ᶜ : Set (TopCat.of ℂ)) := by
    rw [hA, ← preimage_compl, ConcreteCategory.hom_ofHom]
    exact mapsTo_preimage _ _
  -- The normal disc, as a map of pairs, is the inclusion of the unit disc into the fibre over `x`,
  -- followed by the framing.
  have hfac : TopPair.ofSubsetMap (TopCat.ofHom (h.normalDisc x))
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 (subset_refl _))) =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps ≫
        h.framingPairMap x :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun _ ↦ by
      simp [TopPair.Hom.fst_comp])
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap, hfac,
    TopPair.singularCohomologyMap_comp_apply, singularKronecker_ofSubsetMap_coe hA,
    relativeCharge_coe_eq_singularKronecker_localOrientation]

/-- **Classes on the core of a framed tube are determined by their charges.** Two classes of
`H²(Y, Y ∖ f(S); ℤ)` with the same charge on every normal disc of a framed tube around `f` with
closed core are equal. -/
theorem singularCohomology_ext_relativeCharge (h : IsFramedTube f τ) (hf : IsClosed (range f))
    {a₁ a₂ : (TopPair.ofSubset ((range f)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (ha : ∀ x, relativeCharge a₁ (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a₂ (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x)) :
    a₁ = a₂ := by
  have := h.isIso_singularCohomologyMap_prodThomPairTubeMap hf
  refine (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    h.prodThomPairTubeMap 2)).1 ?_
  -- Classes of the Thom pair in the top degree are determined on the fibres.
  refine singularCohomology_prodThomPair_ext_of_finrank_eq Complex.finrank_real_complex fun x ↦ ?_
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    h.prodThomPairFiberMap_comp_prodThomPairTubeMap]
  refine Complex.orientation.localCohomology_ext Complex.finrank_real_complex (ULift.ext ?_)
  have hx := ha x
  rwa [relativeCharge_normalDisc_eq_singularKronecker,
    relativeCharge_normalDisc_eq_singularKronecker] at hx

/-- **Charges are constant along paths in the core.** Normal discs at points `x` and `y` of `S`
joined by a path have the same charge for every class: the path moves one disc to the other
through normal discs, which meet the core only at their centres. -/
theorem relativeCharge_normalDisc_eq_of_joined (h : IsFramedTube f τ) {x y : S}
    (hxy : Joined x y) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a (h.normalDisc y) (h.isCompact_preimage_normalDisc_range y) := by
  let γ := hxy.somePath
  let F : (h.normalDisc x).Homotopy (h.normalDisc y) :=
    { toFun := fun p ↦ τ (γ p.1, (p.2 : ℂ))
      continuous_toFun := h.isOpenEmbedding.continuous.comp
        ((γ.continuous.comp continuous_fst).prodMk
          (Complex.UnitDisc.continuous_coe.comp continuous_snd))
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp }
  refine relativeCharge_eq_of_homotopy a F ?_ _ _
  -- The homotopy meets the core exactly along the centres of the discs.
  have hF : (F : unitInterval × 𝔻 → Y) ⁻¹' range f = univ ×ˢ {0} := by
    ext p
    -- The homotopy at time `t` is the normal disc at `γ t`.
    have hp : F p = h.normalDisc (γ p.1) p.2 := (h.normalDisc_apply _ _).symm
    rw [mem_preimage, hp, ← mem_preimage, h.preimage_normalDisc_range]
    simp
  rw [hF]
  exact isCompact_univ.prod isCompact_singleton

/-- **Charges are constant along a path-connected core.** When `S` is path-connected, all normal
discs of a framed tube around `f` have the same charge for every class. -/
theorem relativeCharge_normalDisc_eq [PathConnectedSpace S] (h : IsFramedTube f τ) (x y : S) :
    relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) =
      relativeCharge a (h.normalDisc y) (h.isCompact_preimage_normalDisc_range y) :=
  h.relativeCharge_normalDisc_eq_of_joined a (PathConnectedSpace.joined x y)

variable [CompactSpace S] [T2Space Y]

/-- **The Thom class of a framed tube has charge one.** Let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)`
restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Its
pull-back along the Pontryagin–Thom collapse `(Y, Y ∖ f(S)) → (ℂ⁺, ℂ⁺ ∖ 0)` of a framed tube has
charge `1` on every normal disc of the tube, since the collapse reads on the normal disc as the
inclusion of the unit disc into `ℂ`. -/
theorem relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap
    (h : IsFramedTube f τ)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : S) :
    relativeCharge (TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ)
      (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) = 1 := by
  rw [relativeCharge_normalDisc_eq_singularKronecker, ← TopPair.singularCohomologyMap_comp_apply,
    h.framingPairMap_comp_pontryaginThomCollapsePairMap, hθ,
    Orientation.kronecker_localCohomologyClass, ULift.one_down]

/-- **A class on the core of a framed tube is a multiple of its Thom class.** Let `S` be compact and
path-connected and `Y` Hausdorff, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the
generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. Every class
`a ∈ H²(Y, Y ∖ f(S); ℤ)` is its charge on any normal disc of the tube times the pull-back of `θ`
along the Pontryagin–Thom collapse of the tube. -/
theorem eq_relativeCharge_normalDisc_smul [PathConnectedSpace S] (h : IsFramedTube f τ)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : S) :
    a = relativeCharge a (h.normalDisc x) (h.isCompact_preimage_normalDisc_range x) •
      TopPair.singularCohomologyMap h.pontryaginThomCollapsePairMap 2 θ := by
  refine h.singularCohomology_ext_relativeCharge h.isClosed_range fun y ↦ ?_
  rw [relativeCharge_zsmul, h.relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap hθ,
    mul_one, h.relativeCharge_normalDisc_eq a x y]

end IsFramedTube

/-! ### Finitely many tubes -/

section Family

variable {Y : Type} [TopologicalSpace Y] {ι : Type*} {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  {f : ∀ i, S i → Y} {τ : ∀ i, S i × ℂ → Y}

/-- A normal disc of one of a family of framed tubes, the image of each tube missing the cores of
the others, meets the union of their cores exactly at its centre. -/
theorem preimage_normalDisc_iUnion_range (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j))) (i : ι) (x : S i) :
    (h i).normalDisc x ⁻¹' ⋃ j, range (f j) = {0} := by
  rw [preimage_iUnion, ← (h i).preimage_normalDisc_range x]
  refine subset_antisymm (iUnion_subset fun j ↦ ?_) (subset_iUnion_of_subset i subset_rfl)
  obtain rfl | hji := eq_or_ne j i
  · exact subset_rfl
  -- The normal disc of the tube `i` lies in its image, which misses the core of the tube `j`.
  rintro z ⟨y, hy⟩
  exact ((hd hji.symm).ne_of_mem ⟨(x, (z : ℂ)), rfl⟩ ⟨y, rfl⟩
    (((h i).normalDisc_apply x z).symm.trans hy.symm)).elim

/-- A normal disc of one of a family of framed tubes, the image of each tube missing the cores of
the others, meets the union of their cores in a compact set. -/
theorem isCompact_preimage_normalDisc_iUnion_range
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (i : ι) (x : S i) : IsCompact ((h i).normalDisc x ⁻¹' ⋃ j, range (f j)) := by
  rw [preimage_normalDisc_iUnion_range h hd]
  exact isCompact_singleton

/-- A normal disc of one of a family of framed tubes with pairwise disjoint images meets the union
of the closed tubes `τ j (S j × closedBall 0 r)` in its points of norm at most `r`. -/
theorem preimage_normalDisc_iUnion_image_closedBall (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) (r : ℝ) (i : ι) (x : S i) :
    (h i).normalDisc x ⁻¹' ⋃ j, τ j '' (Prod.snd ⁻¹' Metric.closedBall 0 r) =
      {z : 𝔻 | ‖(z : ℂ)‖ ≤ r} := by
  ext z
  simp only [mem_preimage, mem_iUnion, mem_image, IsFramedTube.normalDisc_apply, mem_ofPred_eq,
    mem_closedBall_zero_iff]
  refine ⟨fun ⟨j, p, hp, hpz⟩ ↦ ?_, fun hz ↦ ⟨i, (x, z), hz, rfl⟩⟩
  -- The point lies in the tube `j` and in the tube `i`, which are disjoint unless `j = i`.
  obtain rfl : j = i := by_contra fun hji ↦ (hd hji).ne_of_mem ⟨p, rfl⟩ ⟨_, rfl⟩ hpz
  rwa [(h j).isOpenEmbedding.injective hpz] at hp

/-- A normal disc of one of a family of framed tubes with pairwise disjoint images meets the union
of the closed tubes `τ j (S j × closedBall 0 r)` of a radius `r < 1` in a compact set. -/
theorem isCompact_preimage_normalDisc_iUnion_image_closedBall (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise (Disjoint on fun i ↦ range (τ i))) {r : ℝ} (hr : r < 1) (i : ι) (x : S i) :
    IsCompact ((h i).normalDisc x ⁻¹' ⋃ j, τ j '' (Prod.snd ⁻¹' Metric.closedBall 0 r)) := by
  rw [preimage_normalDisc_iUnion_image_closedBall h hd]
  exact _root_.Complex.UnitDisc.isCompact_setOf_norm_le hr

/-- **A class on one core has charge zero on the normal discs of the other tubes.** For a family of
framed tubes `τ i`, the image of each tube missing the cores of the others, `j ≠ i` and a class
`a ∈ H²(Y, Y ∖ f j (S j); ℤ)`, the restriction of `a` to `H²(Y, Y ∖ ⋃ k, f k (S k); ℤ)` has
charge `0` on every normal disc of `τ i`, which misses the core of `τ j`. -/
theorem relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j))) {i j : ι} (hij : i ≠ j)
    (a : (TopPair.ofSubset ((range (f j))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : S i) :
    relativeCharge (TopCat.singularCohomologyComplRestrict _ ℤ _
        (subset_iUnion (fun i ↦ range (f i)) j) 2 a)
      ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) = 0 := by
  -- The normal disc of `τ i` lies in the image of `τ i`, which misses the core of `τ j`.
  have hmiss : ∀ z, (h i).normalDisc x z ∉ range (f j) := fun z hz ↦
    (hd hij).ne_of_mem ⟨(x, (z : ℂ)), rfl⟩ hz ((h i).normalDisc_apply x z).symm
  have hcpt : IsCompact ((h i).normalDisc x ⁻¹' range (f j)) := by
    rw [eq_empty_of_forall_notMem (s := (h i).normalDisc x ⁻¹' range (f j)) hmiss]
    exact isCompact_empty
  exact (relativeCharge_singularCohomologyMap_ofSubsetMap _
    (subset_iUnion (fun k ↦ range (f k)) j) hcpt _).trans (relativeCharge_eq_zero _ hcpt hmiss)

variable [T2Space Y] [Fintype ι] [∀ i, CompactSpace (S i)] [∀ i, PathConnectedSpace (S i)]

/-- **A class on the cores of framed tubes is the sum of their Thom classes weighted by its
charges.** Let `τ i : S i × ℂ → Y` be finitely many framed tubes around compact path-connected
cores `f i (S i)` in a Hausdorff space `Y`, the image of each tube missing the cores of the others,
and let `θ` be a class of
`(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex
orientation. Every class `c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` is the sum over `i` of its charge on a
normal disc of `τ i`, at any point `x i`, times the pull-back of `θ` along the Pontryagin–Thom
collapse of `τ i`, restricted to `H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)`. -/
theorem eq_sum_relativeCharge_normalDisc_smul (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : ∀ i, S i) :
    c = ∑ i, relativeCharge c ((h i).normalDisc (x i))
        (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) •
      TopCat.singularCohomologyComplRestrict _ ℤ _ (subset_iUnion (fun i ↦ range (f i)) i) 2
        (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ) := by
  -- The cores are disjoint, since each lies in the image of its tube.
  have hdf : Pairwise (Disjoint on fun i ↦ range (f i)) := fun i j hij ↦
    (hd hij).mono_left (range_subset_iff.2 fun y ↦ mem_range.2 ⟨(y, 0), (h i).apply_zero y⟩)
  -- First `c` is a sum of classes `a i` supported on the separate cores.
  obtain ⟨a, rfl⟩ := TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint
    (fun i ↦ (h i).isClosed_range) hdf c
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- On the normal disc of the tube `i`, the sum only sees `a i`.
  have hsub (j : ι) : (h i).normalDisc (x i) ⁻¹' range (f j) ⊆ {0} := by
    rw [← preimage_normalDisc_iUnion_range h hd i (x i)]
    exact preimage_mono (subset_iUnion (fun j ↦ range (f j)) j)
  have hcpt (j : ι) : IsCompact ((h i).normalDisc (x i) ⁻¹' range (f j)) :=
    ((finite_singleton 0).subset (hsub j)).isCompact
  have hcharge : relativeCharge (∑ j, TopCat.singularCohomologyComplRestrict _ ℤ _
      (subset_iUnion (fun i ↦ range (f i)) j) 2 (a j)) ((h i).normalDisc (x i))
      (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) =
      relativeCharge (a i) ((h i).normalDisc (x i))
        ((h i).isCompact_preimage_normalDisc_range _) := by
    rw [relativeCharge_sum, Finset.sum_eq_single i]
    · exact relativeCharge_singularCohomologyMap_ofSubsetMap (a i)
        (subset_iUnion (fun j ↦ range (f j)) i) (hcpt i) _
    · exact fun j _ hji ↦
        relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne h hd hji.symm (a j) (x i)
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [hcharge, ← map_zsmul, ← (h i).eq_relativeCharge_normalDisc_smul (a i) hθ (x i)]

omit [Fintype ι] [∀ i, PathConnectedSpace (S i)] in
/-- **The Thom class of a tube has charge one on its own normal discs.** Under the hypotheses of
`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, the pull-back of `θ` along the Pontryagin–Thom
collapse of `τ i`, restricted to `H²(Y, Y ∖ ⋃ j, f j (S j); ℤ)`, has charge `1` on every normal disc
of `τ i`. -/
theorem relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (i : ι) (x : S i) :
    relativeCharge (TopCat.singularCohomologyComplRestrict _ ℤ _
        (subset_iUnion (fun i ↦ range (f i)) i) 2
        (TopPair.singularCohomologyMap (h i).pontryaginThomCollapsePairMap 2 θ))
      ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) = 1 :=
  (relativeCharge_singularCohomologyMap_ofSubsetMap _ (subset_iUnion (fun j ↦ range (f j)) i)
    ((h i).isCompact_preimage_normalDisc_range x) _).trans
    ((h i).relativeCharge_singularCohomologyMap_pontryaginThomCollapsePairMap hθ x)

omit [Fintype ι] in
/-- **Charges are constant along each core of a family of tubes.** Under the hypotheses of
`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, a class `c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` has the
same charge on all normal discs of each tube `τ i`. -/
theorem relativeCharge_normalDisc_iUnion_eq [Finite ι] (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (i : ι) (x y : S i) :
    relativeCharge c ((h i).normalDisc x) (isCompact_preimage_normalDisc_iUnion_range h hd i x) =
      relativeCharge c ((h i).normalDisc y)
        (isCompact_preimage_normalDisc_iUnion_range h hd i y) := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, hθ⟩ := exists_singularCohomologyMap_onePointThomPairIncl_eq
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ
    (Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
  obtain ⟨x₀⟩ : Nonempty (∀ j, S j) := ⟨fun j ↦ (PathConnectedSpace.nonempty (X := S j)).some⟩
  -- On each normal disc of `τ i`, the expansion of `c` in Thom classes picks out the coefficient
  -- of `τ i`, which does not depend on the disc.
  have key (z : S i) :
      relativeCharge c ((h i).normalDisc z) (isCompact_preimage_normalDisc_iUnion_range h hd i z) =
        relativeCharge c ((h i).normalDisc (x₀ i))
          (isCompact_preimage_normalDisc_iUnion_range h hd i (x₀ i)) := by
    conv_lhs => rw [eq_sum_relativeCharge_normalDisc_smul h hd hθ c x₀]
    rw [relativeCharge_sum, Finset.sum_eq_single i]
    · rw [relativeCharge_zsmul,
        relativeCharge_singularCohomologyComplRestrict_pontryaginThomCollapsePairMap_self h hd hθ,
        mul_one]
    · intro j _ hji
      rw [relativeCharge_zsmul,
        relativeCharge_singularCohomologyComplRestrict_normalDisc_of_ne h hd hji.symm, mul_zero]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  rw [key x, key y]

/-- **The absolute class of a relative class on the cores of framed tubes.** Under the hypotheses of
`TauCeti.eq_sum_relativeCharge_normalDisc_smul`, the image in `H²(Y; ℤ)` of a class
`c ∈ H²(Y, Y ∖ ⋃ i, f i (S i); ℤ)` is the sum over `i` of its charge on a normal disc of `τ i` times
the pull-back of `θ` along the Pontryagin–Thom collapse `Y → ℂ⁺` of `τ i`, the Thom class of the
tube. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul
    (h : ∀ i, IsFramedTube (f i) (τ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    (c : (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : ∀ i, S i) :
    (TopPair.ofSubset ((⋃ i, range (f i))ᶜ : Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((h i).normalDisc (x i))
          (isCompact_preimage_normalDisc_iUnion_range h hd i (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  conv_lhs => rw [eq_sum_relativeCharge_normalDisc_smul h hd hθ c x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
    (h i).singularCohomologyπ_singularCohomologyMap_pontryaginThomCollapsePairMap]

/-- **The absolute class of a relative class on closed tubes.** Let `τ i : S i × ℂ → Y` be finitely
many framed tubes around compact path-connected cores in a Hausdorff space, with pairwise disjoint
images, let `0 ≤ r < 1`, and let `θ` be a class of `(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. The image in `H²(Y; ℤ)` of a class
`c ∈ H²(Y, Y ∖ N; ℤ)`, for the union `N = ⋃ i, τ i (S i × closedBall 0 r)` of the closed tubes of
radius `r`, is the sum over `i` of its charge on a normal disc of `τ i` times the pull-back of `θ`
along the Pontryagin–Thom collapse `Y → ℂ⁺` of `τ i`. -/
theorem singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul_of_closedBall
    (h : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex)
    (c : (TopPair.ofSubset ((⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 r))ᶜ :
      Set (TopCat.of Y))).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) (x : ∀ i, S i) :
    (TopPair.ofSubset ((⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 r))ᶜ :
        Set (TopCat.of Y))).singularCohomologyπ _ ℤ _ 2 c =
      ∑ i, relativeCharge c ((h i).normalDisc (x i))
          (isCompact_preimage_normalDisc_iUnion_image_closedBall h hd hr₁ i (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (h i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  -- Each tube lies in its own image, so disjoint tubes miss the cores of the others.
  have hd' : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)) := fun _ j hij ↦
    (hd hij).mono_right (h j).range_subset_range
  -- The class `c` is the restriction of a class `a` supported on the cores.
  have := isIso_singularCohomologyComplRestrict_iUnion (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) h hd ((convex_closedBall 0 r).starConvex
      (Metric.mem_closedBall_self hr)) (Metric.mem_closedBall_self hr) (isCompact_closedBall 0 r) 2
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (TopCat.singularCohomologyComplRestrict (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of Y)
      (iUnion_mono fun i ↦ (h i).range_subset_image_preimage_snd
        (Metric.mem_closedBall_self hr)) 2)).2 c
  rw [TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply,
    singularCohomologyπ_eq_sum_relativeCharge_normalDisc_smul h hd' hθ a x]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • _)
    (relativeCharge_singularCohomologyMap_ofSubsetMap a
      (iUnion_mono fun i ↦ (h i).range_subset_image_preimage_snd (Metric.mem_closedBall_self hr))
      (isCompact_preimage_normalDisc_iUnion_range h hd' i (x i)) _).symm

end Family

end TauCeti
