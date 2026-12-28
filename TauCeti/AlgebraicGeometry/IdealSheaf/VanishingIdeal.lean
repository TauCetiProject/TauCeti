/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.Topology.Sober

/-!
# The reduced induced closed subscheme

For a closed subset `Z` of a scheme `X`, Mathlib's vanishing ideal sheaf
`Scheme.IdealSheafData.vanishingIdeal Z` cuts out the reduced induced closed subscheme structure
on `Z`. On an affine open `U` its ideal is the vanishing ideal of a set of primes of `Γ(X, U)`,
hence radical, so this closed subscheme is reduced. When `Z` is irreducible it is therefore an
integral scheme, and its generic point is the generic point of `Z`. In particular, the closure of
a point `η`, with its reduced induced structure, is an integral scheme whose generic point maps
to `η`.

These facts let a prime divisor `closure {η}` be used as an integral curve on a surface, for
instance an irreducible component of the special fibre of a regular model of a curve over a
discrete valuation ring.

## Main results

* `TopologicalSpace.Closeds.vanishingIdeal_closure_compl_inf_vanishingIdeal_eq_bot`: on a reduced
  scheme, the vanishing ideals of `Z` and of the closure of its complement intersect in zero.
* `Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal`: the reduced induced closed
  subscheme is reduced.
* `Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal`: on an irreducible closed subset it
  is integral.
* `Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton`: the generic
  point of the reduced closure of `η` maps to `η`.
* `Scheme.IdealSheafData.germToFunctionField_vanishingIdeal_closure_singleton_eq_zero_iff`:
  a global function restricts to zero on the reduced closure of `v` exactly when it vanishes at `v`.
* `Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_closure_singleton_iff`: the reduced
  closure of `ξ` consists of the specializations of `ξ`.
* `Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff`: the reduced closed
  complement of an open `V` consists of the points outside `V`.
* `Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff`: the reduced
  closed complement of the range of an open immersion consists of the points outside that range.
* `Scheme.Hom.sdiffι`: for a morphism `f : Z ⟶ X` and an open `W` of `X`, the reduced closed
  subscheme of `Z` on the complement of `f ⁻¹ᵁ W`, mapped to `X` by `f`; its image is
  `Set.range f \ W` (`Scheme.Hom.range_sdiffι`), and it is an immersion when `f` is.
* `Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset`: a morphism from a reduced scheme
  with image in `Z` kills the vanishing ideal of `Z`, so it factors through the reduced induced
  closed subscheme.
* `Scheme.IdealSheafData.vanishingIdeal_le_map_vanishingIdeal`: a morphism mapping `Z` into a
  closed subset `W` restricts to a morphism of the reduced induced closed subschemes.
* `Scheme.IdealSheafData.isDominant_subschemeMap_vanishingIdeal_closure_singleton`: the induced
  morphism from the reduced closure of `x` to that of `f x` is dominant.
* `Scheme.Hom.closureMap`: the morphism from the reduced closure of `x` to that of `f x` induced
  by `f`. It is compatible with the inclusions (`Scheme.Hom.closureMap_subschemeι`) and dominant.
* `Scheme.Hom.isDominant_subschemeι_vanishingIdeal_closure_singleton_comp`: for a generalizing
  morphism to an irreducible scheme, for instance a flat one, the reduced closure of a generic point
  of the source maps dominantly to the target.
* `Scheme.Hom.ker_eq_vanishingIdeal_closure_range`: the kernel of a morphism from a reduced
  scheme is the vanishing ideal of the closure of its image, so its scheme-theoretic image is the
  reduced induced closed subscheme on that closure.
* `Scheme.IdealSheafData.existsUnique_comp_subschemeι_vanishingIdeal_iff`: universal property of
  the reduced induced closed subscheme on `Z` for morphisms from reduced schemes.
* `Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal`: a reduced closed subscheme
  with image `Z` is isomorphic to the reduced induced closed subscheme on `Z`.
* `Scheme.IdealSheafData.comap_vanishingIdeal_of_isOpenImmersion`,
  `Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range`, and
  `Scheme.IdealSheafData.comap_vanishingIdeal_closure_singleton_apply`: pullback of vanishing
  ideals along an open immersion.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Example II.3.2.6: the reduced
  induced closed subscheme structure.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The support of the vanishing ideal of a closed subset is that closed subset. -/
@[simp]
theorem support_vanishingIdeal (Z : Closeds X) : (vanishingIdeal Z).support = Z :=
  SetLike.coe_injective (coe_support_vanishingIdeal Z)

/-- Two closed subsets with the same vanishing ideal are equal. -/
@[simp]
theorem vanishingIdeal_inj {Z₁ Z₂ : Closeds X} :
    vanishingIdeal Z₁ = vanishingIdeal Z₂ ↔ Z₁ = Z₂ :=
  ⟨fun h ↦ by simpa only [support_vanishingIdeal] using congrArg support h, congrArg _⟩

/-- Two points whose closures have the same vanishing ideal are equal. -/
theorem vanishingIdeal_closure_singleton_inj {p q : X} :
    vanishingIdeal ⟨closure {p}, isClosed_closure⟩ =
      vanishingIdeal ⟨closure {q}, isClosed_closure⟩ ↔ p = q := by
  rw [vanishingIdeal_inj, Closeds.ext_iff, Closeds.coe_mk, Closeds.coe_mk]
  exact inseparable_iff_closure_eq.symm.trans inseparable_iff_eq

/-- The ideal sheaves of a closed subset `Z` and of the closure of the complement of `Z` intersect
in the nilradical of the scheme. -/
@[simp low]
theorem
    _root_.TopologicalSpace.Closeds.vanishingIdeal_closure_compl_inf_vanishingIdeal_eq_nilradical
    (Z : Closeds X) :
    vanishingIdeal (Closeds.closure (Z : Set X)ᶜ) ⊓ vanishingIdeal Z = X.nilradical := by
  have htop : Closeds.closure (Z : Set X)ᶜ ⊔ Z = ⊤ := by
    rw [← Closeds.coe_eq_univ, Closeds.coe_sup, Set.union_comm, ← Set.compl_subset_iff_union,
      Closeds.coe_closure]
    exact subset_closure
  rw [← vanishingIdeal_sup, htop, vanishingIdeal_top]

/-- A reduced scheme is the union of a closed subset `Z` and the closure of the complement of `Z`,
as a scheme: the intersection of their ideal sheaves is zero. -/
@[simp]
theorem _root_.TopologicalSpace.Closeds.vanishingIdeal_closure_compl_inf_vanishingIdeal_eq_bot
    [IsReduced X] (Z : Closeds X) :
    vanishingIdeal (Closeds.closure (Z : Set X)ᶜ) ⊓ vanishingIdeal Z = ⊥ := by
  rw [Z.vanishingIdeal_closure_compl_inf_vanishingIdeal_eq_nilradical, nilradical_eq_bot]

/-- The vanishing ideal of the closed complement of an open has that open as its support
complement. -/
@[simp↓]
theorem support_compl_vanishingIdeal_compl (V : X.Opens) :
    (vanishingIdeal V.compl).support.compl = V := by
  rw [support_vanishingIdeal, Opens.compl_compl]

/-- If the local ring at a point has positive Krull dimension, the vanishing ideal of its closure
has proper support. -/
theorem support_vanishingIdeal_closure_singleton_ne_top {p : X}
    (hdim : 0 < ringKrullDim (X.presheaf.stalk p)) :
    (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).support ≠ ⊤ := by
  intro h
  have hp : IsMax p := by
    intro q _
    rw [Scheme.le_iff_specializes]
    apply specializes_iff_mem_closure.mpr
    rw [← Closeds.coe_mk (closure {p}) isClosed_closure, ← coe_support_vanishingIdeal, h]
    exact Set.mem_univ q
  rw [ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hp] at hdim
  exact (lt_irrefl 0) hdim

/-- The reduced induced closed subscheme structure on a closed subset is reduced. -/
instance isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme := by
  have (U : X.affineOpens) : IsReduced ((vanishingIdeal Z).subschemeCover.openCover.X U) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        rw [vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _)
    exact inferInstanceAs (IsReduced (Spec (.of (Γ(X, U) ⧸ (vanishingIdeal Z).ideal U))))
  -- The cover is indexed by the affine opens of `X`, with charts `Spec (Γ(X, U) ⧸ I(U))`; the
  -- instance argument is passed explicitly because its index type is not unfolded by search.
  exact @IsReduced.of_openCover _ (vanishingIdeal Z).subschemeCover.openCover this

/-- The reduced induced closed subscheme on an irreducible closed subset is irreducible. -/
theorem irreducibleSpace_subscheme_vanishingIdeal {Z : Closeds X}
    (hZ : IsIrreducible (Z : Set X)) : IrreducibleSpace (vanishingIdeal Z).subscheme :=
  -- The points of `I.subscheme` are those of the support of `I` (`subschemeι_apply`), here `Z`.
  Subtype.irreducibleSpace hZ

/-- The reduced induced closed subscheme on an irreducible closed subset is integral. -/
theorem isIntegral_subscheme_vanishingIdeal {Z : Closeds X} (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (vanishingIdeal Z).subscheme :=
  have := irreducibleSpace_subscheme_vanishingIdeal hZ
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The closure of a point, with its reduced induced closed subscheme structure, is integral. -/
instance isIntegral_subscheme_vanishingIdeal_closure_singleton (η : X) :
    IsIntegral (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme :=
  isIntegral_subscheme_vanishingIdeal isIrreducible_singleton.closure

/-- The generic point of the closure of a point `η`, with its reduced induced closed subscheme
structure, maps to `η`. -/
@[simp]
theorem subschemeι_genericPoint_vanishingIdeal_closure_singleton (η : X) :
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι
      (genericPoint (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme) = η := by
  have h := (genericPoint_spec (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subscheme).image
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).subschemeι.continuous
  rw [Set.image_univ, range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk,
    closure_closure] at h
  exact h.eq isGenericPoint_closure

/-- The restriction of a global function `f` to the reduced closure of `v` is zero exactly when `f`
vanishes at `v`. -/
theorem germToFunctionField_vanishingIdeal_closure_singleton_eq_zero_iff {f : Γ(X, ⊤)} {v : X} :
    Scheme.germToFunctionField _ ⊤
      ((vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι.appTop f) = 0 ↔
        v ∉ X.basicOpen f := by
  let W := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subscheme
  let i : W ⟶ X := (vanishingIdeal ⟨closure {v}, isClosed_closure⟩).subschemeι
  have h : genericPoint W ∈ W.basicOpen (i.appTop f) ↔ i (genericPoint W) ∈ X.basicOpen f := by
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage]
  rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton, W.mem_basicOpen_top] at h
  exact (isUnit_iff_ne_zero.symm.trans h).not_right

/-- A point `x` of `X` lies in the reduced closure of a point `ξ` if and only if `ξ ⤳ x`. -/
theorem mem_range_subschemeι_vanishingIdeal_closure_singleton_iff (ξ x : X) :
    x ∈ Set.range (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ↔ ξ ⤳ x := by
  rw [range_subschemeι, coe_support_vanishingIdeal, Closeds.coe_mk, specializes_iff_mem_closure]

/-- A point of `X` lies in the reduced closed complement of an open `V` if and only if it lies
outside `V`. -/
theorem mem_range_subschemeι_vanishingIdeal_compl_iff (V : X.Opens) (x : X) :
    x ∈ Set.range (vanishingIdeal V.compl).subschemeι ↔ x ∉ V := by
  rw [range_subschemeι, coe_support_vanishingIdeal]
  simp

/-- A point of `X` lies in the reduced closed complement of the range of an open immersion `j` if
and only if it lies outside the range of `j`. -/
theorem mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff {Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (x : X) :
    x ∈ Set.range (vanishingIdeal j.opensRange.compl).subschemeι ↔ x ∉ Set.range j := by
  rw [mem_range_subschemeι_vanishingIdeal_compl_iff, Scheme.Hom.mem_opensRange, Set.mem_range]

/-- A morphism `f` from a reduced scheme whose image lies in a closed subset `Z` kills the
vanishing ideal of `Z`, so it factors through the reduced induced closed subscheme on `Z`
(`IsClosedImmersion.lift` along `subschemeι`): a section vanishing on `Z` pulls back to a section
with empty nonvanishing locus, which is zero on a reduced scheme. -/
theorem vanishingIdeal_le_ker_of_range_subset {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X)
    {Z : Closeds X} (h : Set.range f ⊆ Z) : vanishingIdeal Z ≤ f.ker := by
  refine le_ofIdeals_iff.mpr fun U s hs ↦ RingHom.mem_ker.mpr (eq_zero_of_basicOpen_eq_bot _ ?_)
  rw [← Scheme.preimage_basicOpen, eq_bot_iff]
  rintro y hy
  have hZ : f y ∈ X.zeroLocus (U := U.val) ((vanishingIdeal Z).ideal U) :=
    (mem_support_iff_of_mem (X.basicOpen_le s hy)).mp <| by
      rw [← SetLike.mem_coe, coe_support_vanishingIdeal]
      exact h ⟨y, rfl⟩
  exact (X.mem_zeroLocus_iff _ _).mp hZ s hs hy

/-- A morphism from a reduced scheme kills the radical of an ideal sheaf exactly when
it kills the ideal sheaf itself. -/
theorem radical_le_ker_iff {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X) (I : X.IdealSheafData) :
    I.radical ≤ f.ker ↔ I ≤ f.ker := by
  rw [Scheme.Hom.ker, le_ofIdeals_iff, le_ofIdeals_iff]
  exact forall_congr' fun U ↦ (Ideal.isRadical_bot.comap (f.app U).hom).radical_le_iff

/-- If a morphism `f : Y ⟶ X` maps a closed subset `Z` of `Y` into a closed subset `W` of `X`,
then the vanishing ideal of `W` is contained in the pushforward along `f` of the vanishing ideal of
`Z`, so `f` restricts to a morphism `subschemeMap` of the reduced induced closed subschemes. -/
theorem vanishingIdeal_le_map_vanishingIdeal {Y : Scheme.{u}} (f : Y ⟶ X) {Z : Closeds Y}
    {W : Closeds X} (h : Set.MapsTo f Z W) : vanishingIdeal W ≤ (vanishingIdeal Z).map f := by
  rw [map_vanishingIdeal]
  exact vanishingIdeal_antimono (Closeds.closure_le.mpr h.image_subset)

/-- If a morphism `f : Y ⟶ X` maps a point `x` to `y`, the morphism `subschemeMap` it induces from
the reduced closure of `x` to the reduced closure of `y` is dominant. -/
theorem isDominant_subschemeMap_vanishingIdeal_closure_singleton {Y : Scheme.{u}} (f : Y ⟶ X)
    {x : Y} {y : X} (hxy : f x = y)
    (hle : vanishingIdeal ⟨closure {y}, isClosed_closure⟩ ≤
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).map f) :
    IsDominant (subschemeMap _ _ f hle) := by
  refine isDominant_iff_genericPoint_eq.mpr <|
    (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).subschemeι.isClosedEmbedding.injective ?_
  rw [← Scheme.Hom.comp_apply, subschemeMap_subschemeι, Scheme.Hom.comp_apply,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton, hxy]

/-- The kernel of a morphism from a reduced scheme is the vanishing ideal of the closure of its
topological image, so its scheme-theoretic image is the reduced induced closed subscheme on that
closure. No quasi-compactness is needed. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range {Y : Scheme.{u}}
    [IsReduced Y] (f : Y ⟶ X) : f.ker = vanishingIdeal (.closure (Set.range f)) :=
  -- The kernel is the image of the zero ideal sheaf, which on a reduced scheme is the vanishing
  -- ideal of the whole space; images of vanishing ideals are computed by `map_vanishingIdeal`.
  calc f.ker = (⊥ : Y.IdealSheafData).map f := (map_bot f).symm
    _ = (vanishingIdeal ⊤).map f := by rw [vanishingIdeal_top, Y.nilradical_eq_bot]
    _ = vanishingIdeal (.closure (f '' (⊤ : Closeds Y))) := map_vanishingIdeal f ⊤
    _ = vanishingIdeal (.closure (Set.range f)) := by rw [Closeds.coe_top, Set.image_univ]

/-- A morphism `f : Y ⟶ X` from a reduced scheme factors uniquely through the reduced induced
closed subscheme `(vanishingIdeal Z).subschemeι` on a closed subset `Z` if and only if its
set-theoretic image lies in `Z`. -/
theorem existsUnique_comp_subschemeι_vanishingIdeal_iff {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ X) (Z : Closeds X) :
    (∃! g : Y ⟶ (vanishingIdeal Z).subscheme, g ≫ (vanishingIdeal Z).subschemeι = f) ↔
      Set.range f ⊆ Z := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, hg, -⟩ _ ⟨y, rfl⟩
    have hmem : (vanishingIdeal Z).subschemeι (g y) ∈ Set.range (vanishingIdeal Z).subschemeι :=
      ⟨g y, rfl⟩
    rw [← hg, Scheme.Hom.comp_apply]
    rwa [range_subschemeι, coe_support_vanishingIdeal] at hmem
  · refine ⟨IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
      (by simpa using vanishingIdeal_le_ker_of_range_subset f hf),
      IsClosedImmersion.lift_fac _ _ _, fun g hg ↦ ?_⟩
    rw [← cancel_mono (vanishingIdeal Z).subschemeι, hg, IsClosedImmersion.lift_fac]

/-- A closed immersion from a reduced scheme with image `Z` identifies its source with the
reduced induced closed subscheme on `Z`. The canonical lift commutes with the inclusions by
`IsClosedImmersion.lift_fac`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal
    {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ X)
    [IsClosedImmersion f] {Z : Closeds X} (h : Set.range f = Z) :
    IsIso (IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
      (by simpa using vanishingIdeal_le_ker_of_range_subset f h.le)) := by
  let e := IsClosedImmersion.lift (vanishingIdeal Z).subschemeι f
    (by simpa using vanishingIdeal_le_ker_of_range_subset f h.le)
  have he : e ≫ (vanishingIdeal Z).subschemeι = f := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (e ≫ (vanishingIdeal Z).subschemeι) := by
    rw [he]
    infer_instance
  have := IsClosedImmersion.of_comp_isClosedImmersion e (vanishingIdeal Z).subschemeι
  have : Surjective e := by
    constructor
    intro y
    obtain ⟨z, hz⟩ := h.ge y.property
    refine ⟨z, (vanishingIdeal Z).subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, he, subschemeι_apply, hz]
  exact isIso_of_isClosedImmersion_of_surjective e

/-- The reduction `X.nilradical.subscheme` of a scheme is reduced. -/
instance _root_.AlgebraicGeometry.Scheme.isReduced_subscheme_nilradical (X : Scheme.{u}) :
    IsReduced X.nilradical.subscheme := by
  rw [← vanishingIdeal_top]
  infer_instance

/-- A morphism from a reduced scheme kills the nilradical of its target, so it factors
through the reduction `X.nilradical.subscheme` (`IsClosedImmersion.lift` along `subschemeι`). -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nilradical_le_ker {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ X) : X.nilradical ≤ f.ker := by
  rw [← vanishingIdeal_top]
  exact vanishingIdeal_le_ker_of_range_subset f (by simp)

/-- Over an affine open `i : Spec A ⟶ X`, a lift `j` of `Spec (A ⧸ nilradical A) ⟶ Spec A ⟶ X`
to the reduction `X.nilradical.subscheme` is an open immersion: it identifies
`Spec (A ⧸ nilradical A)` with the pullback of `i` along `X.nilradical.subschemeι`. -/
theorem _root_.AlgebraicGeometry.Scheme.isOpenImmersion_of_comp_nilradical_subschemeι
    {A : CommRingCat.{u}} (i : Spec A ⟶ X) [IsOpenImmersion i]
    (j : Spec (.of (A ⧸ _root_.nilradical A)) ⟶ X.nilradical.subscheme)
    (hj : j ≫ X.nilradical.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical A))) ≫ i) :
    IsOpenImmersion j := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (_root_.nilradical A)))
  -- `j` is the composite of the comparison map `l` into the pullback with its second projection.
  let l := Limits.pullback.lift q j hj.symm
  have hl : l ≫ Limits.pullback.fst i X.nilradical.subschemeι = q :=
    Limits.pullback.lift_fst _ _ _
  have : IsClosedImmersion (l ≫ Limits.pullback.fst i X.nilradical.subschemeι) := by
    rw [hl]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have := IsClosedImmersion.of_comp_isClosedImmersion l
    (Limits.pullback.fst i X.nilradical.subschemeι)
  have : Surjective l := by
    -- Every prime of `A` contains the nilradical, so `q` is surjective.
    have hq : Function.Surjective q := by
      rw [funext (Spec.map_apply _)]
      exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨y, hy⟩ := hq (Limits.pullback.fst i X.nilradical.subschemeι p)
    refine ⟨y, (Limits.pullback.fst i X.nilradical.subschemeι).isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hl, hy]
  -- The pullback is reduced, being open in the reduction, so the surjective closed immersion `l`
  -- is an isomorphism.
  have : IsReduced (Limits.pullback i X.nilradical.subschemeι) :=
    isReduced_of_isOpenImmersion (Limits.pullback.snd i X.nilradical.subschemeι)
  have := isIso_of_isClosedImmersion_of_surjective l
  rw [← Limits.pullback.lift_snd q j hj.symm]
  infer_instance

/-- Along an open immersion `j : U ⟶ X`, `(vanishingIdeal Z).comap j` is
`vanishingIdeal (j ⁻¹' Z)`. -/
theorem comap_vanishingIdeal_of_isOpenImmersion {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (Z : Closeds X) :
    (vanishingIdeal Z).comap j = vanishingIdeal ⟨j ⁻¹' Z, Z.isClosed'.preimage j.continuous⟩ := by
  have hrad : ((vanishingIdeal Z).comap j).radical = (vanishingIdeal Z).comap j :=
    IdealSheafData.ext (funext fun W ↦ by
      rw [radical_ideal, ideal_comap_of_isOpenImmersion]
      exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical)
  rw [← hrad, ← vanishingIdeal_support]
  congr 1; ext u; simp [support_comap]

/-- If `η ∉ Set.range j` for an open immersion `j : U ⟶ X`, then `vanishingIdeal (closure {η})`
pulls back to `⊤` on `U`. -/
theorem comap_vanishingIdeal_closure_singleton_eq_top_of_notMem_range {U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] {η : X} (hη : η ∉ Set.range j) :
    (vanishingIdeal ⟨closure {η}, isClosed_closure⟩).comap j = ⊤ := by
  rw [comap_vanishingIdeal_of_isOpenImmersion, ← vanishingIdeal_bot]
  congr 1; ext u
  simp only [Closeds.coe_mk, Closeds.coe_bot, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact fun hmem ↦
    hη ((specializes_iff_mem_closure.mpr hmem).mem_open j.isOpenEmbedding.isOpen_range ⟨u, rfl⟩)

/-- Along an open immersion `j : U ⟶ X`, `vanishingIdeal (closure {j u})` pulls back to
`vanishingIdeal (closure {u})`. -/
@[simp] theorem comap_vanishingIdeal_closure_singleton_apply {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (u : U) :
    (vanishingIdeal ⟨closure {j u}, isClosed_closure⟩).comap j =
      vanishingIdeal ⟨closure {u}, isClosed_closure⟩ := by
  rw [comap_vanishingIdeal_of_isOpenImmersion]
  congr 1; ext v
  simp only [Closeds.coe_mk, Set.mem_preimage]
  rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
    Set.mem_preimage]

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData in
/-- For a generalizing morphism `f : X ⟶ W` to an irreducible scheme, for instance a flat one, the
reduced closure of the generic point `ξ` of an irreducible component of `X` maps dominantly to
`W`. -/
theorem isDominant_subschemeι_vanishingIdeal_closure_singleton_comp {X W : Scheme.{u}}
    [IrreducibleSpace W] (f : X ⟶ W) (hf : GeneralizingMap f) {ξ : X}
    (hξ : ξ ∈ genericPoints X) :
    IsDominant ((vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subschemeι ≫ f) := by
  rw [isDominant_iff_genericPoint_eq, Scheme.Hom.comp_apply,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton,
    hf.apply_eq_genericPoint_of_mem_genericPoints f.continuous hξ]

/-! ### The induced morphism on reduced closures of points -/

section closureMap

open IdealSheafData

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- The morphism from the reduced closure of `x` to the reduced closure of `f x` induced by `f`. -/
noncomputable def closureMap :
    (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme ⟶
      (vanishingIdeal ⟨closure {f x}, isClosed_closure⟩).subscheme :=
  subschemeMap _ _ f <| vanishingIdeal_le_map_vanishingIdeal f <|
    (Set.mapsTo_singleton.mpr (Set.mem_singleton (f x))).closure f.continuous

/-- The morphism induced by `f` on the reduced closures of `x` and `f x` is compatible with their
inclusions. -/
@[reassoc (attr := simp)]
lemma closureMap_subschemeι :
    f.closureMap x ≫ (vanishingIdeal ⟨closure {f x}, isClosed_closure⟩).subschemeι =
      (vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ≫ f :=
  subschemeMap_subschemeι _ _ _ _

/-- The morphism induced by `f` on the reduced closures of `x` and `f x` is dominant. -/
instance isDominant_closureMap : IsDominant (f.closureMap x) :=
  isDominant_subschemeMap_vanishingIdeal_closure_singleton f rfl _

end closureMap

/-! ### Reduced closed complements of opens -/

variable {X Z : Scheme.{u}} (f : Z ⟶ X) (W : X.Opens)

/-- For a morphism `f : Z ⟶ X` and an open `W` of `X`, the reduced closed subscheme of `Z` on the
complement of `f ⁻¹ᵁ W`, mapped to `X` by `f`. Its image is `Set.range f \ W` (`range_sdiffι`),
and it is an immersion when `f` is. -/
noncomputable def sdiffι : (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subscheme ⟶ X :=
  (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subschemeι ≫ f

/-- `f.sdiffι W` is the inclusion of the reduced closed subscheme on the complement of `f ⁻¹ᵁ W`
followed by `f`. -/
@[reassoc]
lemma subschemeι_comp_eq_sdiffι :
    (IdealSheafData.vanishingIdeal (f ⁻¹ᵁ W).compl).subschemeι ≫ f = f.sdiffι W :=
  (rfl)

instance isImmersion_sdiffι [IsImmersion f] : IsImmersion (f.sdiffι W) := by
  rw [← subschemeι_comp_eq_sdiffι]
  infer_instance

@[simp]
lemma range_sdiffι : Set.range (f.sdiffι W) = Set.range f \ W := by
  simp [← subschemeι_comp_eq_sdiffι, Set.range_comp, Set.image_compl_preimage]

end AlgebraicGeometry.Scheme.Hom
