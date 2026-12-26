/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.Limits.Affine.OpensDiagram
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit
import TauCeti.AlgebraicGeometry.Limits.SpreadingOut
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.AlgebraicGeometry.RelativeSpec.Approximation
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Line bundles over a limit of schemes

Let `F : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `i` be a stage with `F i` quasi-compact. Two morphisms `a b : M ⟶ N` of line bundles on
`F i` whose pullbacks to the limit agree already have equal pullbacks to some later stage
`j ⟶ i`. The same holds simultaneously for any finite family of such equalities, at one common
stage. Equality need not hold at the stage `i` itself: on `Spec k[ε]/(ε²)`, multiplication by
`1 + ε` and by `1` on the trivial bundle differ, yet both pull back to the identity along
`Spec k ⟶ Spec k[ε]/(ε²)`.

This is the uniqueness half of the finite-stage description of line bundles on a limit
(Stacks, Lemma 32.10.2, 01ZR): it lets a construction on the limit that is descended to a
stage be compared with any other descended construction after passing to a common refinement.
Conversely, every morphism between the pullbacks to the limit of two line bundles on a stage
of a cofiltered limit of quasi-compact quasi-separated schemes with affine transitions descends
to a refinement; this is the existence half (Stacks, Lemma 32.10.2, 01ZR, part (2)), and it
applies to arbitrary module maps, not only isomorphisms.

When all members are quasi-compact and quasi-separated, every line bundle on the limit is
isomorphic to the pullback of a line bundle on some member (Stacks, Lemma 32.10.2, 01ZR,
part (1)). So line bundles, their morphisms and finitely many equalities between them can all be
read at a finite stage. For instance, a line bundle on `X ×_A B` for an `A`-algebra
`B = colim Bᵢ` of finite type `A`-algebras `Bᵢ` and a qcqs `A`-scheme `X` is the pullback of a line
bundle on some `X ×_A Bᵢ`, whose base is noetherian when `A` is.

The proof of the equality statements reduces to functions. Each point of `F i` has an affine open
neighbourhood `U` on which both `M` and `N` are trivial, and the trivializations identify `a` and
`b` over `U` with multiplication by functions on `U`; pulling back along any morphism pulls back
these functions. Mathlib's `AlgebraicGeometry.exists_app_map_eq_map_of_isLimit` makes functions on
the quasi-compact `U` that agree on the limit agree at some stage, and finitely many such `U` cover
`F i`.

The existence of a line bundle at a finite stage also reduces to functions. A line bundle `L` on
the limit is trivial on the preimages of the members of a finite affine open cover `V` of some
stage (`CategoryTheory.Limits.IsLimit.exists_isOpenCover_trivialization_of_invertibleSheaf`),
because the preimages of affine opens of the stages form a basis of the limit. The transition
functions of `L` on the preimages of the intersections `V a ⊓ V b` form a unit cocycle
(`TauCeti.AlgebraicGeometry.UnitCocycle.ofIso`). They come from functions on a later stage, and
at a further stage they still satisfy the cocycle identities, so they glue to a line bundle there
(`TauCeti.AlgebraicGeometry.UnitCocycle.exists_isInvertible_iso_twist`). Its pullback to the limit
and `L` have the same transition functions, so they are isomorphic by descent of morphisms of
quasi-coherent modules along the open cover.

Ampleness also descends to a finite stage when all members are quasi-compact and
quasi-separated (Stacks, Lemma 32.4.15, 09MT). If the pullback of a class `a` on `F i` to the limit
is ample, the limit is covered by finitely many affine nonvanishing loci of sections of line
bundles of classes `(a|_lim)ⁿ`. Each such line bundle is the pullback of a representative of `aⁿ`
on `F i`, and each section comes from a section at some stage (Stacks, Lemma 32.4.7, 01Z0),
by the result for quasi-coherent modules
(`AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_π_eq_of_isLimit`), applied to the
stages over `F i`.
Its nonvanishing locus at that stage is quasi-compact and has affine preimage in the limit, so it
is affine at a later stage (Mathlib's `AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit`), and
the finitely many loci cover a still later stage (`AlgebraicGeometry.exists_map_eq_top`). The same
argument, without the affineness, shows that global generation of a class on a quasi-compact
quasi-separated stage descends from the limit to a finite stage.

Triviality, and hence equality, of line-bundle classes descends in the same way: a nowhere
vanishing section of the pullback to the limit comes from a section at some stage, whose
nonvanishing locus contains the image of the limit and so, by `AlgebraicGeometry.exists_map_eq_top`,
the image of a later stage.

Presenting the local scheme `Spec 𝒪_{S,s}` as the limit of the principal open neighbourhoods of
`s` in an affine open (`AlgebraicGeometry.IsAffineOpen.specStalkConeIsLimit`, also used for the
spreading out of properness in
`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_isProper_morphismRestrict`) shows that for a
quasi-compact quasi-separated `f : X ⟶ S`, two line-bundle classes on `X` which agree on
`X ×_S Spec 𝒪_{S,s}` agree on `f⁻¹ U` for an affine open neighbourhood `U` of `s`
(`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_of_pullback_fst_fromSpecStalk`; Stacks,
Lemma 32.10.2, 01ZR, and Lemma 32.20.3, 0BQ5, for the limit presentation). So the points at which
two classes agree over the local scheme form an open subset of `S`. In the proof of the theorem of
the cube (Stacks, 0BF4), this is the final step in showing that the locus where a line bundle on a
family is trivial on the fibres is open. It applies only once a separate argument has shown that
the line bundle is trivial over the local scheme `Spec 𝒪_{S,s}` itself: triviality over the
Artinian quotients of `𝒪_{S,s}` or over its completion does not by itself give this.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_pullback_map_eq_of_isLimit`: morphisms of
  line bundles with equal pullbacks to the limit have equal pullbacks to some stage;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_forall_pullback_map_eq_of_isLimit`: the same
  for a finite family of pairs of morphisms, at one common stage.
* `CategoryTheory.Limits.IsLimit.exists_pullback_map_eq_of_invertibleSheaf`: every morphism
  between pullbacks to the limit of line bundles on a stage comes from some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isOpenCover_trivialization_of_invertibleSheaf`: a line
  bundle on the limit is trivial on the preimages of a finite affine open cover of some stage.
* `CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_invertibleSheaf`: every line bundle on
  the limit is the pullback of a line bundle on some stage.
* `CategoryTheory.Limits.IsLimit.exists_pullbackSections_eq_of_invertibleSheaf`: every global
  section of the pullback to the limit of a line bundle on a stage comes from some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isAmple_pullback`: a line-bundle class on a stage whose
  pullback to the limit is ample is ample at some later stage.
* `CategoryTheory.Limits.IsLimit.exists_isGloballyGenerated_pullback`: the same for global
  generation.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_one` and
  `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_pullback`: a line-bundle
  class on a stage that is trivial on the limit is trivial at some later stage, and two classes
  that agree on the limit agree at some later stage.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq`: given one quasi-compact
  quasi-separated stage `i₀`, every line-bundle class on the limit comes from a stage.
* `CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_pullback_of_limit_eq`: given
  one quasi-compact quasi-separated stage `i₀`, classes on two stages that agree on the limit
  agree at a common refinement.
* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_lineBundleClass_pullback_ι_eq`: classes on
  `X` that agree over `Spec 𝒪_{S,s}` agree over an affine open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_isAmple_pullback_ι`: a class on `X` that is
  ample over `Spec 𝒪_{S,s}` is ample over an affine open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq`: the
  points of `S` over whose local scheme two classes on `X` agree form an open set.

## References

* The Stacks Project, Lemma 32.4.7 (01Z0).
* The Stacks Project, Lemma 32.10.2 (01ZR).
* The Stacks Project, Lemma 32.4.15 (09MT).
* The Stacks Project, Lemma 32.20.3 (0BQ5).
* The Stacks Project, Tag 0BF4 (theorem of the cube), for the application to fibrewise triviality.
* A. Grothendieck, *EGA IV₃*, §8.5.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- Forgetting the structure maps of a slice diagram preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_forget_map {I : Type*} [Category I] {S : Scheme.{u}}
    (D : I ⥤ Over S) {i j : I} (g : i ⟶ j) [IsAffineHom (D.map g).left] :
    IsAffineHom ((D ⋙ Over.forget S).map g) :=
  inferInstanceAs (IsAffineHom (D.map g).left)

/-- Base change followed by forgetting the structure maps preserves affine transition maps. -/
scoped instance isAffineHom_comp_over_pullback_forget_map {I : Type*} [Category I]
    {S X : Scheme.{u}} (f : X ⟶ S) (D : I ⥤ Over S) {i j : I} (g : i ⟶ j)
    [IsAffineHom (D.map g).left] : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
  inferInstanceAs (IsAffineHom ((Over.pullback f).map (D.map g)).left)

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules hiding pullback pullbackComp pullbackId
open MonoidalCategory

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F} (hc : IsLimit c)

include hc in
/-- **Equalities of line-bundle morphisms descend to a finite stage.** For a cofiltered diagram
`F` of schemes with affine transition morphisms and a limit cone `c`, two morphisms of line bundles
on a quasi-compact stage `F i` whose pullbacks to the limit agree already have equal pullbacks to
`F j` along `F.map f` for some `f : j ⟶ i`. -/
@[stacks 01ZR "injectivity on morphisms, for invertible modules"]
theorem exists_pullback_map_eq_of_isLimit {i : I} [CompactSpace (F.obj i)]
    {M N : InvertibleSheaf (F.obj i)} {a b : M ⟶ N}
    (hab : (pullback (c.π.app i)).map a = (pullback (c.π.app i)).map b) :
    ∃ (j : I) (f : j ⟶ i), (pullback (F.map f)).map a = (pullback (F.map f)).map b := by
  rw [pullback_map_eq_pullback_map_iff] at hab
  -- Around every point, trivialize `M` and `N` on an affine open `U`, so that `a` and `b` become
  -- multiplication by functions on `U`; these agree at the limit, hence at some stage.
  have key (x : F.obj i) : ∃ (U : (F.obj i).Opens) (_ : x ∈ U)
      (eM : 𝟙_ U.toScheme.Modules ≅ M.obj.restrict U.ι)
      (eN : 𝟙_ U.toScheme.Modules ≅ N.obj.restrict U.ι) (ra rb : Γ(U, ⊤))
      (_ : (restrictFunctor U.ι).map a.hom = eM.inv ≫ globalSectionsSmul _ ra ≫ eN.hom)
      (_ : (restrictFunctor U.ι).map b.hom = eM.inv ≫ globalSectionsSmul _ rb ≫ eN.hom)
      (j : I) (f : j ⟶ i),
        (F.map f).app U (U.topIso.hom ra) = (F.map f).app U (U.topIso.hom rb) := by
    obtain ⟨U, hU, hxU, ⟨eM⟩, ⟨eN⟩⟩ := exists_isAffineOpen_mem_trivializations M.obj N.obj x
    obtain ⟨ra, ha, -⟩ :=
      existsUnique_eq_inv_comp_globalSectionsSmul_comp_hom eM eN ((restrictFunctor U.ι).map a.hom)
    obtain ⟨rb, hb, -⟩ :=
      existsUnique_eq_inv_comp_globalSectionsSmul_comp_hom eM eN ((restrictFunctor U.ι).map b.hom)
    obtain ⟨j, f, hf⟩ := exists_app_map_eq_map_of_isLimit F c hc hU.isCompact _ _
      ((restrictFunctor_map_pullback_map_eq_iff (c.π.app i) eM eN ha hb).mp (by rw [hab]))
    exact ⟨U, hxU, eM, eN, ra, rb, ha, hb, j, f, hf⟩
  choose U hxU eM eN ra rb ha hb j f hf using key
  -- Finitely many of these opens cover the quasi-compact `F i`; pass to a common stage `k`.
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x : Set (F.obj i)))
    fun x ↦ (U x).isOpen.mem_nhds (hxU x)
  have hcov : ⨆ x : t, U x = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht.ge (Set.mem_univ y))
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hy⟩
  obtain ⟨k, fk, g, hg⟩ := IsCofiltered.wideCospan fun x : t ↦ f x.val
  refine ⟨k, fk, (pullback_map_eq_pullback_map_iff _).mpr ?_⟩
  refine hom_ext_of_iSup_eq_top (fun x : t ↦ F.map fk ⁻¹ᵁ U x)
    (by rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]) fun x ↦ ?_
  rw [restrictFunctor_map_pullback_map_eq_iff _ (eM x) (eN x) (ha x) (hb x), ← hg x, F.map_comp,
    Scheme.Hom.comp_app]
  -- The composite acts on functions on `U x` by `F.map (f x)` followed by a further pullback.
  exact congrArg (fun s ↦ (F.map _).app _ s) (hf x)

include hc in
/-- **Finitely many equalities of line-bundle morphisms descend to one common stage.** For a
cofiltered diagram `F` of schemes with affine transition morphisms and a limit cone `c`, a finite
family of pairs of morphisms of line bundles on a quasi-compact stage `F i`, each pair with equal
pullbacks to the limit, has equal pullbacks to `F j` along `F.map f` for one `f : j ⟶ i`. For the
empty family any stage over `i` works. -/
theorem exists_forall_pullback_map_eq_of_isLimit {i : I} [CompactSpace (F.obj i)] {ι : Type*}
    [Finite ι] {M N : ι → InvertibleSheaf (F.obj i)} {a b : ∀ k, M k ⟶ N k}
    (hab : ∀ k, (pullback (c.π.app i)).map (a k) = (pullback (c.π.app i)).map (b k)) :
    ∃ (j : I) (f : j ⟶ i),
      ∀ k, (pullback (F.map f)).map (a k) = (pullback (F.map f)).map (b k) := by
  choose j f hf using fun k ↦ exists_pullback_map_eq_of_isLimit hc (hab k)
  obtain ⟨l, fl, g, hg⟩ := IsCofiltered.wideCospan f
  refine ⟨l, fl, fun k ↦ ?_⟩
  rw [← hg k, F.map_comp,
    ← NatIso.naturality_1 (pullbackComp _ _) (a k),
    ← NatIso.naturality_1 (pullbackComp _ _) (b k),
    Functor.comp_map, Functor.comp_map, hf k]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry

local notation "PB" => InvertibleSheaf.pullback

/-- Every morphism between line bundles pulled back from stage `i` of a cofiltered limit of
qcqs schemes with affine transitions comes from a refinement `j ⟶ i`. The equality at the
limit uses the canonical comparison of the two pullbacks on the underlying modules. -/
theorem exists_pullback_map_eq_of_invertibleSheaf {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c) {i : I} {L M : InvertibleSheaf (D.obj i)}
    (a : (PB (c.π.app i)).obj L ⟶ (PB (c.π.app i)).obj M) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj L ⟶ (PB (D.map f)).obj M),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      e.inv.app L.obj ≫ ((PB (c.π.app j)).map b).hom ≫ e.hom.app M.obj = a.hom := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ((InvertibleSheaf.toFiniteLocallyFree _).obj M)
    a.hom
  exact ⟨j, f, ObjectProperty.homMk b, hb⟩

end CategoryTheory.Limits.IsLimit

/-! ### Line bundles on the limit come from a finite stage -/

namespace TauCeti.AlgebraicGeometry

open Descent Scheme.Modules Limits TopologicalSpace MonoidalCategory

noncomputable section

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F} {i₀ : I}

/-- If functions `g a b` at a stage `K` over `i₀` satisfy the cocycle identities and restrict on
the limit to the transition functions of a unit cocycle `cY`, then `cY` is the pullback of the
unit cocycle they define. -/
private lemma pull_ofOpens_eq {s : Type*} {V : s → (F.obj i₀).Opens}
    (cY : UnitCocycle fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) (K : Over i₀)
    (g : ∀ a b, Γ((F.map K.hom ⁻¹ᵁ V a ⊓ F.map K.hom ⁻¹ᵁ V b : (F.obj K.left).Opens), ⊤))
    (hg_self) (hg_mul) (hg : ∀ a b, (opensConeResLE K (V a ⊓ V b)).appTop (g a b) = cY.valInf a b) :
    (UnitCocycle.ofOpens g hg_self hg_mul).pull (f' := fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι)
      (p := c.π.app K.left) (α := id) (p' := fun a ↦ opensConeResLE K (V a))
      (fun a ↦ Scheme.Hom.resLE_comp_ι _ _) = cY := by
  ext Y a b f₁ f₂ h
  rw [UnitCocycle.pull_val, UnitCocycle.ofOpens_val, cY.val_eq_appTop_valInf]
  dsimp only [_root_.id]
  -- The map to `U a ⊓ U b` at the stage is the map to the preimage in the limit followed by the
  -- restricted projection. The composite typechecks only up to unfolding the preimage of
  -- `V a ⊓ V b`, so it is handled by `calc` steps rather than by rewriting inside it.
  have hι : ((isPullback_opens_inf _ _).lift f₁ f₂ h ≫ opensConeResLE K (V a ⊓ V b)) ≫
      (F.map K.hom ⁻¹ᵁ V a ⊓ F.map K.hom ⁻¹ᵁ V b).ι =
        f₁ ≫ (c.π.app i₀ ⁻¹ᵁ V a).ι ≫ c.π.app K.left :=
    calc _ = (isPullback_opens_inf _ _).lift f₁ f₂ h ≫
          (c.π.app i₀ ⁻¹ᵁ V a ⊓ c.π.app i₀ ⁻¹ᵁ V b).ι ≫ c.π.app K.left :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Scheme.Hom.resLE_comp_ι _ _))
      _ = _ := by rw [← Scheme.homOfLE_ι _ inf_le_left, Category.assoc, IsPullback.lift_fst_assoc]
  have e : (isPullback_opens_inf _ _).lift (f₁ ≫ opensConeResLE K (V a))
      (f₂ ≫ opensConeResLE K (V b)) (by simp [reassoc_of% h]) =
        (isPullback_opens_inf _ _).lift f₁ f₂ h ≫ opensConeResLE K (V a ⊓ V b) := by
    refine (cancel_mono (F.map K.hom ⁻¹ᵁ V a ⊓ F.map K.hom ⁻¹ᵁ V b).ι).mp (Eq.trans ?_ hι.symm)
    rw [← Scheme.homOfLE_ι _ inf_le_left, IsPullback.lift_fst_assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι]
  exact (congrArg (fun φ ↦ φ.appTop (g a b)) e).trans
    (congrArg (fun x ↦ ((isPullback_opens_inf _ _).lift f₁ f₂ h).appTop x) (hg a b))

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)]
  [∀ i, QuasiSeparatedSpace (F.obj i)]

/-- Functions at a stage on the pairwise intersections `V a ⊓ V b` of finitely many affine opens,
whose restrictions to the limit satisfy the cocycle identity on triple intersections, satisfy it
at a later stage. -/
private lemma exists_opensDiagramResLE_cocycle (hc : IsLimit c) {s : Type*} [Finite s]
    {V : s → (F.obj i₀).Opens} (hV : ∀ a, IsAffineOpen (V a)) {j : Over i₀}
    (h : ∀ a b, Γ((F.map j.hom ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤))
    (hh : ∀ a b d,
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _ (inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((opensConeResLE j (V a ⊓ V b)).appTop (h a b)) *
        (c.pt.homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((opensConeResLE j (V b ⊓ V d)).appTop (h b d)) =
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _
        (inf_le_inf_right _ inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((opensConeResLE j (V a ⊓ V d)).appTop (h a d))) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ a b d,
      ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((opensDiagramResLE g (V a ⊓ V b)).appTop (h a b)) *
        ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((opensDiagramResLE g (V b ⊓ V d)).appTop (h b d)) =
      ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
        (inf_le_inf_right _ inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
        ((opensDiagramResLE g (V a ⊓ V d)).appTop (h a d)) := by
  have le₁ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V a ⊓ V b := inf_le_left
  have le₂ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V b ⊓ V d := inf_le_inf_right _ inf_le_right
  have le₃ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V a ⊓ V d := inf_le_inf_right _ inf_le_left
  -- The defects of the cocycle identity vanish on the limit, hence at a later stage.
  obtain ⟨K, g, hg⟩ := hc.exists_forall_appTop_map_resLE_eq_zero
    (A := fun x : s × s × s ↦ V x.1 ⊓ V x.2.1 ⊓ V x.2.2)
    (fun x ↦ ((hV _).isCompact.inter_of_isOpen (hV _).isCompact (V _).isOpen
      (V _).isOpen).inter_of_isOpen (hV _).isCompact (V _ ⊓ V _).isOpen (V _).isOpen)
    (fun x ↦ ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ inf_le_left)).appTop
          (h x.1 x.2.1) *
        ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right))).appTop (h x.2.1 x.2.2) -
        ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_left))).appTop (h x.1 x.2.2))
    fun ⟨a, b, d⟩ ↦ by
      rw [map_sub, map_mul, appTop_opensConeResLE_appTop_homOfLE (le₁ a b d),
        appTop_opensConeResLE_appTop_homOfLE (le₂ a b d),
        appTop_opensConeResLE_appTop_homOfLE (le₃ a b d), hh, sub_self]
  refine ⟨K, g, fun a b d ↦ ?_⟩
  have h := hg (a, b, d)
  dsimp only at h
  rw [map_sub, map_mul, sub_eq_zero, ← appTop_homOfLE_appTop_opensDiagramResLE (le₁ a b d),
    ← appTop_homOfLE_appTop_opensDiagramResLE (le₂ a b d),
    ← appTop_homOfLE_appTop_opensDiagramResLE (le₃ a b d)] at h
  exact h

/-- **Unit cocycles on the limit come from a finite stage.** A unit cocycle on the preimages in
the limit of a finite family of affine opens of a stage `i₀` is the pullback of a unit cocycle on
their preimages in some later stage. -/
private lemma exists_unitCocycle_pull_eq (hc : IsLimit c) {s : Type*} [Finite s]
    (V : s → (F.obj i₀).Opens) (hV : ∀ a, IsAffineOpen (V a))
    (cY : UnitCocycle fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) :
    ∃ (K : Over i₀) (d : UnitCocycle fun a ↦ (F.map K.hom ⁻¹ᵁ V a).ι),
      d.pull (f' := fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) (p := c.π.app K.left) (α := id)
        (p' := fun a ↦ opensConeResLE K (V a)) (fun a ↦ Scheme.Hom.resLE_comp_ι _ _) = cY := by
  have hc2 (a b : s) : IsCompact ((V a ⊓ V b : (F.obj i₀).Opens) : Set (F.obj i₀)) :=
    (hV a).isCompact.inter_of_isOpen (hV b).isCompact (V a).isOpen (V b).isOpen
  -- The transition functions of `cY`, as functions on the preimages of `V a ⊓ V b`.
  let v (a b : s) : Γ((c.π.app i₀ ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤) := cY.valInf a b
  -- They come from a stage `j₁`.
  obtain ⟨j₁, y, hy⟩ := hc.exists_forall_appTop_resLE_eq
    (A := fun p : s × s ↦ V p.1 ⊓ V p.2) (fun p ↦ hc2 p.1 p.2) fun p ↦ v p.1 p.2
  let h₁ (a b : s) : Γ((F.map j₁.hom ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤) := y (a, b)
  have hh₁ (a b : s) : (opensConeResLE j₁ (V a ⊓ V b)).appTop (h₁ a b) = v a b := hy (a, b)
  clear_value h₁
  -- At a later stage `K₁`, they are `1` on the diagonal; at a later stage `K`, they also
  -- satisfy the cocycle identity on triple intersections.
  obtain ⟨K₁, g₁, hs⟩ := hc.exists_forall_appTop_map_resLE_eq_one (A := fun a ↦ V a ⊓ V a)
    (fun a ↦ hc2 a a) (fun a ↦ h₁ a a)
    fun a ↦ (hh₁ a a).trans (cY.valInf_self a)
  let h₂ (a b : s) := (opensDiagramResLE g₁ (V a ⊓ V b)).appTop (h₁ a b)
  obtain ⟨K, g₂, hm⟩ := exists_opensDiagramResLE_cocycle hc hV h₂ fun a b d ↦ by
    simp only [h₂, appTop_opensConeResLE_appTop_opensDiagramResLE, hh₁, v]
    exact cY.valInf_mul a b d
  refine ⟨K, UnitCocycle.ofOpens (fun a b ↦ (opensDiagramResLE g₂ (V a ⊓ V b)).appTop (h₂ a b))
    (fun a ↦ ?_) hm, pull_ofOpens_eq cY K _ _ _ fun a b ↦ ?_⟩
  · exact (congrArg (opensDiagramResLE g₂ (V a ⊓ V a)).appTop (hs a)).trans (map_one _)
  · exact (appTop_opensConeResLE_appTop_opensDiagramResLE _ _ _).trans
      ((appTop_opensConeResLE_appTop_opensDiagramResLE _ _ _).trans (hh₁ a b))

end

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent Scheme.Modules
  MonoidalCategory Pseudofunctor

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] [∀ i, CompactSpace (F.obj i)]
  [∀ i, QuasiSeparatedSpace (F.obj i)] {c : Cone F}

/-- A line bundle on a cofiltered limit of quasi-compact quasi-separated schemes with affine
transitions is trivial on the preimages of the members of a finite affine open cover of some
stage. -/
theorem exists_isOpenCover_trivialization_of_invertibleSheaf (hc : IsLimit c)
    (L : InvertibleSheaf c.pt) :
    ∃ (i : I) (s : Type u) (_ : Finite s) (V : s → (F.obj i).Opens), IsOpenCover V ∧
      (∀ a, IsAffineOpen (V a)) ∧ ∀ a, Nonempty (SheafOfModules.unit
        (c.π.app i ⁻¹ᵁ V a).toScheme.ringCatSheaf ≅ L.obj.restrict (c.π.app i ⁻¹ᵁ V a).ι) := by
  let J := {U : c.pt.Opens // IsAffineOpen U ∧
    Nonempty (SheafOfModules.unit U.toScheme.ringCatSheaf ≅ L.obj.restrict U.ι)}
  have hJ : IsOpenCover fun j : J ↦ j.val := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨U, hU, hxU, -, e⟩ := exists_isAffineOpen_mem_trivialization_le L.obj (Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, e⟩, hxU⟩
  obtain ⟨i, s, V, hV, hVU⟩ :=
    Scheme.exists_isOpenCover_and_isAffine F c hc (fun j : J ↦ j.val) hJ fun j ↦ j.property.1
  exact ⟨i, s, inferInstance, V, hV, fun a ↦ (hVU a).1, fun a ↦ (hVU a).2 ▸ a.val.property.2⟩

/-- **Line bundles on a limit come from a finite stage.** Every invertible sheaf on the limit of a
cofiltered diagram of quasi-compact quasi-separated schemes with affine transition morphisms is
isomorphic to the pullback of an invertible sheaf on some member of the diagram. -/
@[stacks 01ZR "(1), for invertible modules"]
theorem exists_pullback_obj_iso_of_invertibleSheaf (hc : IsLimit c) (L : InvertibleSheaf c.pt) :
    ∃ (i : I) (M : InvertibleSheaf (F.obj i)),
      Nonempty ((InvertibleSheaf.pullback (c.π.app i)).obj M ≅ L) := by
  obtain ⟨i₀, s, _, V, hV, hVaff, htriv⟩ :=
    hc.exists_isOpenCover_trivialization_of_invertibleSheaf L
  -- The preimages of the cover `V` under any morphism form an fpqc covering family.
  have hcov {Y : Scheme.{u}} (g : Y ⟶ F.obj i₀) :
      Sieve.ofArrows _ (fun a ↦ (g ⁻¹ᵁ V a).ι) ∈ Scheme.fpqcTopology Y :=
    Scheme.ofArrows_opens_mem_fpqcTopology (fun a ↦ g ⁻¹ᵁ V a) (hV.comap g.base.hom).iSup_eq_top
  -- Compare the descent data of `L` and of `𝒪` on the preimages `W a` of the cover `V`.
  let W : s → c.pt.Opens := fun a ↦ c.π.app i₀ ⁻¹ᵁ V a
  let fY : ∀ a, (W a : Scheme) ⟶ c.pt := fun a ↦ (W a).ι
  let E := (qcohPseudofunctor.toDescentData fY).obj (⟨L.obj, inferInstance⟩ : QuasicoherentSheaf _)
  let E' := (qcohPseudofunctor.toDescentData fY).obj (𝟙_ (QuasicoherentSheaf c.pt))
  let τ (a : s) : E.obj a ≅ E'.obj a := CategoryTheory.ObjectProperty.isoMk _
    (((restrictFunctorIsoPullback (W a).ι).app L.obj).symm ≪≫ (htriv a).some.symm ≪≫
      (pullbackObjUnitIso (W a).ι).symm)
  let cL := UnitCocycle.ofIso E E' τ fun a ↦ @SheafOfModules.isInvertible_pullback _ _ (W a).ι
    (𝟙_ c.pt.Modules) (SheafOfModules.isInvertible_tensorUnit c.pt)
  -- The unit cocycle by which they differ comes from a stage `K`, where it glues to `M`.
  obtain ⟨K, d, hd⟩ := exists_unitCocycle_pull_eq hc V hVaff cL
  let fK : ∀ a, (F.map K.hom ⁻¹ᵁ V a : Scheme) ⟶ F.obj K.left := fun a ↦ (F.map K.hom ⁻¹ᵁ V a).ι
  obtain ⟨M, hM, ⟨eM⟩⟩ := d.exists_isInvertible_iso_twist (f := fK) (hcov (F.map K.hom))
  -- The descent data of the pullback of `M` and of `L` are both the twist of that of `𝒪` by `cL`.
  let p' : ∀ a, (W a : Scheme) ⟶ (F.map K.hom ⁻¹ᵁ V a : Scheme) := fun a ↦ opensConeResLE K (V a)
  have w (a : s) : p' a ≫ fK (id a) = fY a ≫ c.π.app K.left := Scheme.Hom.resLE_comp_ι _ _
  let e : (qcohPseudofunctor.toDescentData fY).obj
      ((qcohPseudofunctor.map (c.π.app K.left).op.toLoc).toFunctor.obj M) ≅ E :=
    UnitCocycle.pullbackTwistOfTrivial (f := fK) (f' := fY) (α := id) (p' := p') w d cL hd eM ≪≫
      (UnitCocycle.isoTwistOfIso E E' τ _).symm
  let eY := (qcohPseudofunctor.fullyFaithfulToDescentData fY (hcov (c.π.app i₀))).preimageIso e
  exact ⟨K.left, ⟨M.obj, hM⟩, ⟨CategoryTheory.ObjectProperty.isoMk _
    ((CategoryTheory.ObjectProperty.ι _).mapIso eY)⟩⟩

end CategoryTheory.Limits.IsLimit

namespace CategoryTheory.Limits.IsLimit

open AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules MonoidalCategory

local notation "PB" => InvertibleSheaf.pullback

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F}

/-- **Global sections of line bundles on a limit come from a finite stage.** For a cofiltered
diagram `F` of schemes with affine transition morphisms, a limit cone `c` and a quasi-compact
quasi-separated stage `F i`, every global section `s` of the pullback to the limit of a line bundle
`K` on `F i` is the pullback of a global section `t` of the pullback of `K` to some stage `F j`,
along `F.map f` for some `f : j ⟶ i`. The equality at the limit uses the canonical comparison of the
two pullbacks of `K`. For quasi-coherent sheaves this is
`AlgebraicGeometry.Scheme.Modules.exists_bigSectionsRestrict_π_eq_of_isLimit`. -/
@[stacks 01Z0 "surjectivity, for invertible modules"]
theorem exists_pullbackSections_eq_of_invertibleSheaf (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)]
    (K : InvertibleSheaf (F.obj i)) (s : Γ(((PB (c.π.app i)).obj K).obj, ⊤)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(((PB (F.map f)).obj K).obj, ⊤)),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (F.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      (e.hom.app K.obj).app ⊤ ((c.π.app j).pullbackSections _ ⊤ t) = s := by
  -- The stages over `F i` form a diagram of schemes affine over `F i`, with the same limit.
  let D : (Over i)ᵒᵖᵒᵖ ⥤ Over (F.obj i) := (opOpEquivalence (Over i)).functor ⋙ Over.post F
  have (j : (Over i)ᵒᵖᵒᵖ) : IsAffineHom (D.obj j).hom :=
    inferInstanceAs (IsAffineHom (F.map j.unop.unop.hom))
  let cD : Cone D := ((Over.conePost F i).obj c).whisker (opOpEquivalence (Over i)).functor
  have : IsConnected (Over i) := IsCofiltered.isConnected _
  have hcD : IsLimit ((Over.forget (F.obj i)).mapCone cD) :=
    ((isLimitOfPreserves (Over.forget _) (Over.isLimitConePost i hc)).whiskerEquivalence
      (opOpEquivalence (Over i))).ofIsoLimit (Functor.mapConeWhisker _).symm
  -- The sheaf underlying a pullback of `K` is the pullback of `K.obj`, by definition
  -- (`InvertibleSheaf.pullback_obj_obj`), and `e.hom.app K.obj` is by definition the composite of
  -- the two comparisons in `bigSectionsRestrict_apply`.
  obtain ⟨j, t, ht⟩ := exists_bigSectionsRestrict_π_eq_of_isLimit K.obj hcD s
  exact ⟨j.unop.left, j.unop.hom, t,
    (bigSectionsRestrict_apply K.obj (cD.π.app (.op j)) t).symm.trans ht⟩

/-- A global section `s` of the pullback to the limit of a line bundle `K` on a stage comes from a
section `t` at some later stage, and the nonvanishing locus of `s` is the preimage of that of `t`.
-/
private theorem exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf (hc : IsLimit c)
    [∀ i, CompactSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I}
    (K : InvertibleSheaf (F.obj i)) (s : Γ(((PB (c.π.app i)).obj K).obj, ⊤)) :
    ∃ (j : I) (f : j ⟶ i) (t : Γ(((PB (F.map f)).obj K).obj, ⊤)),
      c.π.app j ⁻¹ᵁ ((PB (F.map f)).obj K).obj.nonvanishingLocus t =
        ((PB (c.π.app i)).obj K).obj.nonvanishingLocus s := by
  obtain ⟨j, f, t, ht⟩ := hc.exists_pullbackSections_eq_of_invertibleSheaf K s
  let e : ((PB (c.π.app j)).obj ((PB (F.map f)).obj K)).obj ≅ ((PB (c.π.app i)).obj K).obj :=
    (Scheme.Modules.pullbackComp (c.π.app j) (F.map f) ≪≫
      Scheme.Modules.pullbackCongr (c.w f)).app K.obj
  refine ⟨j, f, t, ?_⟩
  rw [← Scheme.Hom.nonvanishingLocus_pullbackSections]
  exact (nonvanishingLocus_hom_app e _).symm.trans (congrArg _ ht)

/-- Every point of the limit has, at some stage, an affine nonvanishing locus of a global section
of a line bundle in a positive power of the class, whose preimage in the limit contains the
point, provided the pullback of the class to the limit is ample. -/
private theorem exists_isAffineOpen_nonvanishingLocus_of_isAmple (hc : IsLimit c)
    [∀ i, CompactSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I}
    {a : LineBundleClass (F.obj i)} (ha : (LineBundleClass.pullback (c.π.app i) a).IsAmple)
    (x : c.pt) :
    ∃ (k : I) (h : k ⟶ i) (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf (F.obj k))
      (_ : LineBundleClass.mk L = LineBundleClass.pullback (F.map h) a ^ n) (t : Γ(L.obj, ⊤)),
      IsAffineOpen (L.obj.nonvanishingLocus t) ∧ x ∈ c.π.app k ⁻¹ᵁ L.obj.nonvanishingLocus t := by
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  -- Represent `aⁿ` at the stage `i`; its pullback to the limit is isomorphic to `L`.
  obtain ⟨K, hK⟩ := LineBundleClass.mk_surjective (a ^ n)
  obtain ⟨φ⟩ : Nonempty (L.obj ≅ ((PB (c.π.app i)).obj K).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk, hK,
      LineBundleClass.pullback_pow, hL]
  -- Descend the section `s`, transported to the pullback of `K`, to a stage `j`.
  obtain ⟨j, f, t, ht⟩ :=
    hc.exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf K (φ.hom.app ⊤ s)
  replace ht := ht.trans (nonvanishingLocus_hom_app φ s)
  obtain ⟨k, g, hk⟩ := hc.exists_isAffineOpen_map_preimage
    (AlgebraicGeometry.Scheme.Modules.isCompact_nonvanishingLocus (by simpa using isCompact_univ) t)
    (ht ▸ hs)
  -- Use module sections directly: `InvertibleSheaf.pullback_obj_obj` identifies the
  -- underlying sheaves definitionally, and `Scheme.Hom.preimage_top` identifies the opens.
  let t' : Γ(((PB (F.map g)).obj ((PB (F.map f)).obj K)).obj, ⊤) :=
    (F.map g).pullbackSections _ ⊤ t
  have ht' : ((PB (F.map g)).obj ((PB (F.map f)).obj K)).obj.nonvanishingLocus t' =
      F.map g ⁻¹ᵁ ((PB (F.map f)).obj K).obj.nonvanishingLocus t :=
    (F.map g).nonvanishingLocus_pullbackSections t
  refine ⟨k, g ≫ f, n, hn, (PB (F.map g)).obj ((PB (F.map f)).obj K), ?_, t', ?_, ?_⟩
  · rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hK]
    simp
  · exact ht' ▸ hk
  · rw [ht', ← Scheme.Hom.comp_preimage, c.w g, ht]
    exact hx

/-- **Ampleness descends to a finite stage of a limit.** Let `F` be a cofiltered diagram of
quasi-compact quasi-separated schemes with affine transition morphisms and limit cone `c`, and let
`a` be a line-bundle class on a stage `F i`. If the pullback of `a` to the limit is ample, then its
pullback to `F j` along `F.map f` is ample for some `f : j ⟶ i`. -/
@[stacks 09MT]
theorem exists_isAmple_pullback (hc : IsLimit c) [∀ i, CompactSpace (F.obj i)]
    [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I} {a : LineBundleClass (F.obj i)}
    (ha : (LineBundleClass.pullback (c.π.app i) a).IsAmple) :
    ∃ (j : I) (f : j ⟶ i), (LineBundleClass.pullback (F.map f) a).IsAmple := by
  choose k h n hn L hL t ht hx using exists_isAffineOpen_nonvanishingLocus_of_isAmple hc ha
  have : CompactSpace c.pt := ha.compactSpace
  -- Finitely many of these loci cover the limit; pass to a common stage `l` over all of them.
  let U (x : c.pt) : c.pt.Opens := c.π.app (k x) ⁻¹ᵁ (L x).obj.nonvanishingLocus (t x)
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x : Set c.pt))
    fun x ↦ (U x).isOpen.mem_nhds (hx x)
  obtain ⟨l, fl, g, hg⟩ := IsCofiltered.wideCospan fun y : σ ↦ h y.val
  let W (y : σ) : (F.obj l).Opens := F.map (g y) ⁻¹ᵁ (L y.val).obj.nonvanishingLocus (t y.val)
  -- The preimages of these loci cover some later stage `m`.
  obtain ⟨m, fm, hm⟩ := exists_map_eq_top F c hc (⨆ y, W y) <| top_unique fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hσ.ge (Set.mem_univ x))
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, ?_⟩
    simp only [W, U] at hxy ⊢
    rwa [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, c.w]
  refine ⟨m, fm ≫ fl, ⟨inferInstance, fun z ↦ ?_⟩⟩
  have hz : z ∈ F.map fm ⁻¹ᵁ ⨆ y, W y := hm ▸ trivial
  rw [Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_iSup] at hz
  obtain ⟨y, hz⟩ := hz
  let e := F.map (fm ≫ g y)
  -- As above, the module pullback is the underlying bundled pullback by
  -- `InvertibleSheaf.pullback_obj_obj`, with global domain given by `Scheme.Hom.preimage_top`.
  let t' : Γ(((PB e).obj (L y.val)).obj, ⊤) := e.pullbackSections (L y.val).obj ⊤ (t y.val)
  have ht' : ((PB e).obj (L y.val)).obj.nonvanishingLocus t' =
      e ⁻¹ᵁ (L y.val).obj.nonvanishingLocus (t y.val) :=
    e.nonvanishingLocus_pullbackSections (t y.val)
  refine ⟨n y.val, hn y.val, (PB e).obj (L y.val), ?_, t', ?_, ?_⟩
  · rw [← LineBundleClass.pullback_mk, hL, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_comp, ← Functor.map_comp, Category.assoc, hg]
  · rw [ht',
      show e = F.map fm ≫ F.map (g y) from F.map_comp _ _, Scheme.Hom.comp_preimage]
    exact hz
  · exact ht' ▸ (ht y.val).preimage e

/-- The case of `exists_isGloballyGenerated_pullback` in which all stages are quasi-compact and
quasi-separated. -/
private theorem exists_isGloballyGenerated_pullback_of_forall_compactSpace
    (hc : IsLimit c) [∀ i, CompactSpace (F.obj i)]
    [∀ i, QuasiSeparatedSpace (F.obj i)] {i : I} {a : LineBundleClass (F.obj i)}
    (ha : (LineBundleClass.pullback (c.π.app i) a).IsGloballyGenerated) :
    ∃ (j : I) (f : j ⟶ i), (LineBundleClass.pullback (F.map f) a).IsGloballyGenerated := by
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff,
    InvertibleSheaf.isGloballyGenerated_iff] at ha
  choose s hs using ha
  choose k h t ht using fun x ↦
    hc.exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf K (s x)
  have : IsAffineHom (c.π.app i) := isAffineHom_π_app F c hc i
  have : CompactSpace c.pt := QuasiCompact.compactSpace_of_compactSpace (c.π.app i)
  -- Finitely many of the loci cover the limit; pass to a common stage `l` over all of them.
  let U (x : c.pt) : c.pt.Opens := ((PB (c.π.app i)).obj K).obj.nonvanishingLocus (s x)
  obtain ⟨σ, hσ⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x : Set c.pt))
    fun x ↦ (U x).isOpen.mem_nhds (hs x)
  obtain ⟨l, fl, g, hg⟩ := IsCofiltered.wideCospan fun y : σ ↦ h y.val
  let W (y : σ) : (F.obj l).Opens :=
    F.map (g y) ⁻¹ᵁ ((PB (F.map (h y.val))).obj K).obj.nonvanishingLocus (t y.val)
  -- The preimages of these loci cover some later stage `m`.
  obtain ⟨m, fm, hm⟩ := exists_map_eq_top F c hc (⨆ y, W y) <| top_unique fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hσ.ge (Set.mem_univ x))
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, ?_⟩
    simp only [W, U, ← ht y] at hxy ⊢
    rwa [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, c.w]
  refine ⟨m, fm ≫ fl, LineBundleClass.isGloballyGenerated_iff.mpr ⟨_,
    (LineBundleClass.pullback_mk _ _).symm, InvertibleSheaf.isGloballyGenerated_iff.mpr
      fun z ↦ ?_⟩⟩
  have hz : z ∈ F.map fm ⁻¹ᵁ ⨆ y, W y := hm ▸ trivial
  rw [Scheme.Hom.mem_preimage, TopologicalSpace.Opens.mem_iSup] at hz
  obtain ⟨y, hz⟩ := hz
  let e := F.map (fm ≫ g y)
  let M := (PB (F.map (h y.val))).obj K
  -- As above, the module pullback is the underlying bundled pullback by
  -- `InvertibleSheaf.pullback_obj_obj`, with global domain given by `Scheme.Hom.preimage_top`.
  let t' : Γ(((PB e).obj M).obj, ⊤) := e.pullbackSections M.obj ⊤ (t y.val)
  have ht' : ((PB e).obj M).obj.nonvanishingLocus t' = e ⁻¹ᵁ M.obj.nonvanishingLocus (t y.val) :=
    e.nonvanishingLocus_pullbackSections (t y.val)
  obtain ⟨φ⟩ : Nonempty (((PB e).obj M).obj ≅ ((PB (F.map (fm ≫ fl))).obj K).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp,
      ← Functor.map_comp, Category.assoc, hg]
  refine ⟨φ.hom.app ⊤ t', ?_⟩
  rw [nonvanishingLocus_hom_app, ht',
    show e = F.map fm ≫ F.map (g y) from F.map_comp _ _, Scheme.Hom.comp_preimage]
  exact hz

section QcqsRestriction

local instance {i : I} {j k : Over i} (f : j ⟶ k) :
    IsAffineHom ((Over.forget i ⋙ F).map f) :=
  inferInstanceAs (IsAffineHom (F.map f.left))

local instance {i : I} [CompactSpace (F.obj i)] (j : Over i) :
    CompactSpace ((Over.forget i ⋙ F).obj j) :=
  QuasiCompact.compactSpace_of_compactSpace (F.map j.hom)

local instance {i : I} [QuasiSeparatedSpace (F.obj i)] (j : Over i) :
    QuasiSeparatedSpace ((Over.forget i ⋙ F).obj j) :=
  quasiSeparatedSpace_of_quasiSeparated (F.map j.hom)

/-- **Global generation descends to a finite stage of a limit.** Let `F` be a cofiltered diagram of
schemes with affine transition morphisms and limit cone `c`, and let `a` be a line-bundle class on a
quasi-compact quasi-separated stage `F i`. If the pullback of `a` to the limit is globally
generated, then its pullback to `F j` along `F.map f` is globally generated for some `f : j ⟶ i`. -/
theorem exists_isGloballyGenerated_pullback (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a : LineBundleClass (F.obj i)}
    (ha : (LineBundleClass.pullback (c.π.app i) a).IsGloballyGenerated) :
    ∃ (j : I) (f : j ⟶ i), (LineBundleClass.pullback (F.map f) a).IsGloballyGenerated := by
  -- Restrict to the stages over `i`, which are quasi-compact and quasi-separated as `F i` is.
  let hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  obtain ⟨j, f, hf⟩ :=
    hc'.exists_isGloballyGenerated_pullback_of_forall_compactSpace (i := Over.mk (𝟙 i)) (a := a) ha
  exact ⟨j.left, f.left, hf⟩

/-- **Triviality of a line bundle descends to a finite stage of a limit.** Let `F` be a cofiltered
diagram of schemes with affine transition morphisms and limit cone `c`, and let `a` be a
line-bundle class on a quasi-compact quasi-separated stage `F i`. If the pullback of `a` to the
limit is trivial, then its pullback to `F j` along `F.map f` is trivial for some `f : j ⟶ i`. -/
@[stacks 01ZR "for the triviality of invertible modules"]
theorem exists_lineBundleClass_pullback_eq_one (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a : LineBundleClass (F.obj i)}
    (ha : LineBundleClass.pullback (c.π.app i) a = 1) :
    ∃ (j : I) (f : j ⟶ i), LineBundleClass.pullback (F.map f) a = 1 := by
  -- Restrict to the stages over `i`, which are quasi-compact and quasi-separated as `F i` is.
  let hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  obtain ⟨K, rfl⟩ := LineBundleClass.mk_surjective a
  rw [LineBundleClass.pullback_mk, InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
    at ha
  obtain ⟨s, hs⟩ := ha
  -- Descend a nowhere vanishing section `s` on the limit to a section `t` at a stage `j`.
  obtain ⟨j, f, t, ht⟩ :=
    hc'.exists_preimage_nonvanishingLocus_eq_of_invertibleSheaf (i := Over.mk (𝟙 i)) K s
  -- The nonvanishing locus of `t` contains the image of the limit, hence of a later stage `k`.
  obtain ⟨k, g, hk⟩ := exists_map_eq_top _ _ hc' _ (ht.trans hs)
  refine ⟨k.left, g.left ≫ f.left, ?_⟩
  rw [F.map_comp, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
    LineBundleClass.pullback_mk, InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top]
  exact ⟨(F.map g.left).pullbackSections _ ⊤ t,
    ((F.map g.left).nonvanishingLocus_pullbackSections t).trans hk⟩

/-- **Equality of line-bundle classes descends to a finite stage of a limit.** Let `F` be a
cofiltered diagram of schemes with affine transition morphisms and limit cone `c`. Two line-bundle
classes on a quasi-compact quasi-separated stage `F i` whose pullbacks to the limit agree already
have equal pullbacks to `F j` along `F.map f` for some `f : j ⟶ i`. -/
@[stacks 01ZR "for isomorphisms of invertible modules"]
theorem exists_lineBundleClass_pullback_eq_pullback (hc : IsLimit c) {i : I}
    [CompactSpace (F.obj i)] [QuasiSeparatedSpace (F.obj i)] {a b : LineBundleClass (F.obj i)}
    (hab : LineBundleClass.pullback (c.π.app i) a = LineBundleClass.pullback (c.π.app i) b) :
    ∃ (j : I) (f : j ⟶ i), LineBundleClass.pullback (F.map f) a =
      LineBundleClass.pullback (F.map f) b := by
  obtain ⟨j, f, hf⟩ := hc.exists_lineBundleClass_pullback_eq_one (a := a / b) <| by
    rw [LineBundleClass.pullback_div, hab, div_self']
  exact ⟨j, f, div_eq_one.mp ((LineBundleClass.pullback_div _ _ _).symm.trans hf)⟩

/-- On a cofiltered limit with affine transitions and a quasi-compact quasi-separated stage,
every line-bundle class is pulled back from a stage. -/
theorem exists_lineBundleClass_pullback_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)] (a : LineBundleClass c.pt) :
    ∃ (i : I) (b : LineBundleClass (F.obj i)), LineBundleClass.pullback (c.π.app i) b = a := by
  let hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨i, M, ⟨e⟩⟩ := hc'.exists_pullback_obj_iso_of_invertibleSheaf L
  refine ⟨i.left, LineBundleClass.mk M, ?_⟩
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible c.pt).ι.mapIso e⟩

end QcqsRestriction

/-- Two classes with the same pullback to a cofiltered limit with affine transitions and a
quasi-compact quasi-separated stage agree at a common refinement. -/
theorem exists_lineBundleClass_pullback_eq_pullback_of_limit_eq (hc : IsLimit c) (i₀ : I)
    [CompactSpace (F.obj i₀)] [QuasiSeparatedSpace (F.obj i₀)]
    {i j : I} {a : LineBundleClass (F.obj i)} {b : LineBundleClass (F.obj j)}
    (hab : LineBundleClass.pullback (c.π.app i) a = LineBundleClass.pullback (c.π.app j) b) :
    ∃ (k : I) (f : k ⟶ i) (g : k ⟶ j),
      LineBundleClass.pullback (F.map f) a = LineBundleClass.pullback (F.map g) b := by
  obtain ⟨l, fi, fj, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  obtain ⟨m, gl, g₀, _⟩ := IsCofilteredOrEmpty.cone_objs l i₀
  have : CompactSpace (F.obj m) := QuasiCompact.compactSpace_of_compactSpace (F.map g₀)
  have : QuasiSeparatedSpace (F.obj m) := quasiSeparatedSpace_of_quasiSeparated (F.map g₀)
  have he : LineBundleClass.pullback (c.π.app m) (LineBundleClass.pullback (F.map (gl ≫ fi)) a) =
      LineBundleClass.pullback (c.π.app m) (LineBundleClass.pullback (F.map (gl ≫ fj)) b) := by
    simpa only [LineBundleClass.pullback_comp, c.w] using hab
  obtain ⟨k, t, ht⟩ := hc.exists_lineBundleClass_pullback_eq_pullback he
  exact ⟨k, t ≫ gl ≫ fi, t ≫ gl ≫ fj,
    by simpa only [LineBundleClass.pullback_comp, F.map_comp] using ht⟩

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

/-- **Spreading out equality of line-bundle classes from a local scheme.** Let `f : X ⟶ S` be
quasi-compact and quasi-separated, and let `s` be a point of `S`. If two line-bundle classes on
`X` have equal pullbacks to `X ×_S Spec 𝒪_{S,s}`, then they have equal restrictions to `f⁻¹ U` for
some affine open neighbourhood `U` of `s`. -/
theorem exists_isAffineOpen_lineBundleClass_pullback_ι_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (s : S) {a b : LineBundleClass X}
    (hab : LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a =
      LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) b) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧
      LineBundleClass.pullback (f ⁻¹ᵁ U).ι a = LineBundleClass.pullback (f ⁻¹ᵁ U).ι b :=
  exists_isAffineOpen_of_pullback_fst_fromSpecStalk f s
    (fun g ↦ LineBundleClass.pullback g a = LineBundleClass.pullback g b)
    (fun e _ g hg ↦ by rw [← LineBundleClass.pullback_comp, hg, LineBundleClass.pullback_comp])
    (fun hc _ g hg ↦ by
      simp only [← LineBundleClass.pullback_comp] at hg ⊢
      exact hc.exists_lineBundleClass_pullback_eq_pullback hg) hab

/-- **Spreading out ampleness from a local scheme.** Let `f : X ⟶ S` be quasi-compact and
quasi-separated, and let `s` be a point of `S`. If the pullback of a line-bundle class on `X` to
`X ×_S Spec 𝒪_{S,s}` is ample, then its restriction to `f⁻¹ U` is ample for some affine open
neighbourhood `U` of `s`. -/
theorem exists_isAffineOpen_isAmple_pullback_ι {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (s : S) {a : LineBundleClass X}
    (ha : (LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a).IsAmple) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsAmple :=
  exists_isAffineOpen_of_pullback_fst_fromSpecStalk f s
    (fun g ↦ (LineBundleClass.pullback g a).IsAmple)
    (fun e _ g hg ↦ by simpa only [← LineBundleClass.pullback_comp] using hg.pullback e)
    (fun hc _ g hg ↦ by
      simp only [← LineBundleClass.pullback_comp] at hg ⊢
      exact hc.exists_isAmple_pullback hg) ha

/-- **The locus of equality over local schemes is open.** For a quasi-compact quasi-separated
`f : X ⟶ S` and two line-bundle classes on `X`, the set of points `s` of `S` at which the classes
have equal pullbacks to `X ×_S Spec 𝒪_{S,s}` is open. -/
theorem isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (a b : LineBundleClass X) :
    IsOpen {s : S | LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) a =
      LineBundleClass.pullback (pullback.fst f (S.fromSpecStalk s)) b} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨U, -, hsU, hU⟩ := f.exists_isAffineOpen_lineBundleClass_pullback_ι_eq s hs
  refine ⟨U, fun s' hs' ↦ ?_, U.isOpen, hsU⟩
  -- `X ×_S Spec 𝒪_{S,s'}` lies over the generizations of `s'`, which lie in `U`.
  have hrange : Set.range (pullback.fst f (S.fromSpecStalk s')) ⊆ Set.range (f ⁻¹ᵁ U).ι := by
    rw [Scheme.Pullback.range_fst, Scheme.range_fromSpecStalk, Scheme.Opens.range_ι]
    exact fun x hy ↦ Specializes.mem_open (x := f x) hy U.isOpen hs'
  rw [Set.mem_ofPred_eq, ← IsOpenImmersion.lift_fac (f ⁻¹ᵁ U).ι _ hrange,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hU]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A line-bundle class on the base change along an affine morphism to a quasi-compact,
quasi-separated scheme is pulled back from a stage affine and of finite type over the base. -/
theorem exists_lineBundleClass_pullback_finiteType {X S G : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] [QuasiSeparatedSpace S]
    (g : G ⟶ S) [IsAffineHom g] (a : LineBundleClass (pullback g f)) :
    ∃ (U : Over S) (_ : IsAffineHom U.hom) (_ : LocallyOfFiniteType U.hom) (ι : Over.mk g ⟶ U)
      (b : LineBundleClass (pullback U.hom f)),
        LineBundleClass.pullback ((Over.pullback f).map ι).left b = a := by
  have : IsAffineHom (Over.mk g).hom := inferInstanceAs (IsAffineHom g)
  obtain ⟨I, hI, hcof, D, π, ⟨hc⟩, htrans, hstage⟩ :=
    (Over.mk g).exists_isLimit_finiteType_of_isAffineHom
  have : IsConnected I := IsCofiltered.isConnected I
  let F := Over.pullback f ⋙ Over.forget X
  let E := F.mapCone (Cone.mk (Over.mk g) π)
  have hE : IsLimit E := isLimitOfPreserves F hc
  let i₀ : I := Classical.choice IsCofiltered.nonempty
  have : IsAffineHom (D.obj i₀).hom := (hstage i₀).1
  have : CompactSpace (D.obj i₀).left :=
    QuasiCompact.compactSpace_of_compactSpace (Y := S) (D.obj i₀).hom
  have : QuasiSeparatedSpace (D.obj i₀).left :=
    quasiSeparatedSpace_of_quasiSeparated (Y := S) (D.obj i₀).hom
  have {i j : I} (r : i ⟶ j) : IsAffineHom (D.map r).left := htrans r
  obtain ⟨i, b, hb⟩ := hE.exists_lineBundleClass_pullback_eq i₀ a
  exact ⟨D.obj i, (hstage i).1, (hstage i).2, π.app i, b, hb⟩

/-- **Spreading out a line-bundle class on a base change.** Let `Y` be the base change of a
quasi-compact, quasi-separated morphism `x : X ⟶ S` along an affine morphism `β : G ⟶ S` to a
quasi-compact, quasi-separated scheme, such as `Spec K ⟶ Spec k`. For every line-bundle class `c` on
`Y`, the morphism `β` factors as `u : G ⟶ U` followed by an affine morphism `U ⟶ S` of finite type,
such that `c` is the restriction along `Y ⟶ X ×_S U` of a class on `X ×_S U`. The square of `Y` over
`u` is cartesian. -/
theorem exists_isPullback_lineBundleClass_pullback_finiteType {X Y S G : Scheme.{u}}
    {x : X ⟶ S} [QuasiCompact x] [QuasiSeparated x] [CompactSpace S] [QuasiSeparatedSpace S]
    {β : G ⟶ S} [IsAffineHom β] {g : Y ⟶ X} {y : Y ⟶ G} (H : IsPullback g y x β)
    (c : LineBundleClass Y) :
    ∃ (U : Over S) (_ : IsAffineHom U.hom) (_ : LocallyOfFiniteType U.hom) (u : G ⟶ U.left)
      (h : Y ⟶ pullback U.hom x) (b : LineBundleClass (pullback U.hom x)),
      IsPullback h y (pullback.fst U.hom x) u ∧ h ≫ pullback.snd U.hom x = g ∧
        u ≫ U.hom = β ∧ LineBundleClass.pullback h b = c := by
  obtain ⟨U, hU, hU', ι, b, hb⟩ := exists_lineBundleClass_pullback_finiteType x β
    (LineBundleClass.pullback H.flip.isoPullback.inv c)
  have hι : ι.left ≫ U.hom = β := Over.w ι
  let h : Y ⟶ pullback U.hom x :=
    pullback.lift (y ≫ ι.left) g (by rw [Category.assoc, hι]; exact H.w.symm)
  have hh : h = H.flip.isoPullback.hom ≫ ((Over.pullback x).map ι).left := by
    apply pullback.hom_ext
    · simp only [h, pullback.lift_fst, Category.assoc, Over.pullback_map_left]
      exact (H.flip.isoPullback_hom_fst_assoc _).symm
    · simp only [h, pullback.lift_snd, Category.assoc, Over.pullback_map_left]
      exact H.flip.isoPullback_hom_snd.symm
  have hg : h ≫ pullback.snd U.hom x = g := pullback.lift_snd _ _ _
  refine ⟨U, hU, hU', ι.left, h, b, ?_, hg, hι, ?_⟩
  · refine .of_right (t := (IsPullback.of_hasPullback U.hom x).flip) ?_ (pullback.lift_fst _ _ _)
    rwa [hg, hι]
  · rw [hh, ← LineBundleClass.pullback_comp, hb, LineBundleClass.pullback_comp, Iso.hom_inv_id,
      LineBundleClass.pullback_id]

end TauCeti.AlgebraicGeometry
