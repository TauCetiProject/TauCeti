/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit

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

## References

* The Stacks Project, Lemma 32.10.2 (01ZR).
* A. Grothendieck, *EGA IV₃*, §8.5.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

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

/-! The restrictions of the limit projections and of the transition maps to the preimages of an
open `A` of a stage `i₀`, indexed by the stages over `i₀`. These are Mathlib's
`AlgebraicGeometry.opensCone` and `AlgebraicGeometry.opensDiagram` up to unfolding; stating them
with the preimages as their types keeps the rewriting below free of that unfolding. -/

private lemma preimage_le_preimage_π (j : Over i₀) (A : (F.obj i₀).Opens) :
    c.π.app i₀ ⁻¹ᵁ A ≤ c.π.app j.left ⁻¹ᵁ F.map j.hom ⁻¹ᵁ A := by
  rw [← Scheme.Hom.comp_preimage, c.w]

private lemma preimage_le_preimage_map {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens) :
    F.map j'.hom ⁻¹ᵁ A ≤ F.map g.left ⁻¹ᵁ F.map j.hom ⁻¹ᵁ A := by
  rw [← Scheme.Hom.comp_preimage, ← F.map_comp, Over.w g]

/-- The limit projection to the stage `j` over `i₀`, restricted to the preimages of `A`. -/
private abbrev πRes (j : Over i₀) (A : (F.obj i₀).Opens) :
    (c.π.app i₀ ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (c.π.app j.left).resLE _ _ (preimage_le_preimage_π j A)

/-- The transition map along `g : j' ⟶ j` over `i₀`, restricted to the preimages of `A`. -/
private abbrev stageRes {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens) :
    (F.map j'.hom ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (F.map g.left).resLE _ _ (preimage_le_preimage_map g A)

private lemma πRes_comp_ι (j : Over i₀) (A : (F.obj i₀).Opens) :
    πRes (c := c) j A ≫ (F.map j.hom ⁻¹ᵁ A).ι = (c.π.app i₀ ⁻¹ᵁ A).ι ≫ c.π.app j.left :=
  Scheme.Hom.resLE_comp_ι _ _

private lemma πRes_stageRes {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens) :
    πRes (c := c) j' A ≫ stageRes g A = πRes j A := by
  rw [← cancel_mono (F.map j.hom ⁻¹ᵁ A).ι]
  simp [c.w]

private lemma stageRes_comp {j j' j'' : Over i₀} (g : j' ⟶ j) (g' : j'' ⟶ j')
    (A : (F.obj i₀).Opens) : stageRes (g' ≫ g) A = stageRes g' A ≫ stageRes g A := by
  rw [← cancel_mono (F.map j.hom ⁻¹ᵁ A).ι]
  simp

private lemma appTop_homOfLE_appTop_stageRes {A B : (F.obj i₀).Opens} (hAB : A ≤ B)
    {j j' : Over i₀} (g : j' ⟶ j) (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    ((F.obj j'.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop
        ((stageRes g B).appTop x) =
      (stageRes g A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

private lemma appTop_πRes_appTop_homOfLE {A B : (F.obj i₀).Opens} (hAB : A ≤ B) (j : Over i₀)
    (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    (πRes (c := c) j A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) =
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop ((πRes j B).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

/-- If functions `g a b` at a stage `K` over `i₀` satisfy the cocycle identities and restrict on
the limit to the transition functions of a unit cocycle `cY`, then `cY` is the pullback of the
unit cocycle they define. -/
private lemma pull_ofOpens_eq {s : Type*} {V : s → (F.obj i₀).Opens}
    (cY : UnitCocycle fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) (K : Over i₀)
    (g : ∀ a b, Γ((F.map K.hom ⁻¹ᵁ V a ⊓ F.map K.hom ⁻¹ᵁ V b : (F.obj K.left).Opens), ⊤))
    (hg_self) (hg_mul) (hg : ∀ a b, (πRes K (V a ⊓ V b)).appTop (g a b) = cY.valInf a b) :
    (UnitCocycle.ofOpens g hg_self hg_mul).pull (f' := fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι)
      (p := c.π.app K.left) (α := id) (p' := fun a ↦ πRes K (V a))
      (fun a ↦ πRes_comp_ι K (V a)) = cY := by
  ext Y a b f₁ f₂ h
  rw [UnitCocycle.pull_val, UnitCocycle.ofOpens_val, cY.val_eq_appTop_valInf]
  dsimp only [_root_.id]
  -- The map to `U a ⊓ U b` at the stage is the map to the preimage in the limit followed by the
  -- restricted projection.
  refine (congrArg (fun φ ↦ φ.appTop (g a b)) (eq_liftInf
    (U := fun a ↦ F.map K.hom ⁻¹ᵁ V a) (f₁ ≫ πRes K (V a))
    (f₂ ≫ πRes K (V b))
      (by rw [Category.assoc, Category.assoc, πRes_comp_ι, πRes_comp_ι, reassoc_of% h])
      (liftInf (U := fun a ↦ c.π.app i₀ ⁻¹ᵁ V a) f₁ f₂ h ≫ πRes K (V a ⊓ V b))
      ((Category.assoc _ _ _).trans ((congrArg _ (πRes_comp_ι K (V a ⊓ V b))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.π.app K.left)
          (liftInf_ι (U := fun a ↦ c.π.app i₀ ⁻¹ᵁ V a) f₁ f₂ h)).trans ((Category.assoc _ _ _).trans
            ((congrArg (f₁ ≫ ·) (πRes_comp_ι K (V a)).symm).trans
              (Category.assoc _ _ _).symm)))))))).symm.trans ?_
  exact congrArg (fun x ↦ (liftInf (U := fun a ↦ c.π.app i₀ ⁻¹ᵁ V a) f₁ f₂ h).appTop x) (hg a b)

variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)]
  [∀ i, QuasiSeparatedSpace (F.obj i)]

/-- Finitely many functions on preimages in the limit of quasi-compact opens of a stage `i₀` come
from one common stage over `i₀`. -/
private lemma exists_forall_appTop_πRes_eq (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀)))
    (v : ∀ x, Γ((c.π.app i₀ ⁻¹ᵁ A x : Scheme), ⊤)) :
    ∃ (j : Over i₀) (y : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤)),
      ∀ x, (πRes j (A x)).appTop (y x) = v x := by
  have key (x : κ) : ∃ (j : Over i₀) (y : Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤)),
      (πRes j (A x)).appTop y = v x := by
    have (j : Over i₀) : CompactSpace ((opensDiagram F i₀ (A x)).obj j) :=
      isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ (A x).is_open' (hA x))
    have (j : Over i₀) : QuasiSeparatedSpace ((opensDiagram F i₀ (A x)).obj j) :=
      (isQuasiSeparated_iff_quasiSeparatedSpace _ (F.map _ ⁻¹ᵁ _).is_open').mp
        (.of_quasiSeparatedSpace _)
    obtain ⟨j, y, hy⟩ := exists_appTop_π_eq_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (v x)
    exact ⟨j, y, hy.symm⟩
  choose j y hy using key
  obtain ⟨j₁, -, g, -⟩ :=
    IsCofiltered.wideCospan fun x ↦ (Over.homMk (j x).hom : j x ⟶ Over.mk (𝟙 i₀))
  refine ⟨j₁, fun x ↦ (stageRes (g x) (A x)).appTop (y x), fun x ↦ ?_⟩
  rw [← hy x, ← πRes_stageRes (g x), Scheme.Hom.comp_appTop]
  rfl

omit [∀ i, QuasiSeparatedSpace (F.obj i)] in
/-- Finitely many functions on quasi-compact opens of a stage which vanish on the limit vanish at
one common later stage. -/
private lemma exists_forall_appTop_stageRes_eq_zero (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) {j : Over i₀}
    (z : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤))
    (hz : ∀ x, (πRes (c := c) j (A x)).appTop (z x) = 0) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ x, (stageRes g (A x)).appTop (z x) = 0 := by
  have key (x : κ) : ∃ (K : Over i₀) (g : K ⟶ j), (stageRes g (A x)).appTop (z x) = 0 := by
    have : CompactSpace ((opensDiagram F i₀ (A x)).obj j) :=
      isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ (A x).is_open' (hA x))
    exact exists_appTop_map_eq_zero_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (z x) (hz x)
  choose K g hg using key
  obtain ⟨K', g', g'', hg''⟩ := IsCofiltered.wideCospan g
  refine ⟨K', g', fun x ↦ ?_⟩
  rw [← hg'' x, stageRes_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg x, map_zero]

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)]
  [∀ i, QuasiSeparatedSpace (F.obj i)] in
private lemma appTop_πRes_appTop_stageRes {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens)
    (x : Γ((F.map j.hom ⁻¹ᵁ A : Scheme), ⊤)) :
    (πRes (c := c) j' A).appTop ((stageRes g A).appTop x) = (πRes j A).appTop x := by
  rw [← πRes_stageRes g, Scheme.Hom.comp_appTop]
  rfl

omit [∀ i, QuasiSeparatedSpace (F.obj i)] in
/-- Functions at a stage that restrict on the limit to functions equal to `1` on the diagonals
`V a ⊓ V a` are equal to `1` there at a later stage. -/
private lemma exists_stageRes_diag_eq_one (hc : IsLimit c) {s : Type*} [Finite s]
    {V : s → (F.obj i₀).Opens}
    (hV : ∀ a, IsCompact ((V a ⊓ V a : (F.obj i₀).Opens) : Set (F.obj i₀)))
    {j : Over i₀} (h : ∀ a, Γ((F.map j.hom ⁻¹ᵁ (V a ⊓ V a) : Scheme), ⊤))
    (hh : ∀ a, (πRes (c := c) j (V a ⊓ V a)).appTop (h a) = 1) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ a, (stageRes g (V a ⊓ V a)).appTop (h a) = 1 := by
  obtain ⟨K, g, hg⟩ := exists_forall_appTop_stageRes_eq_zero hc hV (fun a ↦ h a - 1)
    fun a ↦ by rw [map_sub, map_one, hh, sub_self]
  exact ⟨K, g, fun a ↦ by simpa only [map_sub, map_one, sub_eq_zero] using hg a⟩

/-- Functions at a stage on the pairwise intersections `V a ⊓ V b` of finitely many affine opens,
whose restrictions to the limit satisfy the cocycle identity on triple intersections, satisfy it
at a later stage. -/
private lemma exists_stageRes_cocycle (hc : IsLimit c) {s : Type*} [Finite s]
    {V : s → (F.obj i₀).Opens} (hV : ∀ a, IsAffineOpen (V a)) {j : Over i₀}
    (h : ∀ a b, Γ((F.map j.hom ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤))
    (hh : ∀ a b d,
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _ (inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((πRes j (V a ⊓ V b)).appTop (h a b)) *
        (c.pt.homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((πRes j (V b ⊓ V d)).appTop (h b d)) =
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _
        (inf_le_inf_right _ inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((πRes j (V a ⊓ V d)).appTop (h a d))) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ a b d,
      ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((stageRes g (V a ⊓ V b)).appTop (h a b)) *
        ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right : V a ⊓ V b ⊓ V d ≤ _))).appTop
          ((stageRes g (V b ⊓ V d)).appTop (h b d)) =
      ((F.obj K.left).homOfLE (Scheme.Hom.preimage_mono _
        (inf_le_inf_right _ inf_le_left : V a ⊓ V b ⊓ V d ≤ _))).appTop
        ((stageRes g (V a ⊓ V d)).appTop (h a d)) := by
  have le₁ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V a ⊓ V b := inf_le_left
  have le₂ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V b ⊓ V d := inf_le_inf_right _ inf_le_right
  have le₃ (a b d : s) : V a ⊓ V b ⊓ V d ≤ V a ⊓ V d := inf_le_inf_right _ inf_le_left
  -- The defects of the cocycle identity vanish on the limit, hence at a later stage.
  obtain ⟨K, g, hg⟩ := exists_forall_appTop_stageRes_eq_zero hc
    (A := fun x : s × s × s ↦ V x.1 ⊓ V x.2.1 ⊓ V x.2.2)
    (fun x ↦ QuasiSeparatedSpace.inter_isCompact _ _ (V x.1 ⊓ V x.2.1).isOpen
      (QuasiSeparatedSpace.inter_isCompact _ _ (V x.1).isOpen (hV _).isCompact (V x.2.1).isOpen
        (hV _).isCompact) (V x.2.2).isOpen (hV _).isCompact)
    (fun x ↦ ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ inf_le_left)).appTop
          (h x.1 x.2.1) *
        ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_right))).appTop (h x.2.1 x.2.2) -
        ((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _
          (inf_le_inf_right _ inf_le_left))).appTop (h x.1 x.2.2))
    fun ⟨a, b, d⟩ ↦ by
      rw [map_sub, map_mul, appTop_πRes_appTop_homOfLE (le₁ a b d),
        appTop_πRes_appTop_homOfLE (le₂ a b d), appTop_πRes_appTop_homOfLE (le₃ a b d), hh,
        sub_self]
  refine ⟨K, g, fun a b d ↦ ?_⟩
  have h := hg (a, b, d)
  dsimp only at h
  rw [map_sub, map_mul, sub_eq_zero, ← appTop_homOfLE_appTop_stageRes (le₁ a b d),
    ← appTop_homOfLE_appTop_stageRes (le₂ a b d),
    ← appTop_homOfLE_appTop_stageRes (le₃ a b d)] at h
  exact h

/-- **Unit cocycles on the limit come from a finite stage.** A unit cocycle on the preimages in
the limit of a finite family of affine opens of a stage `i₀` is the pullback of a unit cocycle on
their preimages in some later stage. -/
private lemma exists_unitCocycle_pull_eq (hc : IsLimit c) {s : Type*} [Finite s]
    (V : s → (F.obj i₀).Opens) (hV : ∀ a, IsAffineOpen (V a))
    (cY : UnitCocycle fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) :
    ∃ (K : Over i₀) (d : UnitCocycle fun a ↦ (F.map K.hom ⁻¹ᵁ V a).ι),
      d.pull (f' := fun a ↦ (c.π.app i₀ ⁻¹ᵁ V a).ι) (p := c.π.app K.left) (α := id)
        (p' := fun a ↦ πRes K (V a)) (fun a ↦ πRes_comp_ι K (V a)) = cY := by
  have hc2 (a b : s) : IsCompact ((V a ⊓ V b : (F.obj i₀).Opens) : Set (F.obj i₀)) :=
    QuasiSeparatedSpace.inter_isCompact _ _ (V a).isOpen (hV a).isCompact (V b).isOpen
      (hV b).isCompact
  -- The transition functions of `cY`, as functions on the preimages of `V a ⊓ V b`.
  let v (a b : s) : Γ((c.π.app i₀ ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤) := cY.valInf a b
  -- They come from a stage `j₁`.
  obtain ⟨j₁, y, hy⟩ := exists_forall_appTop_πRes_eq hc (A := fun p : s × s ↦ V p.1 ⊓ V p.2)
    (fun p ↦ hc2 p.1 p.2) fun p ↦ v p.1 p.2
  let h₁ (a b : s) : Γ((F.map j₁.hom ⁻¹ᵁ (V a ⊓ V b) : Scheme), ⊤) := y (a, b)
  have hh₁ (a b : s) : (πRes j₁ (V a ⊓ V b)).appTop (h₁ a b) = v a b := hy (a, b)
  clear_value h₁
  -- At a later stage `K₁`, they are `1` on the diagonal; at a later stage `K`, they also
  -- satisfy the cocycle identity on triple intersections.
  obtain ⟨K₁, g₁, hs⟩ := exists_stageRes_diag_eq_one hc (fun a ↦ hc2 a a) (fun a ↦ h₁ a a)
    fun a ↦ (hh₁ a a).trans (cY.valInf_self a)
  let h₂ (a b : s) := (stageRes g₁ (V a ⊓ V b)).appTop (h₁ a b)
  obtain ⟨K, g₂, hm⟩ := exists_stageRes_cocycle hc hV h₂ fun a b d ↦ by
    simp only [h₂, appTop_πRes_appTop_stageRes, hh₁, v]
    exact cY.valInf_mul a b d
  refine ⟨K, UnitCocycle.ofOpens (fun a b ↦ (stageRes g₂ (V a ⊓ V b)).appTop (h₂ a b))
    (fun a ↦ ?_) hm, pull_ofOpens_eq cY K _ _ _ fun a b ↦ ?_⟩
  · exact (congrArg (stageRes g₂ (V a ⊓ V a)).appTop (hs a)).trans (map_one _)
  · exact (appTop_πRes_appTop_stageRes _ _ _).trans
      ((appTop_πRes_appTop_stageRes _ _ _).trans (hh₁ a b))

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
  obtain ⟨M, hM, ⟨eM⟩⟩ := d.exists_isInvertible_iso_twist (f := fK)
    (Scheme.zariskiTopology_le_fpqcTopology _ (Scheme.openCoverOfIsOpenCover _ _
      (hV.comap (F.map K.hom).base.hom)).mem_grothendieckTopology)
  -- The descent data of the pullback of `M` and of `L` are both the twist of that of `𝒪` by `cL`.
  let p' : ∀ a, (W a : Scheme) ⟶ (F.map K.hom ⁻¹ᵁ V a : Scheme) := fun a ↦ πRes K (V a)
  have w (a : s) : p' a ≫ fK (id a) = fY a ≫ c.π.app K.left := πRes_comp_ι K (V a)
  let unitIso : (qcohPseudofunctor.map (c.π.app K.left).op.toLoc).toFunctor.obj
      (𝟙_ (QuasicoherentSheaf (F.obj K.left))) ≅ 𝟙_ (QuasicoherentSheaf c.pt) :=
    CategoryTheory.ObjectProperty.isoMk _ (pullbackObjUnitIso (c.π.app K.left))
  let e : (qcohPseudofunctor.toDescentData fY).obj
      ((qcohPseudofunctor.map (c.π.app K.left).op.toLoc).toFunctor.obj M) ≅ E :=
    ((DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (f := fK) (f' := fY)
        (α := id) (p' := p') w).app M).symm ≪≫
      (DescentData.pullFunctor qcohPseudofunctor (f := fK) (f' := fY) (α := id) (p' := p')
        w).mapIso eM ≪≫
      UnitCocycle.pullFunctorObjTwistIso (f := fK) (f' := fY) (α := id) (p' := p') w d _ ≪≫
      (d.pull (f := fK) (f' := fY) (α := id) (p' := p') w).twistIso
        ((DescentData.toDescentDataCompPullFunctorIso qcohPseudofunctor (f := fK) (f' := fY)
          (α := id) (p' := p') w).app _ ≪≫ (qcohPseudofunctor.toDescentData fY).mapIso unitIso) ≪≫
      eqToIso (congrArg (fun d' ↦ d'.twist E') hd) ≪≫
      (UnitCocycle.isoTwistOfIso E E' τ _).symm
  let eY := (qcohPseudofunctor.fullyFaithfulToDescentData fY
    (Scheme.zariskiTopology_le_fpqcTopology _ (Scheme.openCoverOfIsOpenCover _ _
      (hV.comap (c.π.app i₀).base.hom)).mem_grothendieckTopology)).preimageIso e
  exact ⟨K.left, ⟨M.obj, hM⟩, ⟨CategoryTheory.ObjectProperty.isoMk _
    ((CategoryTheory.ObjectProperty.ι _).mapIso eY)⟩⟩

end CategoryTheory.Limits.IsLimit
