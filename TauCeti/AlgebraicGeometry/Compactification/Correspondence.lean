/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Compactification.Product
public import TauCeti.AlgebraicGeometry.Compactification.Strict
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Compactifications of scheme correspondences

A correspondence on `X` over `S` is a scheme `C` with two maps `p₁ p₂ : C ⟶ X` over `S`, so with
a pair map `C ⟶ X ×_S X`. A compactification of it consists of a compactification `Xbar` of
`X`, and a scheme `Cbar` with a proper pair map `Cbar ⟶ Xbar ×_S Xbar` and an inclusion of `C`,
such that `C`, with its scheme structure, is the inverse image of `X ×_S X`. Then `Cbar`
compactifies `C`, its two projections to `Xbar` extend `p₁` and `p₂`, and a point of `Cbar` lies in
`C` exactly when both of its projections lie in `X`.

The compactifications of a correspondence form a category: a map is a pair of refinements, of
`Xbar` and of `Cbar`, commuting with the pair maps. A refinement of `Xbar` lifts to the
correspondence, the new `Cbar` being the pullback of the pair map along the square of the
refinement, and a strict refinement of `Cbar` gives a compactification with the same `Xbar`.
Exchanging the two factors of the pair map transposes a compactified correspondence, and
transposing twice gives it back.

Two compactified correspondences have a common refinement: its `Xbar` is the common refinement
of the two, and its `Cbar` is the closure of `C` in the fibre product over `S` of the two lifted
`Cbar`. In it `X` and `C` are scheme-theoretically dense, so maps out of it are unique. Hence the
compactifications of a correspondence form a cofiltered category, possibly empty.

## Main definitions

* `TauCeti.CorrespondenceCompactification p₁ p₂ hp`: the compactifications of the
  correspondence `(p₁, p₂)`, with their category structure.
* `TauCeti.CorrespondenceCompactification.source`: the compactification of `C` by `Cbar`.
* `TauCeti.CorrespondenceCompactification.refineSpace`,
  `TauCeti.CorrespondenceCompactification.refineSpaceHom`: the lift of a refinement of `Xbar`.
* `TauCeti.CorrespondenceCompactification.refineSource`,
  `TauCeti.CorrespondenceCompactification.refineSourceHom`: the compactification given by a
  strict refinement of `Cbar`.
* `TauCeti.CorrespondenceCompactification.transpose`: the transposed compactification of the
  transposed correspondence `(p₂, p₁)`.
* `TauCeti.CorrespondenceCompactification.homMk`: a map out of a compactified correspondence in
  which `C` is scheme-theoretically dense, from maps of `Xbar` and of `Cbar`.
* `TauCeti.CorrespondenceCompactification.commonRefinement`,
  `TauCeti.CorrespondenceCompactification.commonRefinementFst`,
  `TauCeti.CorrespondenceCompactification.commonRefinementSnd`: the common refinement of two
  compactified correspondences, with its maps to both.

## Main results

* `TauCeti.CorrespondenceCompactification.opensRange_j`: the interior of `Cbar` is the locus where
  both projections lie in `X`.
* `TauCeti.CorrespondenceCompactification.Hom.strict_source`: a map that is strict on `Xbar` is
  strict on `Cbar`.
* `TauCeti.CorrespondenceCompactification.isPullback_refineSpaceHom`: the lifted `Cbar` is the
  pullback of `Cbar` along the square of the refinement of `Xbar`.
* `TauCeti.CorrespondenceCompactification.transpose_transpose`: transposition is involutive.
* `TauCeti.CorrespondenceCompactification.hom_unique`: maps out of a compactified correspondence
  in which `X` and `C` are scheme-theoretically dense are unique.
* The instance `IsCofilteredOrEmpty (TauCeti.CorrespondenceCompactification p₁ p₂ hp)`: the
  compactifications of a correspondence form a cofiltered category, possibly empty.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 2.1.9 and
  Lemmas 2.1.12–2.1.13.
* The formalization in
  [TauCetiProject/TauCeti#55709](https://github.com/TauCetiProject/TauCeti/pull/55709)
  (commit `4c5550e`), which this file adapts.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti

/-- A compactification of the correspondence `(p₁, p₂)` from `C` to `X` over `S`, whose pair map
`C ⟶ X ×_S X` is `pullback.lift p₁ p₂ hp`. It consists of a compactification of `X`, and an
ambient scheme with a proper pair map to the fibre square of that compactification and an
inclusion of `C`, such that the square over the product compactification of `X ×_S X` is
cartesian: `C`, with its scheme structure, is the inverse image of `X ×_S X`. -/
@[ext]
structure CorrespondenceCompactification {C X S : Scheme.{u}} {f : X ⟶ S}
    (p₁ p₂ : C ⟶ X) (hp : p₁ ≫ f = p₂ ≫ f) where
  /-- The compactification of the space on which the correspondence acts. -/
  space : Compactification f
  /-- The ambient scheme of the compactified correspondence. -/
  ambient : Scheme.{u}
  /-- The pair map of the compactified correspondence. -/
  pairMap : ambient ⟶ pullback space.p space.p
  /-- The inclusion of the correspondence. -/
  j : C ⟶ ambient
  /-- The correspondence is the inverse image of `X ×_S X` under the pair map. -/
  isPullback : IsPullback (pullback.lift p₁ p₂ hp) j (space.prod space).j pairMap
  /-- The pair map is proper. -/
  isProper_pairMap : IsProper pairMap

namespace CorrespondenceCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}

attribute [instance] isProper_pairMap

section Basic

variable (A : CorrespondenceCompactification p₁ p₂ hp)

/-- The first projection of a compactified correspondence, which extends `p₁`. -/
noncomputable def fst : A.ambient ⟶ A.space.Xbar :=
  A.pairMap ≫ pullback.fst A.space.p A.space.p

/-- The second projection of a compactified correspondence, which extends `p₂`. -/
noncomputable def snd : A.ambient ⟶ A.space.Xbar :=
  A.pairMap ≫ pullback.snd A.space.p A.space.p

@[reassoc (attr := simp)]
theorem pairMap_fst : A.pairMap ≫ pullback.fst A.space.p A.space.p = A.fst :=
  (rfl)

@[reassoc (attr := simp)]
theorem pairMap_snd : A.pairMap ≫ pullback.snd A.space.p A.space.p = A.snd :=
  (rfl)

/-- The two projections agree over `S`. -/
@[reassoc]
theorem snd_p : A.snd ≫ A.space.p = A.fst ≫ A.space.p := by
  rw [← pairMap_snd, ← pairMap_fst, Category.assoc, Category.assoc, pullback.condition]

instance : IsProper A.fst := by
  rw [← pairMap_fst]
  infer_instance

instance : IsProper A.snd := by
  rw [← pairMap_snd]
  infer_instance

instance : IsOpenImmersion A.j :=
  MorphismProperty.of_isPullback A.isPullback inferInstance

instance : QuasiCompact A.j :=
  MorphismProperty.of_isPullback A.isPullback inferInstance

/-- The first projection extends `p₁`. -/
@[reassoc (attr := simp)]
theorem j_fst : A.j ≫ A.fst = p₁ ≫ A.space.j := by
  rw [← pairMap_fst, ← Category.assoc, ← A.isPullback.w, Category.assoc,
    Compactification.prod_j_fst, pullback.lift_fst_assoc]

/-- The second projection extends `p₂`. -/
@[reassoc (attr := simp)]
theorem j_snd : A.j ≫ A.snd = p₂ ≫ A.space.j := by
  rw [← pairMap_snd, ← Category.assoc, ← A.isPullback.w, Category.assoc,
    Compactification.prod_j_snd, pullback.lift_snd_assoc]

/-- The compactification of `C` by the ambient scheme, over `S` through `p₁`. -/
-- The ambient scheme must compute to `A.ambient` in the types of maps of sources.
@[expose, implicit_reducible]
noncomputable def source : Compactification (p₁ ≫ f) :=
  Compactification.ofHom A.j (A.fst ≫ A.space.p) (by rw [A.j_fst_assoc, A.space.obj.ι_π])

@[simp]
theorem source_Xbar : A.source.Xbar = A.ambient :=
  rfl

@[simp]
theorem source_j : A.source.j = A.j :=
  rfl

@[simp]
theorem source_p : A.source.p = A.fst ≫ A.space.p :=
  rfl

/-- A point of the ambient scheme lies in the interior exactly when both of its projections lie
in the interior of the space. -/
theorem opensRange_j :
    A.j.opensRange = A.fst ⁻¹ᵁ A.space.j.opensRange ⊓ A.snd ⁻¹ᵁ A.space.j.opensRange := by
  rw [← Scheme.preimage_opensRange_of_isPullback A.isPullback, Compactification.prod_opensRange,
    Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pairMap_fst,
    pairMap_snd]

end Basic

/-- The pair map `C ⟶ X ×_S X` of a correspondence that has a compactification is proper. -/
theorem isProper_lift (A : CorrespondenceCompactification p₁ p₂ hp) :
    IsProper (pullback.lift p₁ p₂ hp) :=
  MorphismProperty.of_isPullback A.isPullback.flip inferInstance

/-- A map of compactifications of a correspondence: a refinement of the space and a refinement of
the source, whose maps of ambient schemes commute with the pair maps. -/
@[ext]
structure Hom (A B : CorrespondenceCompactification p₁ p₂ hp) where
  /-- The refinement of the space. -/
  space : A.space ⟶ B.space
  /-- The refinement of the source. -/
  source : A.source ⟶ B.source
  /-- The refinement of the ambient schemes commutes with the pair maps. -/
  w : source.hom.h ≫ B.pairMap = A.pairMap ≫ (Compactification.prodMap space space).hom.h

attribute [reassoc] Hom.w

noncomputable instance : Category (CorrespondenceCompactification p₁ p₂ hp) where
  Hom := Hom
  id A :=
    { space := 𝟙 A.space
      source := 𝟙 A.source
      w := by
        rw [Compactification.prodMap_id]
        -- Both identities are identities of schemes, of `A.ambient` and of the fibre square.
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  comp g k :=
    { space := g.space ≫ k.space
      source := g.source ≫ k.source
      w := by simp [k.w, g.w_assoc] }

section Hom

variable {A B D : CorrespondenceCompactification p₁ p₂ hp}

@[ext]
theorem hom_ext {g k : A ⟶ B} (hspace : g.space = k.space) (hsource : g.source = k.source) :
    g = k :=
  Hom.ext hspace hsource

@[simp]
theorem id_space (A : CorrespondenceCompactification p₁ p₂ hp) :
    Hom.space (𝟙 A) = 𝟙 A.space :=
  rfl

@[simp]
theorem id_source (A : CorrespondenceCompactification p₁ p₂ hp) :
    Hom.source (𝟙 A) = 𝟙 A.source :=
  rfl

@[simp]
theorem comp_space (g : A ⟶ B) (k : B ⟶ D) : (g ≫ k).space = g.space ≫ k.space :=
  rfl

@[simp]
theorem comp_source (g : A ⟶ B) (k : B ⟶ D) : (g ≫ k).source = g.source ≫ k.source :=
  rfl

/-- Refinement commutes with the first projection. -/
@[reassoc (attr := simp)]
theorem Hom.fst_comm (g : A ⟶ B) : g.source.hom.h ≫ B.fst = A.fst ≫ g.space.hom.h := by
  rw [← pairMap_fst, ← pairMap_fst, g.w_assoc, Compactification.prodMap_fst, Category.assoc]

/-- Refinement commutes with the second projection. -/
@[reassoc (attr := simp)]
theorem Hom.snd_comm (g : A ⟶ B) : g.source.hom.h ≫ B.snd = A.snd ≫ g.space.hom.h := by
  rw [← pairMap_snd, ← pairMap_snd, g.w_assoc, Compactification.prodMap_snd, Category.assoc]

/-- Pulling back an ideal along the first projection commutes with refinement. -/
theorem Hom.comap_fst (g : A ⟶ B) (I : B.space.Xbar.IdealSheafData) :
    (I.comap g.space.hom.h).comap A.fst = (I.comap B.fst).comap g.source.hom.h := by
  rw [← Scheme.IdealSheafData.comap_comp, ← g.fst_comm, Scheme.IdealSheafData.comap_comp]

/-- Pulling back an ideal along the second projection commutes with refinement. -/
theorem Hom.comap_snd (g : A ⟶ B) (I : B.space.Xbar.IdealSheafData) :
    (I.comap g.space.hom.h).comap A.snd = (I.comap B.snd).comap g.source.hom.h := by
  rw [← Scheme.IdealSheafData.comap_comp, ← g.snd_comm, Scheme.IdealSheafData.comap_comp]

/-- A refinement whose map of spaces is strict has a strict map of sources. -/
theorem Hom.strict_source (g : A ⟶ B) (hg : Compactification.strict f g.space) :
    Compactification.strict _ g.source := by
  rw [Compactification.strict_iff] at hg ⊢
  simp only [source_j, opensRange_j, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
    g.fst_comm, g.snd_comm]
  simp only [Scheme.Hom.comp_preimage, hg]

/-- Composites of refinements whose maps of spaces are strict have strict maps of spaces. -/
theorem strict_comp_space {g : A ⟶ B} {k : B ⟶ D} (hg : Compactification.strict f g.space)
    (hk : Compactification.strict f k.space) : Compactification.strict f (g ≫ k).space := by
  rw [comp_space]
  exact (Compactification.strict f).comp_mem _ _ hg hk

end Hom

section RefineSource

variable (A : CorrespondenceCompactification p₁ p₂ hp) {D : Compactification (p₁ ≫ f)}
  (g : D ⟶ A.source) (hg : Compactification.strict _ g)

/-- The compactified correspondence with the same space whose ambient scheme is a strict
refinement of the source. -/
-- The ambient scheme must compute to that of the refinement in the types of the maps below.
@[expose, implicit_reducible]
noncomputable def refineSource : CorrespondenceCompactification p₁ p₂ hp where
  space := A.space
  ambient := D.Xbar
  pairMap := g.hom.h ≫ A.pairMap
  j := D.j
  isPullback := by
    have h := (Compactification.strict_iff_isPullback g).mp hg
    rw [source_j] at h
    simpa using h.paste_horiz A.isPullback
  isProper_pairMap := inferInstance

@[simp]
theorem refineSource_space : (A.refineSource g hg).space = A.space :=
  rfl

@[simp]
theorem refineSource_ambient : (A.refineSource g hg).ambient = D.Xbar :=
  rfl

@[simp]
theorem refineSource_pairMap : (A.refineSource g hg).pairMap = g.hom.h ≫ A.pairMap :=
  rfl

@[simp]
theorem refineSource_j : (A.refineSource g hg).j = D.j :=
  rfl

@[simp]
theorem refineSource_fst : (A.refineSource g hg).fst = g.hom.h ≫ A.fst :=
  Category.assoc _ _ _

@[simp]
theorem refineSource_snd : (A.refineSource g hg).snd = g.hom.h ≫ A.snd :=
  Category.assoc _ _ _

/-- The map from the source refinement, the identity on the space. -/
noncomputable def refineSourceHom : A.refineSource g hg ⟶ A where
  space := 𝟙 A.space
  source := ObjectProperty.homMk
    { h := g.hom.h
      ι_h := by simp
      h_π := by simp }
  w := by
    dsimp only [refineSource_space]
    rw [Compactification.prodMap_id]
    -- The identity of the product compactification is the identity of the fibre square.
    exact (Category.comp_id _).symm

@[simp]
theorem refineSourceHom_space : (A.refineSourceHom g hg).space = 𝟙 A.space :=
  (rfl)

@[simp]
theorem refineSourceHom_source_h : (A.refineSourceHom g hg).source.hom.h = g.hom.h :=
  (rfl)

/-- The source of the source refinement along `g : D ⟶ A.source` is `D`, by the identity of the
ambient scheme. -/
noncomputable def refineSourceSourceIso : (A.refineSource g hg).source ≅ D :=
  Compactification.isoMk (Iso.refl _) (Category.comp_id _) (by
    rw [Iso.refl_hom, Category.id_comp, source_p, refineSource_fst, Category.assoc]
    exact g.hom.h_π.symm)

@[simp]
theorem refineSourceSourceIso_hom_hom_h : (A.refineSourceSourceIso g hg).hom.hom.h = 𝟙 D.Xbar := by
  simp [refineSourceSourceIso]

@[simp]
theorem refineSourceSourceIso_inv_hom_h : (A.refineSourceSourceIso g hg).inv.hom.h = 𝟙 D.Xbar := by
  simp [refineSourceSourceIso]

end RefineSource

section RefineSpace

variable (A : CorrespondenceCompactification p₁ p₂ hp) {D : Compactification f}
  (g : D ⟶ A.space)

/-- The inclusion of the correspondence followed by the pair map factors through the square of a
refinement `g` of the space, through the pair map of the correspondence to the fibre square of the
refined compactification. -/
theorem j_pairMap_eq_lift_comp_prodMap : A.j ≫ A.pairMap =
    (pullback.lift p₁ p₂ hp ≫ (D.prod D).j) ≫ (Compactification.prodMap g g).hom.h := by
  rw [← A.isPullback.w, Category.assoc, (Compactification.prodMap g g).hom.ι_h]

/-- The lift of a refinement of the space: the new ambient scheme is the pullback of the pair map
along the square of the refinement. -/
-- The space and the ambient scheme must compute in the types of the maps below.
@[expose, implicit_reducible]
noncomputable def refineSpace : CorrespondenceCompactification p₁ p₂ hp where
  space := D
  ambient := pullback A.pairMap (Compactification.prodMap g g).hom.h
  pairMap := pullback.snd _ _
  j := pullback.lift A.j _ (A.j_pairMap_eq_lift_comp_prodMap g)
  isPullback := IsPullback.of_bot
    (by simpa only [pullback.lift_fst, (Compactification.prodMap g g).hom.ι_h] using A.isPullback)
    (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback A.pairMap _).flip
  isProper_pairMap := inferInstance

@[simp]
theorem refineSpace_space : (A.refineSpace g).space = D :=
  rfl

@[simp]
theorem refineSpace_ambient :
    (A.refineSpace g).ambient = pullback A.pairMap (Compactification.prodMap g g).hom.h :=
  rfl

@[simp]
theorem refineSpace_pairMap :
    (A.refineSpace g).pairMap = pullback.snd A.pairMap (Compactification.prodMap g g).hom.h :=
  rfl

@[simp]
theorem refineSpace_j :
    (A.refineSpace g).j = pullback.lift A.j _ (A.j_pairMap_eq_lift_comp_prodMap g) :=
  rfl

@[simp]
theorem refineSpace_fst : (A.refineSpace g).fst =
    pullback.snd A.pairMap (Compactification.prodMap g g).hom.h ≫ pullback.fst D.p D.p :=
  (rfl)

@[simp]
theorem refineSpace_snd : (A.refineSpace g).snd =
    pullback.snd A.pairMap (Compactification.prodMap g g).hom.h ≫ pullback.snd D.p D.p :=
  (rfl)

/-- The map from the lift of a refinement `g` of the space, which is `g` on the space. -/
noncomputable def refineSpaceHom : A.refineSpace g ⟶ A where
  space := g
  source := ObjectProperty.homMk
    { h := pullback.fst _ _
      ι_h := by simp
      h_π := by
        simp only [source_p, refineSpace_fst, refineSpace_space, Category.assoc,
          ← pairMap_fst_assoc, pullback.condition_assoc, Compactification.prodMap_fst_assoc,
          g.hom.h_π] }
  w := pullback.condition

@[simp]
theorem refineSpaceHom_space : (A.refineSpaceHom g).space = g :=
  (rfl)

@[simp]
theorem refineSpaceHom_source_h :
    (A.refineSpaceHom g).source.hom.h =
      pullback.fst A.pairMap (Compactification.prodMap g g).hom.h :=
  (rfl)

/-- The ambient scheme of the lift of a refinement `g` of the space is the pullback of the ambient
scheme along the square of `g`. -/
theorem isPullback_refineSpaceHom :
    IsPullback (A.refineSpaceHom g).source.hom.h (A.refineSpace g).pairMap
      A.pairMap (Compactification.prodMap g g).hom.h := by
  rw [refineSpaceHom_source_h, refineSpace_pairMap]
  exact IsPullback.of_hasPullback _ _

end RefineSpace

section Transpose

variable (A : CorrespondenceCompactification p₁ p₂ hp)

/-- The transpose of a compactified correspondence: the same compactifications with the two
factors of the pair map exchanged, compactifying the transposed correspondence `(p₂, p₁)`. -/
-- The space and the ambient scheme must compute in the types of the transposed projections.
@[expose, implicit_reducible]
noncomputable def transpose : CorrespondenceCompactification p₂ p₁ hp.symm where
  space := A.space
  ambient := A.ambient
  pairMap := A.pairMap ≫ (pullbackSymmetry A.space.p A.space.p).hom
  j := A.j
  isPullback := by
    have h : pullback.lift p₂ p₁ hp.symm = pullback.lift p₁ p₂ hp ≫ (pullbackSymmetry f f).hom := by
      apply pullback.hom_ext <;> simp
    rw [h]
    refine A.isPullback.paste_horiz (IsPullback.of_horiz_isIso ⟨?_⟩)
    apply pullback.hom_ext <;> simp
  isProper_pairMap := inferInstance

@[simp]
theorem transpose_space : A.transpose.space = A.space :=
  rfl

@[simp]
theorem transpose_ambient : A.transpose.ambient = A.ambient :=
  rfl

@[simp]
theorem transpose_pairMap :
    A.transpose.pairMap = A.pairMap ≫ (pullbackSymmetry A.space.p A.space.p).hom :=
  rfl

@[simp]
theorem transpose_j : A.transpose.j = A.j :=
  rfl

@[simp]
theorem transpose_fst : A.transpose.fst = A.snd := by
  rw [← pairMap_snd, ← pairMap_fst, transpose_pairMap, Category.assoc]
  dsimp only [transpose_space]
  rw [pullbackSymmetry_hom_comp_fst]

@[simp]
theorem transpose_snd : A.transpose.snd = A.fst := by
  rw [← pairMap_snd, ← pairMap_fst, transpose_pairMap, Category.assoc]
  dsimp only [transpose_space]
  rw [pullbackSymmetry_hom_comp_snd]

/-- Transposing twice gives back the compactified correspondence. -/
@[simp]
theorem transpose_transpose : A.transpose.transpose = A := by
  -- Only the pair map changes, by the symmetry of the fibre square, which is an involution.
  refine CorrespondenceCompactification.ext rfl rfl (heq_of_eq ?_) HEq.rfl
  apply pullback.hom_ext <;> simp

end Transpose

section Dense

variable {A B : CorrespondenceCompactification p₁ p₂ hp}

instance [IsSchemeTheoreticallyDominant A.j] : IsSchemeTheoreticallyDominant A.source.j := by
  rw [source_j]
  infer_instance

/-- When `C` is scheme-theoretically dense in the ambient scheme of `A`, a map of the spaces and a
map of the sources form a map of compactified correspondences. -/
noncomputable def homMk [IsSchemeTheoreticallyDominant A.j] (t : A.space ⟶ B.space)
    (s : A.source ⟶ B.source) : A ⟶ B where
  space := t
  source := s
  w := by
    have hs : A.j ≫ s.hom.h = B.j := s.hom.ι_h
    have hp' : s.hom.h ≫ B.fst ≫ B.space.p = A.fst ≫ A.space.p := s.hom.h_π
    apply pullback.hom_ext <;>
      refine ext_of_isSchemeTheoreticallyDominant A.j B.space.p ?_ ?_ <;>
      simp only [Category.assoc, pairMap_fst, pairMap_snd, pairMap_fst_assoc, pairMap_snd_assoc,
        Compactification.prodMap_fst, Compactification.prodMap_snd, snd_p, t.hom.h_π, hp',
        reassoc_of% hs, j_fst, j_snd, j_fst_assoc, j_snd_assoc, t.hom.ι_h]

@[simp]
theorem homMk_space [IsSchemeTheoreticallyDominant A.j] (t : A.space ⟶ B.space)
    (s : A.source ⟶ B.source) : (homMk t s).space = t :=
  (rfl)

@[simp]
theorem homMk_source [IsSchemeTheoreticallyDominant A.j] (t : A.space ⟶ B.space)
    (s : A.source ⟶ B.source) : (homMk t s).source = s :=
  (rfl)

/-- Maps out of a compactified correspondence are unique when the interiors of its space and of
its ambient scheme are scheme-theoretically dense. -/
theorem hom_unique [IsSchemeTheoreticallyDominant A.space.j] [IsSchemeTheoreticallyDominant A.j]
    (g k : A ⟶ B) : g = k :=
  hom_ext (Compactification.hom_unique _ _) (Compactification.hom_unique _ _)

instance [IsSchemeTheoreticallyDominant A.space.j] [IsSchemeTheoreticallyDominant A.j] :
    Subsingleton (A ⟶ B) :=
  ⟨hom_unique⟩

end Dense

section CommonRefinement

variable (A₁ A₂ : CorrespondenceCompactification p₁ p₂ hp)

/-- The common refinement of two compactified correspondences. Its space is the common refinement
of the two spaces, to which both compactified correspondences are lifted by `refineSpace`. Its
ambient scheme is the common refinement of the sources of the two lifts, with the pair map of the
first lift. -/
-- The space and the ambient scheme must compute in the types of the maps below.
@[expose, implicit_reducible]
noncomputable def commonRefinement : CorrespondenceCompactification p₁ p₂ hp :=
  (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).refineSource
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source)
    (Compactification.strict_of_isDominant _)

@[simp]
theorem commonRefinement_space :
    (A₁.commonRefinement A₂).space = (Compactification.commonRefinement A₁.space A₂.space).obj :=
  rfl

@[simp]
theorem commonRefinement_ambient : (A₁.commonRefinement A₂).ambient =
    (Compactification.commonRefinement
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).obj.Xbar :=
  rfl

@[simp]
theorem commonRefinement_pairMap : (A₁.commonRefinement A₂).pairMap =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).pairMap :=
  rfl

@[simp]
theorem commonRefinement_j : (A₁.commonRefinement A₂).j =
    (Compactification.commonRefinement
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).obj.j :=
  rfl

@[simp]
theorem commonRefinement_fst : (A₁.commonRefinement A₂).fst =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).fst :=
  refineSource_fst _ _ _

@[simp]
theorem commonRefinement_snd : (A₁.commonRefinement A₂).snd =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).snd :=
  refineSource_snd _ _ _

instance : IsSchemeTheoreticallyDominant (A₁.commonRefinement A₂).space.j :=
  inferInstanceAs
    (IsSchemeTheoreticallyDominant (Compactification.commonRefinement A₁.space A₂.space).obj.j)

instance : IsSchemeTheoreticallyDominant (A₁.commonRefinement A₂).j := by
  rw [commonRefinement, refineSource_j]
  infer_instance

/-- The map from the common refinement to the first compactified correspondence. On the spaces it
is the first projection of the common refinement of the spaces; on the ambient schemes it is the
first projection of the common refinement of the sources of the two lifts, followed by the lift
of `A₁`. -/
noncomputable def commonRefinementFst : A₁.commonRefinement A₂ ⟶ A₁ :=
  homMk (Compactification.commonRefinementFst A₁.space A₂.space)
    ((refineSourceSourceIso _ _ _).hom ≫
      Compactification.commonRefinementFst
        (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
        (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source ≫
      (A₁.refineSpaceHom (Compactification.commonRefinementFst A₁.space A₂.space)).source)

/-- The map from the common refinement to the second compactified correspondence. On the spaces
it is the second projection of the common refinement of the spaces; on the ambient schemes it is
the second projection of the common refinement of the sources of the two lifts, followed by the
lift of `A₂`. -/
noncomputable def commonRefinementSnd : A₁.commonRefinement A₂ ⟶ A₂ :=
  homMk (Compactification.commonRefinementSnd A₁.space A₂.space)
    ((refineSourceSourceIso _ _ _).hom ≫
      Compactification.commonRefinementSnd
        (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
        (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source ≫
      (A₂.refineSpaceHom (Compactification.commonRefinementSnd A₁.space A₂.space)).source)

@[simp]
theorem commonRefinementFst_space : (A₁.commonRefinementFst A₂).space =
    Compactification.commonRefinementFst A₁.space A₂.space :=
  (rfl)

@[simp]
theorem commonRefinementSnd_space : (A₁.commonRefinementSnd A₂).space =
    Compactification.commonRefinementSnd A₁.space A₂.space :=
  (rfl)

@[simp]
theorem commonRefinementFst_source_h : (A₁.commonRefinementFst A₂).source.hom.h =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpaceHom
        (Compactification.commonRefinementFst A₁.space A₂.space)).source.hom.h := by
  simp [commonRefinementFst]

@[simp]
theorem commonRefinementSnd_source_h : (A₁.commonRefinementSnd A₂).source.hom.h =
    (Compactification.commonRefinementSnd
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₂.refineSpaceHom
        (Compactification.commonRefinementSnd A₁.space A₂.space)).source.hom.h := by
  simp [commonRefinementSnd]

/-- The map from the common refinement to the first compactified correspondence is strict on the
space. -/
theorem strict_commonRefinementFst_space :
    Compactification.strict f (A₁.commonRefinementFst A₂).space :=
  Compactification.strict_of_isDominant _

/-- The map from the common refinement to the second compactified correspondence is strict on the
space. -/
theorem strict_commonRefinementSnd_space :
    Compactification.strict f (A₁.commonRefinementSnd A₂).space :=
  Compactification.strict_of_isDominant _

end CommonRefinement

/-- The compactifications of a correspondence form a cofiltered category, possibly empty. -/
instance : IsCofilteredOrEmpty (CorrespondenceCompactification p₁ p₂ hp) where
  cone_objs A₁ A₂ := ⟨_, A₁.commonRefinementFst A₂, A₁.commonRefinementSnd A₂, trivial⟩
  cone_maps A _ _ _ := ⟨_, A.commonRefinementFst A, hom_unique _ _⟩

instance [Nonempty (CorrespondenceCompactification p₁ p₂ hp)] :
    IsCofiltered (CorrespondenceCompactification p₁ p₂ hp) where

end CorrespondenceCompactification

end TauCeti
