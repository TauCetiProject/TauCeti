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

A self-correspondence on `X` over `S` has a proper pair map to `X ×ₛ X`. A compactification
extends it over the square of a compactification of `X`, with the original correspondence
recovered by pullback. Pulling back the extended pair map lifts a refinement of the space to
a refinement of the correspondence.

## Reference

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 2.1.9 and
  Lemma 2.1.12.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace TauCeti

/-- A compactification of the scheme correspondence with pair map `p`. The pullback square
recovers its entire interior, including its scheme structure. -/
@[ext]
structure CorrespondenceCompactification {C X S : Scheme.{u}} {f : X ⟶ S}
    (p : C ⟶ pullback f f) where
  /-- The compactification of the space on which the correspondence acts. -/
  space : Compactification f
  /-- The ambient scheme of the correspondence. -/
  ambient : Scheme.{u}
  /-- The pair map extending the original correspondence. -/
  pairMap : ambient ⟶ pullback space.p space.p
  /-- The inclusion of the original correspondence. -/
  j : C ⟶ ambient
  isPullback : IsPullback p j (space.prod space).j pairMap
  isProper_pairMap : IsProper pairMap

namespace CorrespondenceCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p : C ⟶ pullback f f}

attribute [instance] isProper_pairMap

/-- The first projection of the compactified correspondence. -/
noncomputable abbrev fst (A : CorrespondenceCompactification p) : A.ambient ⟶ A.space.Xbar :=
  A.pairMap ≫ pullback.fst A.space.p A.space.p

/-- The second projection of the compactified correspondence. -/
noncomputable abbrev snd (A : CorrespondenceCompactification p) : A.ambient ⟶ A.space.Xbar :=
  A.pairMap ≫ pullback.snd A.space.p A.space.p

instance (A : CorrespondenceCompactification p) : IsOpenImmersion A.j :=
  MorphismProperty.of_isPullback A.isPullback inferInstance

instance (A : CorrespondenceCompactification p) : QuasiCompact A.j :=
  MorphismProperty.of_isPullback A.isPullback inferInstance

/-- The pair map on the interior of a compactified correspondence is proper. -/
theorem isProper_interior (A : CorrespondenceCompactification p) : IsProper p :=
  MorphismProperty.of_isPullback A.isPullback.flip inferInstance

/-- The first projection restricts to the first projection of the original correspondence. -/
@[reassoc (attr := simp)]
theorem j_fst (A : CorrespondenceCompactification p) :
    A.j ≫ A.fst = p ≫ pullback.fst f f ≫ A.space.j := by
  rw [← Category.assoc, ← A.isPullback.w, Category.assoc, Compactification.prod_j_fst]

/-- The second projection restricts to the second projection of the original correspondence. -/
@[reassoc (attr := simp)]
theorem j_snd (A : CorrespondenceCompactification p) :
    A.j ≫ A.snd = p ≫ pullback.snd f f ≫ A.space.j := by
  rw [← Category.assoc, ← A.isPullback.w, Category.assoc, Compactification.prod_j_snd]

/-- Forget the pair map, retaining the compactification of the source scheme. -/
noncomputable abbrev source (A : CorrespondenceCompactification p) :
    Compactification (p ≫ pullback.fst f f ≫ f) :=
  Compactification.ofHom A.j (A.fst ≫ A.space.p) (by
    rw [← Category.assoc, A.j_fst, Category.assoc, Category.assoc, A.space.obj.ι_π])

/-- A point of the ambient correspondence is in the interior exactly when both of its
projections lie in the interior of the space. -/
theorem opensRange_j (A : CorrespondenceCompactification p) :
    A.j.opensRange = A.fst ⁻¹ᵁ A.space.j.opensRange ⊓ A.snd ⁻¹ᵁ A.space.j.opensRange := by
  rw [← Scheme.preimage_opensRange_of_isPullback A.isPullback, Compactification.prod_opensRange,
    Scheme.Hom.preimage_inf]
  simp only [fst, snd, Scheme.Hom.comp_preimage]

/-- A map of compactifications of the same correspondence commutes with its pair maps and
fixes both interiors. -/
@[ext]
structure Hom (A B : CorrespondenceCompactification p) where
  /-- The map of compactifications of the space. -/
  space : A.space ⟶ B.space
  /-- The map of compactifications of the source. -/
  source : A.source ⟶ B.source
  w : source.hom.h ≫ B.pairMap =
    A.pairMap ≫ (Compactification.prodMap space space).hom.h

/-- Refinement commutes with the first projection. -/
@[reassoc (attr := simp)]
theorem Hom.fst_comm {A B : CorrespondenceCompactification p} (g : Hom A B) :
    g.source.hom.h ≫ B.fst = A.fst ≫ g.space.hom.h := by
  simp only [fst, Category.assoc, reassoc_of% g.w, Compactification.prodMap_fst]

/-- Refinement commutes with the second projection. -/
@[reassoc (attr := simp)]
theorem Hom.snd_comm {A B : CorrespondenceCompactification p} (g : Hom A B) :
    g.source.hom.h ≫ B.snd = A.snd ≫ g.space.hom.h := by
  simp only [snd, Category.assoc, reassoc_of% g.w, Compactification.prodMap_snd]

/-- Pulling back an ideal along the first projection commutes with refinement. -/
theorem Hom.comap_fst {A B : CorrespondenceCompactification p} (g : Hom A B)
    (I : B.space.Xbar.IdealSheafData) :
    (I.comap g.space.hom.h).comap A.fst = (I.comap B.fst).comap g.source.hom.h := by
  rw [← Scheme.IdealSheafData.comap_comp, ← g.fst_comm, Scheme.IdealSheafData.comap_comp]

/-- Pulling back an ideal along the second projection commutes with refinement. -/
theorem Hom.comap_snd {A B : CorrespondenceCompactification p} (g : Hom A B)
    (I : B.space.Xbar.IdealSheafData) :
    (I.comap g.space.hom.h).comap A.snd = (I.comap B.snd).comap g.source.hom.h := by
  rw [← Scheme.IdealSheafData.comap_comp, ← g.snd_comm, Scheme.IdealSheafData.comap_comp]

/-- Composition of maps of compactifications of a correspondence. -/
noncomputable def Hom.comp {A B D : CorrespondenceCompactification p} (g : Hom A B) (k : Hom B D) :
    Hom A D where
  space := g.space ≫ k.space
  source := g.source ≫ k.source
  w := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Factorisation.comp_h, Category.assoc,
      k.w, reassoc_of% g.w, Compactification.prodMap_comp]

@[simp]
theorem Hom.comp_space {A B D : CorrespondenceCompactification p}
    (g : Hom A B) (k : Hom B D) : (g.comp k).space = g.space ≫ k.space :=
  (rfl)

@[simp]
theorem Hom.comp_source {A B D : CorrespondenceCompactification p}
    (g : Hom A B) (k : Hom B D) : (g.comp k).source = g.source ≫ k.source :=
  (rfl)

/-- A refinement strict on the space is also strict on the source. -/
theorem Hom.strict_source {A B : CorrespondenceCompactification p} (g : Hom A B)
    (hg : Compactification.strict f g.space) :
    Compactification.strict _ g.source := by
  rw [Compactification.strict_iff] at hg ⊢
  have h : g.source.hom.h ⁻¹ᵁ B.j.opensRange = A.j.opensRange := by
    rw [A.opensRange_j, B.opensRange_j, Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, g.fst_comm, g.snd_comm]
    simp only [Scheme.Hom.comp_preimage, hg]
  exact h

/-- Refine the ambient source by a map that is an isomorphism above the original interior. -/
-- The ambient scheme must compute to the scheme of the given source refinement.
@[expose, implicit_reducible]
noncomputable def refineSource (A : CorrespondenceCompactification p)
    {D : Compactification (p ≫ pullback.fst f f ≫ f)} (g : D ⟶ A.source)
    (hg : Compactification.strict _ g) : CorrespondenceCompactification p where
  space := A.space
  ambient := D.Xbar
  pairMap := g.hom.h ≫ A.pairMap
  j := D.j
  isPullback := by
    simpa using ((Compactification.strict_iff_isPullback g).mp hg).paste_horiz A.isPullback
  isProper_pairMap := inferInstance

/-- The source refinement leaves the space fixed. -/
noncomputable def refineSourceHom (A : CorrespondenceCompactification p)
    {D : Compactification (p ≫ pullback.fst f f ≫ f)} (g : D ⟶ A.source)
    (hg : Compactification.strict _ g) : Hom (A.refineSource g hg) A where
  space := 𝟙 _
  source := ObjectProperty.homMk
    { h := g.hom.h
      ι_h := g.hom.ι_h
      h_π := by simp [source, refineSource, fst] }
  w := by
    simp only [refineSource, Compactification.prodMap_id]
    exact (Category.comp_id _).symm

@[simp]
theorem refineSourceHom_space (A : CorrespondenceCompactification p)
    {D : Compactification (p ≫ pullback.fst f f ≫ f)} (g : D ⟶ A.source)
    (hg : Compactification.strict _ g) : (A.refineSourceHom g hg).space = 𝟙 _ :=
  (rfl)

@[simp]
theorem refineSourceHom_source_h (A : CorrespondenceCompactification p)
    {D : Compactification (p ≫ pullback.fst f f ≫ f)} (g : D ⟶ A.source)
    (hg : Compactification.strict _ g) : (A.refineSourceHom g hg).source.hom.h = g.hom.h :=
  (rfl)

section RefineSpace

variable (A : CorrespondenceCompactification p) {D : Compactification f}
  (g : D ⟶ A.space)

/-- Lift a refinement of the space by pulling back the ambient pair map. -/
-- The space and ambient scheme must compute in the types of the refinement maps.
@[expose, implicit_reducible]
noncomputable def refineSpace : CorrespondenceCompactification p := by
  let k := (Compactification.prodMap g g).hom.h
  let jp : C ⟶ (D.prod D).Xbar := p ≫ (D.prod D).j
  have hj : (D.prod D).j ≫ k = (A.space.prod A.space).j :=
    (Compactification.prodMap g g).hom.ι_h
  have w : A.j ≫ A.pairMap = jp ≫ k := by
    rw [← A.isPullback.w]
    simp only [jp, Category.assoc, hj]
  exact
    { space := D
      ambient := pullback A.pairMap k
      pairMap := pullback.snd _ _
      j := pullback.lift A.j jp w
      isPullback := IsPullback.of_bot (by simpa only [pullback.lift_fst, hj] using A.isPullback)
        (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback A.pairMap k).flip
      isProper_pairMap := inferInstance }

@[simp]
theorem refineSpace_space : (A.refineSpace g).space = D :=
  (rfl)

/-- The refinement map of correspondences induced by `g`. -/
noncomputable def refineSpaceHom : Hom (A.refineSpace g) A where
  space := g
  source := ObjectProperty.homMk
    { h := pullback.fst _ _
      ι_h := by simp [refineSpace, source]
      h_π := by simp only [source, fst, refineSpace, pullback.condition_assoc,
        Category.assoc, Compactification.prodMap_fst_assoc, g.hom.h_π] }
  w := pullback.condition

@[simp]
theorem refineSpaceHom_space : (A.refineSpaceHom g).space = g :=
  (rfl)

/-- The square of ambient pair maps in a lifted refinement is cartesian. -/
theorem isPullback_refineSpaceHom :
    IsPullback (A.refineSpaceHom g).source.hom.h (A.refineSpace g).pairMap
      A.pairMap (Compactification.prodMap g g).hom.h :=
  IsPullback.of_hasPullback _ _

end RefineSpace

/-- Transpose a compactified correspondence by exchanging the two factors in each pair map. -/
-- The space and source are unchanged and must compute in the types of the two projections.
@[expose, implicit_reducible]
noncomputable def transpose (A : CorrespondenceCompactification p) :
    CorrespondenceCompactification (p ≫ (pullbackSymmetry f f).hom) where
  space := A.space
  ambient := A.ambient
  pairMap := A.pairMap ≫ (pullbackSymmetry A.space.p A.space.p).hom
  j := A.j
  isPullback := by
    refine A.isPullback.paste_horiz (IsPullback.of_horiz_isIso ⟨?_⟩)
    apply pullback.hom_ext <;> simp [Category.assoc]
  isProper_pairMap := inferInstance

@[simp]
theorem transpose_fst (A : CorrespondenceCompactification p) : A.transpose.fst = A.snd := by
  simp only [transpose, fst, snd, Category.assoc, pullbackSymmetry_hom_comp_fst]

@[simp]
theorem transpose_snd (A : CorrespondenceCompactification p) : A.transpose.snd = A.fst := by
  simp only [transpose, fst, snd, Category.assoc, pullbackSymmetry_hom_comp_snd]

/-- Transposing twice restores the pair map and all compactification data. -/
theorem transpose_transpose (A : CorrespondenceCompactification p) :
    HEq A.transpose.transpose A := by
  have hindex : (p ≫ (pullbackSymmetry f f).hom) ≫ (pullbackSymmetry f f).hom = p := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  have hpair : A.transpose.transpose.pairMap = A.pairMap := by
    apply pullback.hom_ext <;> simp [transpose, Category.assoc]
  have compare {q : C ⟶ pullback f f} (B : CorrespondenceCompactification q) (hq : q = p)
      (hs : B.space = A.space) (ha : B.ambient = A.ambient)
      (hm : HEq B.pairMap A.pairMap) (hj : HEq B.j A.j) : HEq B A := by
    subst q
    exact heq_of_eq (CorrespondenceCompactification.ext hs ha hm hj)
  exact compare A.transpose.transpose hindex rfl rfl (heq_of_eq hpair) HEq.rfl

end CorrespondenceCompactification

end TauCeti
