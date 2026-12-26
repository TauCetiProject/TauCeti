/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified

/-!
# Base change of the successive quotients of a flag

Let `E` be a finite locally free sheaf on a scheme `X` and let `F : T ⟶ E.flagBundle q` be a family
of flags over `g : T ⟶ X`, with `E` of constant rank along `g`. Let `U ≤ V` be the kernels in
`g^* E` on either side of a gap of `F`, where `U` is zero in the first gap and `V` is `g^* E` in the
last. For any morphism `h : T' ⟶ T`, the pullback along `h` of the short exact sequence
`0 ⟶ U ⟶ V ⟶ V / U ⟶ 0` is the corresponding sequence of `h ≫ F`, by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.flagFamilyGapShortComplexPullbackIso`. Its last
component is the isomorphism of successive quotients
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.flagFamilyGapPullbackIso`. The morphism `h` need
not be flat, because the quotients of `g^* E` by the kernels are locally free.

Every family `F` is the pullback along `F` of the universal flag on `E.flagBundle q`, the family
`𝟙 (E.flagBundle q)`. If `E` has constant rank along the whole flag bundle `E.flagBundle q ⟶ X`,
and not only along `g`, then `h = F` and `Category.comp_id F` give the comparison with the
universal flag.

The comparison of sequences is stated first for sections of the flag bundles of `E` and of a bundle
`E'` on another scheme, related by any isomorphism `g^* E ≅ E'` that matches their kernels
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.flagGapShortComplexPullbackIso`).

## Source

This is the compatibility with base change of the graded pieces in the refinement formula of
SGA 5, Exposé VII, §5, (5.1). For base change of the flag bundle itself see A. Grothendieck and
J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), (9.9.4.1), p. 398.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Module.Grassmannian TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open Modules

variable {X Y : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {n : ℕ} {q q' : Fin n → ℕ}

/-- If the kernels of a flag pull back to the kernels of another along an epimorphism `φ`, then so
do the kernels after each gap, including the whole module in the last gap. The two flags may have
different ranks. -/
theorem Hom.isPullbackAlong_flagGapUpper {F : X ⟶ E.flagBundle q}
    {hF : F ≫ E.flagBundleToBase q = 𝟙 X} {g : Y ⟶ X} {E' : Y.Modules} [E'.IsQuasicoherent]
    {F' : Y ⟶ E'.flagBundle q'} {hF' : F' ≫ E'.flagBundleToBase q' = 𝟙 Y}
    {φ : (Modules.pullback g).obj E ⟶ E'} [Epi φ]
    (H : ∀ i, AffineSubmoduleData.IsPullbackAlong φ (F.flagKernelData hF i)
      (F'.flagKernelData hF' i)) (t : Fin (n + 1)) :
    AffineSubmoduleData.IsPullbackAlong φ (F.flagGapUpper hF t) (F'.flagGapUpper hF' t) := by
  cases t using Fin.lastCases with
  | last => exact .of_eq_top (by simp) (by simp)
  | cast j => exact (H j).congr (by simp) (by simp)

end AlgebraicGeometry.Scheme

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} {m N : ℕ} {p : Fin m → ℕ}

/-- If the kernels of a flag pull back to the kernels of another along a morphism `φ`, then so do
the kernels before each gap, including zero in the first gap. The ambient bundles may have
different ranks, and so may the two flags. -/
theorem isPullbackAlong_flagGapLower {E : FiniteLocallyFreeSheaf X} (hE : ∀ x : X, E.rank x = N)
    {F : X ⟶ E.obj.flagBundle p} {hF : F ≫ E.obj.flagBundleToBase p = 𝟙 X} {g : Y ⟶ X}
    {E' : FiniteLocallyFreeSheaf Y} {N' : ℕ} (hE' : ∀ y : Y, E'.rank y = N') {p' : Fin m → ℕ}
    {F' : Y ⟶ E'.obj.flagBundle p'} {hF' : F' ≫ E'.obj.flagBundleToBase p' = 𝟙 Y}
    {φ : (Scheme.Modules.pullback g).obj E.obj ⟶ E'.obj}
    (H : ∀ i, AffineSubmoduleData.IsPullbackAlong φ (F.flagKernelData hF i)
      (F'.flagKernelData hF' i)) (t : Fin (m + 1)) {k k' : ℕ}
    (hk : Fin.cons (α := fun _ ↦ ℕ) N p t = k) (hk' : Fin.cons (α := fun _ ↦ ℕ) N' p' t = k') :
    AffineSubmoduleData.IsPullbackAlong φ (E.flagGapLower hE F hF t hk)
      (E'.flagGapLower hE' F' hF' t hk') := by
  cases t using Fin.cases with
  | zero => exact .of_eq_bot (by simp) (by simp)
  | succ j => exact (H j).congr (by simp) (by simp)

section Sequence

variable {E : FiniteLocallyFreeSheaf X} (hE : ∀ x : X, E.rank x = N)
  {F : X ⟶ E.obj.flagBundle p} {hF : F ≫ E.obj.flagBundleToBase p = 𝟙 X}
  {g : Y ⟶ X} {E' : FiniteLocallyFreeSheaf Y} (hE' : ∀ y : Y, E'.rank y = N)
  {F' : Y ⟶ E'.obj.flagBundle p} {hF' : F' ≫ E'.obj.flagBundleToBase p = 𝟙 Y}
  {φ : (Scheme.Modules.pullback g).obj E.obj ≅ E'.obj}
  (H : ∀ i, AffineSubmoduleData.IsPullbackAlong φ.hom (F.flagKernelData hF i)
    (F'.flagKernelData hF' i))
  (hp : Antitone p) (hb : ∀ i, p i ≤ N) (t : Fin (m + 1))

/-- **Pullback of the exact sequence of a gap.** If `φ : g^* E ≅ E'` identifies the pullbacks of
the kernels of `F` with those of `F'`, then the pullback of the sequence `U ⟶ V ⟶ V / U` of gap `t`
is the sequence `U' ⟶ V' ⟶ V' / U'`. This includes the two outside gaps. -/
def flagGapShortComplexPullbackIso :
    (E.flagGapShortComplex hE F hF hp hb t).map (Scheme.Modules.pullback g) ≅
      E'.flagGapShortComplex hE' F' hF' hp hb t :=
  let HU := isPullbackAlong_flagGapLower hE hE' H t _ _
  let HV := Scheme.Hom.isPullbackAlong_flagGapUpper H t
  let h := E.flagGapLower_le_flagGapUpper hE F hF t _
  ShortComplex.isoMk (asIso HU.sheafHom) (asIso HV.sheafHom) (HU.subquotientIso HV h)
    (HU.map_inclusion_sheafHom HV h).symm (HU.map_π_subquotientIso_hom HV h).symm

/-- On the kernels `V` after the gap, the comparison of sequences is induced by `φ`. This determines
the other two components, since `U ⟶ V` is a monomorphism and `V ⟶ V / U` an epimorphism. -/
@[reassoc (attr := simp)]
theorem flagGapShortComplexPullbackIso_hom_τ₂_ι :
    (flagGapShortComplexPullbackIso hE hE' H hp hb t).hom.τ₂ ≫ (F'.flagGapUpper hF' t).ι =
      (Scheme.Modules.pullback g).map (F.flagGapUpper hF t).ι ≫ φ.hom :=
  (Scheme.Hom.isPullbackAlong_flagGapUpper H t).sheafHom_ι

end Sequence

section Family

variable {T T' : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (h : T' ⟶ T) {F : T ⟶ E.obj.flagBundle p} {F' : T' ⟶ E.obj.flagBundle p} (hF : h ≫ F = F')
  (hE : ∀ x : T, E.rank ((F ≫ E.obj.flagBundleToBase p) x) = N)
  (hE' : ∀ x : T', E.rank ((F' ≫ E.obj.flagBundleToBase p) x) = N)
  (hp : Antitone p) (hb : ∀ i, p i ≤ N) (t : Fin (m + 1))

/-- **Base change of the exact sequence of a gap.** For a family of flags `F` on `T` and
`h : T' ⟶ T`, the pullback along `h` of the sequence `U ⟶ V ⟶ V / U` of gap `t` of `F` is the
sequence of the family `F' = h ≫ F`. -/
def flagFamilyGapShortComplexPullbackIso :
    (E.flagFamilyGapShortComplex F hE hp hb t).map (Scheme.Modules.pullback h) ≅
      E.flagFamilyGapShortComplex F' hE' hp hb t :=
  have hg := (reassoc_of% hF) (E.obj.flagBundleToBase p)
  -- The module underlying `pullbackFixedRank g E hE` is `g^* E`, by definition.
  flagGapShortComplexPullbackIso (E := (pullbackFixedRank _ E hE).obj)
    (E' := (pullbackFixedRank _ E hE').obj)
    (φ := (Scheme.Modules.pullbackComp h _ ≪≫ pullbackCongr hg).app E.obj)
    (FixedRank.rank_apply _) (FixedRank.rank_apply _)
    (Scheme.Hom.isPullbackAlong_flagKernelData h hg rfl rfl hF) hp hb t

/-- On the kernels `V` after the gap, the comparison of sequences is induced by the canonical
isomorphism of the pullbacks of `E`. This determines the other two components. -/
-- Not `simp` or `reassoc`: the middle objects agree only after unfolding `pullbackFixedRank`.
theorem flagFamilyGapShortComplexPullbackIso_hom_τ₂_ι :
    let g := F ≫ E.obj.flagBundleToBase p
    let g' := F' ≫ E.obj.flagBundleToBase p
    (E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t).hom.τ₂ ≫
        ((g'.flagBundleSection F' rfl).flagGapUpper (g'.flagBundleSection_toBase F' rfl) t).ι =
      (Scheme.Modules.pullback h).map
          ((g.flagBundleSection F rfl).flagGapUpper (g.flagBundleSection_toBase F rfl) t).ι ≫
        (Scheme.Modules.pullbackComp h g ≪≫
          pullbackCongr (by simp only [g, g', ← hF, Category.assoc])).hom.app E.obj :=
  have hg := (reassoc_of% hF) (E.obj.flagBundleToBase p)
  flagGapShortComplexPullbackIso_hom_τ₂_ι (E := (pullbackFixedRank _ E hE).obj)
    (E' := (pullbackFixedRank _ E hE').obj)
    (φ := (Scheme.Modules.pullbackComp h _ ≪≫ pullbackCongr hg).app E.obj)
    (FixedRank.rank_apply _) (FixedRank.rank_apply _)
    (Scheme.Hom.isPullbackAlong_flagKernelData h hg rfl rfl hF) hp hb t

/-- **Base change of the successive quotients of a flag.** For a family of flags `F` on `T` and
`h : T' ⟶ T`, the pullback along `h` of the successive quotient of `F` in gap `t` is the successive
quotient of the family `F' = h ≫ F`. It is the last component of
`flagFamilyGapShortComplexPullbackIso`. -/
def flagFamilyGapPullbackIso :
    (Scheme.Modules.pullback h).obj (E.flagFamilyGapBundle F hE hp hb t).obj ≅
      (E.flagFamilyGapBundle F' hE' hp hb t).obj :=
  ShortComplex.π₃.mapIso (E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t)

-- Not `simp`, which first replaces the maps `g` of the short complexes by the projections.
/-- The comparison of successive quotients is compatible with the projections `V ⟶ V / U`. -/
@[reassoc]
theorem map_g_flagFamilyGapPullbackIso_hom :
    (Scheme.Modules.pullback h).map (E.flagFamilyGapShortComplex F hE hp hb t).g ≫
        (E.flagFamilyGapPullbackIso h hF hE hE' hp hb t).hom =
      (E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t).hom.τ₂ ≫
        (E.flagFamilyGapShortComplex F' hE' hp hb t).g :=
  (E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t).hom.comm₂₃.symm

/-- The last component of the comparison of sequences is the comparison of successive quotients. -/
@[simp]
theorem flagFamilyGapShortComplexPullbackIso_hom_τ₃ :
    (E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t).hom.τ₃ =
      (E.flagFamilyGapPullbackIso h hF hE hE' hp hb t).hom :=
  (rfl)

end Family

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
