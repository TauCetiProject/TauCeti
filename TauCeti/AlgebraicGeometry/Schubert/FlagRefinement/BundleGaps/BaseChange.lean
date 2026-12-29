/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Product
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Comap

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

For antitone quotient ranks bounded by the rank of `E` along `g`,
`flagFamilyGapPullbackFlagBundleHom` compares the flag bundles of a successive quotient
over `h`, for any list of ranks in the gap. For sections with matching kernels as above,
`flagBundleComap_pullbackFlagBundleHom_flagGapLift` says that insertion commutes with base
change for a strictly increasing choice of retained steps in an antitone rank list,
with `E` of constant rank and the retained ranks bounded by that rank.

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

/-- On the successive quotients `V / U`, the comparison of sequences is the isomorphism of
subquotients induced by `φ`. -/
@[simp]
theorem flagGapShortComplexPullbackIso_hom_τ₃ :
    (flagGapShortComplexPullbackIso hE hE' H hp hb t).hom.τ₃ =
      ((isPullbackAlong_flagGapLower hE hE' H t _ _).subquotientIso
        (Scheme.Hom.isPullbackAlong_flagGapUpper H t)
        (E.flagGapLower_le_flagGapUpper hE F hF t _)).hom :=
  (rfl)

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

/-- The comparison of sequences for the families `F` and `F'` is the one for the corresponding
sections of the flag bundles of the pullbacks of `E`, `flagGapShortComplexPullbackIso`. -/
theorem flagFamilyGapShortComplexPullbackIso_def :
    have hg := (reassoc_of% hF) (E.obj.flagBundleToBase p)
    E.flagFamilyGapShortComplexPullbackIso h hF hE hE' hp hb t =
      flagGapShortComplexPullbackIso (E := (pullbackFixedRank _ E hE).obj)
        (E' := (pullbackFixedRank _ E hE').obj)
        (φ := (Scheme.Modules.pullbackComp h _ ≪≫ pullbackCongr hg).app E.obj)
        (FixedRank.rank_apply _) (FixedRank.rank_apply _)
        (Scheme.Hom.isPullbackAlong_flagKernelData h hg rfl rfl hF) hp hb t :=
  (rfl)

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

variable {k : ℕ} (r : Fin k → ℕ)

local notation "targetRank" => fun x ↦ Eq.trans
  (congrArg (fun G ↦ E.rank ((G ≫ E.obj.flagBundleToBase _) x)) (Eq.symm hF)) (hE (h x))

/-- **Base change of the flag bundle of a successive quotient.** For `F' = h ≫ F`, with `E` of
constant rank along `F`, the morphism over `h` from the flag bundle of the successive
quotient of `F'` in gap `t` to that of `F`. It is the isomorphism induced by
`flagFamilyGapPullbackIso` followed by the base change map along `h`. -/
def flagFamilyGapPullbackFlagBundleHom :
    (E.flagFamilyGapBundle F' targetRank hp hb t).obj.flagBundle r ⟶
      (E.flagFamilyGapBundle F hE hp hb t).obj.flagBundle r :=
  (E.flagFamilyGapPullbackIso h hF hE targetRank hp hb t).hom.flagBundleComap r ≫
    h.pullbackFlagBundleHom _ r

/-- The base change map of the flag bundle of a successive quotient is the composite of the
isomorphism of flag bundles induced by `flagFamilyGapPullbackIso` and the base change map
along `h`. -/
theorem flagFamilyGapPullbackFlagBundleHom_def :
    E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t r =
      (E.flagFamilyGapPullbackIso h hF hE targetRank hp hb t).hom.flagBundleComap r ≫
        h.pullbackFlagBundleHom _ r :=
  (rfl)

/-- For `F' = h ≫ F`, the flag bundle of the successive quotient of `F'` in gap `t` is the base
change along `h` of that of `F`. -/
theorem isPullback_flagFamilyGapPullbackFlagBundleHom :
    IsPullback ((E.flagFamilyGapBundle F' targetRank hp hb t).obj.flagBundleToBase r)
      (E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t r) h
      ((E.flagFamilyGapBundle F hE hp hb t).obj.flagBundleToBase r) := by
  rw [flagFamilyGapPullbackFlagBundleHom_def]
  exact h.isPullback_flagBundleComap_comp_pullbackFlagBundleHom r _

/-- The base change map of the flag bundle of a successive quotient lies over `h`. -/
@[reassoc (attr := simp)]
theorem flagFamilyGapPullbackFlagBundleHom_toBase :
    E.flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t r ≫
        (E.flagFamilyGapBundle F hE hp hb t).obj.flagBundleToBase r =
      (E.flagFamilyGapBundle F' targetRank hp hb t).obj.flagBundleToBase r ≫ h :=
  (E.isPullback_flagFamilyGapPullbackFlagBundleHom h hF hE hp hb t r).w.symm

end Family

section Lift

variable {n : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
  {E : FiniteLocallyFreeSheaf X} (hE : ∀ x : X, E.rank x = N)
  {F : X ⟶ E.obj.flagBundle (q ∘ e)} {hF : F ≫ E.obj.flagBundleToBase (q ∘ e) = 𝟙 X}
  {g : Y ⟶ X} {E' : FiniteLocallyFreeSheaf Y}
  {F' : Y ⟶ E'.obj.flagBundle (q ∘ e)} {hF' : F' ≫ E'.obj.flagBundleToBase (q ∘ e) = 𝟙 Y}
  {φ : (Scheme.Modules.pullback g).obj E.obj ≅ E'.obj}
  (H : ∀ i, AffineSubmoduleData.IsPullbackAlong φ.hom (F.flagKernelData hF i)
    (F'.flagKernelData hF' i))
  (he : StrictMono e) (hq : Antitone q) (hb : ∀ i, q (e i) ≤ N)

local notation "hp" => hq.comp_monotone he.monotone

local notation "hE'" => fun y ↦ Eq.trans
  (congrArg (fun r : LocallyConstant Y ℕ ↦ r y)
    (rank_eq_of_iso (E := E') (F := Functor.obj (FiniteLocallyFreeSheaf.pullback g) E)
      (φ.symm ≪≫ eqToIso (Eq.symm (pullback_obj_obj g E)))))
  (Eq.trans (rank_pullback_apply g E y) (hE (g y)))

/-- **Inserting a flag of a successive quotient commutes with base change.** Let `E` have
constant rank and let `φ : g^* E ≅ E'` match the kernels of two flags `F` and `F'`. To
insert a flag of a successive quotient of `F'` and then map to the flag bundle of `E` is to map the
flag to the successive quotient of `F` and then insert it. -/
@[reassoc]
theorem flagBundleComap_pullbackFlagBundleHom_flagGapLift (s : Finset (Fin n)) (t : Fin (m + 1)) :
    Scheme.Modules.Hom.flagBundleComap (E := (E'.flagGapBundle hE' F' hF' hp hb t).obj)
        (E' := (Scheme.Modules.pullback g).obj (E.flagGapBundle hE F hF hp hb t).obj)
        (flagGapShortComplexPullbackIso hE hE' H hp hb t).hom.τ₃ (he.gapRanks s t q) ≫
      g.pullbackFlagBundleHom _ _ ≫ E.flagGapLift hE F hF he hq hb s t =
    E'.flagGapLift hE' F' hF' he hq hb s t ≫
      φ.hom.flagBundleComap _ ≫ g.pullbackFlagBundleHom E.obj _ := by
  refine g.flagBundle_hom_ext_of_affinePairs fun V U hVU ↦ ?_
  let ψ := (flagGapShortComplexPullbackIso hE hE' H hp hb t).hom.τ₃
  let B := (E.flagGapBundle hE F hF hp hb t).obj
  let B' := (E'.flagGapBundle hE' F' hF' hp hb t).obj
  -- Over `V` and `U`, the maps `f` and `b` of sections given by `φ` and `ψ` are base changes.
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ(E'.obj, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(E'.obj, V)
  let := Module.compHom Γ(B', V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(B', V)
  let f := g.appPullbackSectionsLEₗ E.obj φ.hom hVU fun _ ↦ rfl
  let b := g.appPullbackSectionsLEₗ B ψ hVU fun _ ↦ rfl
  have hf := g.appPullbackSectionsLEₗ_apply E.obj φ.hom hVU fun _ ↦ rfl
  have hbψ := g.appPullbackSectionsLEₗ_apply B ψ hVU fun _ ↦ rfl
  have hfc : IsBaseChange Γ(Y, V) f := g.isBaseChange_app_pullbackSectionsLE_of_isIso E.obj φ.hom
    U.property V.property hVU (fun _ ↦ rfl) f hf
  have hbc : IsBaseChange Γ(Y, V) b := g.isBaseChange_app_pullbackSectionsLE_of_isIso B ψ
    U.property V.property hVU (fun _ ↦ rfl) b hbψ
  -- The map `f` matches the retained kernels and the two bounds of the gap.
  have hk := (Nat.sub_add_cancel
    (Antitone.snoc_le_cons hp hb (fun _ ↦ Nat.zero_le _) (Nat.zero_le N) t)).symm
  have HU := isPullbackAlong_flagGapLower hE hE' H t hk hk
  have HV := Scheme.Hom.isPullbackAlong_flagGapUpper H t
  have h₀ (j) := ((H j).submodule_eq_span hVU).ge
  have h₁ := (HU.submodule_eq_span hVU).ge
  have h₂ := HV.submodule_eq_span hVU
  simp only [← hf] at h₀ h₁ h₂
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U U.property
  rw [g.flagBundleι_flagBundleComap_pullbackFlagBundleHom_assoc _ ψ hVU (fun _ ↦ rfl) hbc hbψ,
    flagBundleι_flagGapLift, flagBundleι_flagGapLift_assoc,
    g.flagBundleι_flagBundleComap_pullbackFlagBundleHom _ φ.hom hVU (fun _ ↦ rfl) hfc hf]
  -- Refining a flag over the two rings commutes with the change of chart along `f`.
  refine .trans ?_ (congrArg (_ ≫ ·) <|
    FlagRefinement.Gap.flagSchemeHom_comp_intrinsicFamilyEquiv_lift_assoc
      ((F.sectionsFlag hF U).gap he s t
        ((forall_rankAtStalk_sections_iff E (P := (· = N))).mpr hE U) hq hb) hfc
      (fun j ↦ by simpa only [GrassmannianFlag.toSubmodule_eqRec] using h₀ j) h₁ h₂.ge _)
  -- It remains to compare the sections of the successive quotients.
  refine IsBaseChange.flagSchemeHom_comp_comm_assoc _ hbc
    (isBaseChange_flagIntervalRestrict _ _ h₁ h₂) _ _ (fun z ↦ ?_) _
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hbψ]
  simp only [ψ, flagGapShortComplexPullbackIso_hom_τ₃]
  exact HU.subquotientIso_hom_app_flagIntervalSectionsEquiv_symm HV
    (E.flagGapLower_le_flagGapUpper hE F hF t hk) hVU hf z

end Lift

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
