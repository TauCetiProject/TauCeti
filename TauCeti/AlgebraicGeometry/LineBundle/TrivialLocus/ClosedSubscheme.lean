/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Affine
import TauCeti.AlgebraicGeometry.Restrict

/-!
# The triviality locus of a line bundle is a closed subscheme

Let `π : X ⟶ S` be a proper flat morphism with geometrically integral fibres over a locally
Noetherian scheme, with a section `e`, and let `c` be the class of a line bundle on `X` that is
trivial along `e`. There is a largest closed subscheme of `S` over which `c` is trivial, and it
represents triviality of `c`: a morphism `t : T ⟶ S`, with `T` arbitrary and possibly nonreduced,
factors through it exactly when `c` is trivial on `X ×_S T`
(`TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus_le_ker_iff`). Its formation therefore
commutes with base change, and its underlying set is the set of points `s` of `S` such that `c` is
trivial on the fibre `X_s`. That set is closed by semicontinuity, as proved in
`TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Basic`; what is added here is the scheme
structure, which sees infinitesimal thickenings of the locus. This is what is needed to construct
closed subgroup schemes such as the kernel `K(L)` of the Mumford map, whose group law has to be
checked on nonreduced test schemes.

The subscheme is encoded by its ideal sheaf `c.trivialLocus π`, and "`t` factors through the
closed subscheme of `J`" by the inclusion `J ≤ t.ker` of ideal sheaves.

Over an affine open `Spec R` of the base, the group `H⁰` of a line bundle on `X` is corepresented
by a finitely generated `R`-module `Q`: it is `Hom_R(Q, A)` after base change to an `R`-algebra `A`.
The locus is cut out by the annihilators of `Q` and of the corresponding module for the dual
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_ideal_pullback_mk_eq_one_iff_le_ker`). These
ideals are characterized by their universal property, so they are compatible with localization and
glue to an ideal sheaf on `S`. The class `c` is trivial over the inverse image of each affine open
in the closed subscheme, and hence over the whole of it, because `c` is trivial along `e`: the
local trivializations can be normalized along `e`, and then they agree on overlaps.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus c π`: the ideal sheaf on `S` of the
  triviality locus of `c`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus_le_ker_iff_of_isPullback` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus_le_ker_iff`: the triviality locus
  represents the triviality of `c` after base change.
* `TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus_le_iff` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fst_subschemeι_trivialLocus_eq_one`: the
  locus is the largest closed subscheme over which `c` is trivial.
* `TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus_eq_bot_iff`: the locus is all of `S`
  exactly when `c` is trivial.
* `TauCeti.AlgebraicGeometry.LineBundleClass.comap_trivialLocus`: the formation of the locus
  commutes with arbitrary base change.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mem_support_trivialLocus_iff`: the points of the locus
  are those over whose fibre `c` is trivial.

## References

* D. Mumford, *Abelian Varieties*, §10: the maximal closed subscheme over which a line bundle is
  trivial, and §5 for the complex computing the cohomology of the fibres.
* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6, for the module corepresenting
  `H⁰`.
* B. Edixhoven, G. van der Geer and B. Moonen, *Abelian Varieties*, Chapter II.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X S : Scheme.{u}}

/-- The **triviality locus** of a line-bundle class `c` on `X`, for a morphism `π : X ⟶ S`: the
ideal sheaf on `S` which is the infimum of the ideals of the closed subschemes `Z` of `S` such that
`c` is trivial on `X ×_S Z`. -/
def trivialLocus (c : LineBundleClass X) (π : X ⟶ S) : S.IdealSheafData :=
  sInf {J | pullback (Limits.pullback.fst π J.subschemeι) c = 1}

/-- The ideal sheaf of the triviality locus is the infimum of those of the closed subschemes over
which `c` is trivial. -/
theorem trivialLocus_def (c : LineBundleClass X) (π : X ⟶ S) :
    c.trivialLocus π = sInf {J | pullback (Limits.pullback.fst π J.subschemeι) c = 1} :=
  (rfl)

/-- The triviality locus contains every closed subscheme over which `c` is trivial. -/
theorem trivialLocus_le {c : LineBundleClass X} {π : X ⟶ S} {J : S.IdealSheafData}
    (hJ : pullback (Limits.pullback.fst π J.subschemeι) c = 1) : c.trivialLocus π ≤ J :=
  sInf_le hJ

/-- The triviality locus of the trivial class is the whole base. -/
@[simp]
theorem trivialLocus_one (π : X ⟶ S) : (1 : LineBundleClass X).trivialLocus π = ⊥ :=
  le_bot_iff.1 (trivialLocus_le (pullback_one _))

/-- A class and its inverse have the same triviality locus. -/
@[simp]
theorem trivialLocus_inv (c : LineBundleClass X) (π : X ⟶ S) :
    c⁻¹.trivialLocus π = c.trivialLocus π := by
  simp only [trivialLocus_def, pullback_inv, inv_eq_one]

/-- Over an affine open `U` of the base, triviality after base change is the vanishing of an ideal
of `Γ(S, U)`. -/
private theorem exists_ideal_pullback_eq_one_iff_le_ker [IsLocallyNoetherian S] (π : X ⟶ S)
    [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X) (hec : pullback e c = 1) (U : S.affineOpens) :
    ∃ I : Ideal Γ(S, U), ∀ {A : CommRingCat.{u}} {φ : Γ(S, U) ⟶ A} {Y : Scheme.{u}} {g : Y ⟶ X}
      {q : Y ⟶ Spec A}, IsPullback g q π (Spec.map φ ≫ U.property.fromSpec) →
        (pullback g c = 1 ↔ I ≤ RingHom.ker φ.hom) := by
  have : IsNoetherianRing Γ(S, U.val) := IsLocallyNoetherian.component_noetherian U
  let := π.preimageOverAffineOpen U.property
  have H : IsPullback (π ⁻¹ᵁ U.val).ι ((π ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val)))
      π U.property.fromSpec := by
    rw [π.preimageOverAffineOpen_over U.property]
    exact IsAffineOpen.isPullback_morphismRestrict_isoSpec π U.property
  have : IsProper ((π ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H ‹_›
  have : Flat ((π ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral ((π ⁻¹ᵁ U.val).toScheme ↘ Spec (.of Γ(S, U.val))) :=
    MorphismProperty.of_isPullback H ‹_›
  obtain ⟨L, hL⟩ := mk_surjective (pullback (π ⁻¹ᵁ U.val).ι c)
  obtain ⟨e', he', hec'⟩ := exists_comp_eq_id_pullback_eq_one_of_isPullback he hec H
  obtain ⟨I, hI⟩ := L.exists_ideal_pullback_mk_eq_one_iff_le_ker he' (hL ▸ hec')
  refine ⟨I, fun {A φ Y g q} H' ↦ ?_⟩
  have H'' := IsPullback.of_right (h₁₁ := H.lift g (q ≫ Spec.map φ) (by rw [H'.w, Category.assoc]))
    (by rwa [H.lift_fst]) (H.lift_snd _ _ _) H
  rw [← hI (A := A) (φ := φ.hom) H'', hL, pullback_comp, H.lift_fst]

/-- The ideals of `exists_ideal_pullback_eq_one_iff_le_ker` over the affine opens of the base form
an ideal sheaf. -/
private theorem exists_idealSheafData_pullback_eq_one_iff_le_ker [IsLocallyNoetherian S] (π : X ⟶ S)
    [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X) (hec : pullback e c = 1) :
    ∃ J : S.IdealSheafData, ∀ (U : S.affineOpens) {A : CommRingCat.{u}} {φ : Γ(S, U) ⟶ A}
      {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec A},
      IsPullback g q π (Spec.map φ ≫ U.property.fromSpec) →
        (pullback g c = 1 ↔ J.ideal U ≤ RingHom.ker φ.hom) := by
  choose I hI using exists_ideal_pullback_eq_one_iff_le_ker π he c hec
  refine ⟨{ ideal := I, map_ideal_basicOpen := fun U f ↦ ?_ }, hI⟩
  -- Both ideals of `Γ(S, D(f))` vanish in the same algebras.
  let V := S.affineBasicOpen f
  let res : Γ(S, U) ⟶ Γ(S, V) := S.presheaf.map (homOfLE (S.basicOpen_le f)).op
  have key {A : CommRingCat.{u}} (φ : Γ(S, V) ⟶ A) :
      (I U).map res.hom ≤ RingHom.ker φ.hom ↔ I V ≤ RingHom.ker φ.hom := by
    obtain ⟨Y, g, q, H⟩ : ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (q : Y ⟶ Spec A),
        IsPullback g q π (Spec.map φ ≫ V.property.fromSpec) :=
      ⟨_, _, _, .of_hasPullback _ _⟩
    have hφ : Spec.map φ ≫ V.property.fromSpec = Spec.map (res ≫ φ) ≫ U.property.fromSpec := by
      rw [Spec.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·) (U.property.map_fromSpec V.property _).symm
    rw [← hI V H, Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← CommRingCat.hom_comp]
    exact (hI U (hφ ▸ H)).symm
  have hq (K : Ideal Γ(S, V)) :
      RingHom.ker (CommRingCat.ofHom (Ideal.Quotient.mk K)).hom = K := K.mk_ker
  exact le_antisymm (((key _).2 (hq _).ge).trans (hq _).le)
    (((key _).1 (hq _).ge).trans (hq _).le)

/-- For the ideal sheaf `J` of `exists_idealSheafData_pullback_eq_one_iff_le_ker`, the class `c` is
trivial over the closed subscheme of `J`. -/
private theorem pullback_fst_subschemeι_eq_one [IsLocallyNoetherian S] (π : X ⟶ S)
    [IsProper π] [Flat π] [GeometricallyIntegral π] {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X) (hec : pullback e c = 1) (J : S.IdealSheafData)
    (hJ : ∀ (U : S.affineOpens) {A : CommRingCat.{u}} {φ : Γ(S, U) ⟶ A}
      {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec A},
      IsPullback g q π (Spec.map φ ≫ U.property.fromSpec) →
        (pullback g c = 1 ↔ J.ideal U ≤ RingHom.ker φ.hom)) :
    pullback (Limits.pullback.fst π J.subschemeι) c = 1 := by
  let i := J.subschemeι
  let q := Limits.pullback.snd π i
  have H : IsPullback (Limits.pullback.fst π i) q π i := IsPullback.of_hasPullback π i
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have : IsProper q := MorphismProperty.of_isPullback H ‹_›
  have : Flat q := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback H ‹_›
  -- `q_* 𝒪 = 𝒪`, so triviality can be checked over the members of an affine open cover.
  have hq (V : J.subscheme.Opens) : Function.Surjective (q.app V) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (q.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V)).surjective
  obtain ⟨e', he', hec'⟩ := exists_comp_eq_id_pullback_eq_one_of_isPullback he hec H
  refine eq_one_of_pullback_ι_eq_one he' hq _ (fun U : S.affineOpens ↦ i ⁻¹ᵁ U) ?_ (fun U ↦ ?_) hec'
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · have hV : IsAffineOpen (i ⁻¹ᵁ U) := U.property.preimage i
    have h := (hV.isPullback_morphismRestrict_isoSpec q).paste_horiz H
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec i U.property hV le_rfl] at h
    rw [pullback_comp, hJ U h, Scheme.Hom.appLE_eq_app, J.ker_subschemeι_app]

variable [IsLocallyNoetherian S] {π : X ⟶ S} [IsProper π] [Flat π] [GeometricallyIntegral π]
  {e : S ⟶ X}

/-- **The triviality locus represents triviality.** Let `π : X ⟶ S` be proper, flat and
geometrically integral over a locally Noetherian scheme, with a section `e`, and let `c` be a
line-bundle class on `X` trivial along `e`. A morphism `t : T ⟶ S` factors through the closed
subscheme `c.trivialLocus π` if and only if `c` is trivial on the base change `X ×_S T`. -/
theorem trivialLocus_le_ker_iff_of_isPullback (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hec : pullback e c = 1) {T Y : Scheme.{u}} {t : T ⟶ S} {g : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback g q π t) : c.trivialLocus π ≤ t.ker ↔ pullback g c = 1 := by
  obtain ⟨J, hJ⟩ := exists_idealSheafData_pullback_eq_one_iff_le_ker π he c hec
  have hcJ := pullback_fst_subschemeι_eq_one π he c hec J hJ
  -- `J` lies in the kernel of every base map over which `c` is trivial, as one checks on charts.
  have hle {T Y : Scheme.{u}} {t : T ⟶ S} {g : Y ⟶ X} {q : Y ⟶ T} (H : IsPullback g q π t)
      (h : pullback g c = 1) : J ≤ t.ker := by
    have ht : pullback (Limits.pullback.fst π t) c = 1 := by
      rw [← H.lift_fst _ _ Limits.pullback.condition, ← pullback_comp, h, pullback_one]
    refine (J.le_ker_iff t).2 fun U V hVU ↦ ?_
    have hV := IsAffineOpen.SpecMap_appLE_fromSpec t U.property V.property hVU
    exact (hJ U (IsPullback.of_hasPullback π _)).1 (pullback_eq_one_of_comp_eq ht
      ((Limits.pullback.condition.trans (congrArg (_ ≫ ·) hV)).trans (Category.assoc _ _ _).symm))
  have hJc : c.trivialLocus π = J := by
    refine le_antisymm (sInf_le hcJ) (le_sInf fun K hK ↦ ?_)
    exact (hle (IsPullback.of_hasPullback π K.subschemeι) hK).trans K.ker_subschemeι.le
  rw [hJc]
  refine ⟨fun h ↦ ?_, hle H⟩
  exact pullback_eq_one_of_comp_eq hcJ
    (x := q ≫ IsClosedImmersion.lift J.subschemeι t (J.ker_subschemeι.trans_le h))
    (by rw [Category.assoc, IsClosedImmersion.lift_fac, H.w])

/-- **The triviality locus represents triviality**, for the canonical pullback: a morphism
`t : T ⟶ S` factors through the closed subscheme `c.trivialLocus π` if and only if `c` is trivial
on `X ×_S T`. -/
theorem trivialLocus_le_ker_iff (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hec : pullback e c = 1) {T : Scheme.{u}} (t : T ⟶ S) :
    c.trivialLocus π ≤ t.ker ↔ pullback (Limits.pullback.fst π t) c = 1 :=
  trivialLocus_le_ker_iff_of_isPullback he c hec (.of_hasPullback π t)

/-- **The triviality locus is the largest closed subscheme over which `c` is trivial**: `c` is
trivial over the closed subscheme of an ideal sheaf `J` if and only if that subscheme is contained
in the triviality locus. -/
theorem trivialLocus_le_iff (he : e ≫ π = 𝟙 S) (c : LineBundleClass X) (hec : pullback e c = 1)
    {J : S.IdealSheafData} :
    c.trivialLocus π ≤ J ↔ pullback (Limits.pullback.fst π J.subschemeι) c = 1 := by
  rw [← trivialLocus_le_ker_iff he c hec, J.ker_subschemeι]

/-- The class `c` is trivial over its triviality locus. -/
theorem pullback_fst_subschemeι_trivialLocus_eq_one (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hec : pullback e c = 1) :
    pullback (Limits.pullback.fst π (c.trivialLocus π).subschemeι) c = 1 :=
  (trivialLocus_le_iff he c hec).1 le_rfl

/-- The triviality locus of `c` is all of `S` exactly when `c` is trivial. -/
theorem trivialLocus_eq_bot_iff (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hec : pullback e c = 1) : c.trivialLocus π = ⊥ ↔ c = 1 := by
  rw [← le_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 S),
    trivialLocus_le_ker_iff_of_isPullback he c hec (.id_horiz π), pullback_id]

/-- **The triviality locus commutes with base change**: its inverse image along a morphism
`t : T ⟶ S`, with `T` arbitrary, is the triviality locus of the pullback of `c` to `X ×_S T`. -/
theorem comap_trivialLocus (he : e ≫ π = 𝟙 S) (c : LineBundleClass X) (hec : pullback e c = 1)
    {T Y : Scheme.{u}} {t : T ⟶ S} {g : Y ⟶ X} {q : Y ⟶ T} (H : IsPullback g q π t) :
    (c.trivialLocus π).comap t = (pullback g c).trivialLocus q := by
  -- A closed subscheme `K` of `T` lies over the locus of `S` exactly when `c` is trivial on it.
  have key (K : T.IdealSheafData) : (c.trivialLocus π).comap t ≤ K ↔
      pullback (Limits.pullback.fst q K.subschemeι) (pullback g c) = 1 := by
    rw [pullback_comp, ← trivialLocus_le_ker_iff_of_isPullback he c hec
        ((IsPullback.of_hasPullback q K.subschemeι).flip.paste_vert H.flip).flip,
      ← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.le_map_iff_comap_le,
      K.ker_subschemeι]
  exact le_antisymm (le_sInf fun K hK ↦ (key K).2 hK) (trivialLocus_le ((key _).1 le_rfl))

/-- **The points of the triviality locus** are the points `s` of `S` such that `c` is trivial on the
fibre of `X` over `s`. -/
theorem mem_support_trivialLocus_iff (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hec : pullback e c = 1) {s : S} :
    s ∈ (c.trivialLocus π).support ↔ pullback (π.fiberι s) c = 1 := by
  rw [← Scheme.IdealSheafData.le_ker_fromSpecResidueField_iff]
  exact trivialLocus_le_ker_iff he c hec (S.fromSpecResidueField s)

end TauCeti.AlgebraicGeometry.LineBundleClass
