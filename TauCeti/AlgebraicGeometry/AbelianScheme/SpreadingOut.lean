/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.Cohomology.Proper.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Geometrically.ConnectedDescent
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.GrpObj
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Spreading out abelian schemes

Let `S = lim Dᵢ` be a cofiltered limit of locally Noetherian quasi-compact schemes with affine
transition maps. Every abelian scheme over `S` is the base change of an abelian scheme over some
`Dᵢ`, by an isomorphism of group schemes
(`TauCeti.AlgebraicGeometry.AbelianScheme.exists_baseChange_iso_of_isLimit`). The group scheme
descends to some member by finite presentation, and smoothness and properness hold at a later
member. Over that member the fibres are geometrically connected over an open neighbourhood of the
image of `S`, because this locus is open for a proper smooth morphism, and a later member maps into
this neighbourhood.

This is applied to two limits.

* For a point `s` of a locally Noetherian scheme `S`, the local scheme `Spec 𝒪_{S,s}` is the limit
  of affine open neighbourhoods of `s`. An abelian scheme over `Spec 𝒪_{S,s}` therefore extends to
  an open neighbourhood of `s`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.exists_opens_baseChange_iso`).
* For a Noetherian domain `R` with fraction field `K`, an abelian variety over `K` extends to an
  abelian scheme over `R[1/f]` for some `f ≠ 0`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_abelianScheme_localizationAway`).

If `S` is integral, the first result at the generic point says that every abelian variety over the
function field of `S` is the generic fibre of an abelian scheme over a nonempty open subscheme `U`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_abelianScheme_opens`). When `S` is Noetherian of
dimension at most one, for instance a Dedekind scheme, the complement of `U` is a finite set of
closed points (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_abelianScheme_opens_finite_compl`),
so the abelian variety has good reduction at all but finitely many points of `S`
(`TauCeti.AlgebraicGeometry.AbelianVariety.finite_setOf_not_hasGoodModel_stalk`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.4, Proposition 2 and Theorem 3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open scoped Obj

universe u

namespace TauCeti.AlgebraicGeometry

namespace AbelianScheme

variable {S T W : Scheme.{u}}

/-- Base change of an abelian scheme along `g : T ⟶ S` followed by base change along
`f : W ⟶ T` is base change along any `h : W ⟶ S` with `f ≫ g = h`. -/
noncomputable def baseChangeCompIso (A : AbelianScheme S) (f : W ⟶ T) {g : T ⟶ S} {h : W ⟶ S}
    (w : f ≫ g = h) : (A.baseChange g).baseChange f ≅ A.baseChange h :=
  InducedCategory.isoMk ((Over.mapGrpPullbackCompOfEq f w).app (Grp.mk A.toOver))

/-- The morphism over `W` underlying `baseChangeCompIso` is the comparison
`Over.pullbackCompIsoOfEq` of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeCompIso_hom (A : AbelianScheme S) (f : W ⟶ T) {g : T ⟶ S}
    {h : W ⟶ S} (w : f ≫ g = h) :
    toOverHom (A.baseChangeCompIso f w).hom = (Over.pullbackCompIsoOfEq w).hom.app A.toOver :=
  Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app f w (Grp.mk A.toOver)

/-- The morphism over `W` underlying the inverse of `baseChangeCompIso` is the inverse of the
comparison `Over.pullbackCompIsoOfEq` of pullbacks. -/
@[simp]
lemma toOverHom_baseChangeCompIso_inv (A : AbelianScheme S) (f : W ⟶ T) {g : T ⟶ S}
    {h : W ⟶ S} (w : f ≫ g = h) :
    toOverHom (A.baseChangeCompIso f w).inv = (Over.pullbackCompIsoOfEq w).inv.app A.toOver :=
  Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app f w (Grp.mk A.toOver)

section Limit

variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} {c : Cone D}

/-- If the base change of `Y` along `g` is isomorphic to a group scheme `G` whose structure
morphism has a property, then so does the projection from the base change of `Y`. -/
private lemma property_pullback_snd (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {G : Grp (Over T)} {Y : Grp (Over S)} {g : T ⟶ S} (e : (Over.pullback g).mapGrp.obj Y ≅ G)
    (h : P G.X.hom) : P (pullback.snd Y.X.hom g) := by
  let e' : (Over.pullback g).obj Y.X ≅ G.X := (Grp.forget _).mapIso e
  have : IsIso e'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e'.hom))
  have h' := (P.cancel_left_of_respectsIso e'.hom.left G.X.hom).mpr h
  rwa [Over.w e'.hom] at h'

/-- **Abelian schemes over a cofiltered limit descend to a member of the diagram.** Let `S` be the
limit of a cofiltered diagram `D` of quasi-compact locally Noetherian schemes with affine transition
maps. Every abelian scheme over `S` is isomorphic, as a group scheme, to the base change of an
abelian scheme over some `Dᵢ`. -/
theorem exists_baseChange_iso_of_isLimit [IsCofiltered I]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, IsLocallyNoetherian (D.obj i)] (hc : IsLimit c)
    (A : AbelianScheme c.pt) :
    ∃ (i : I) (B : AbelianScheme (D.obj i)), Nonempty (B.baseChange (c.π.app i) ≅ A) := by
  -- Descend the group scheme.
  obtain ⟨j, X, _, e, _, _, _, _⟩ := hc.exists_grpObj_pullback_iso A.toOver
  let Y : Grp (Over (D.obj j)) := Grp.mk X
  let eY : (Over.pullback (c.π.app j)).mapGrp.obj Y ≅ Grp.mk A.toOver := Grp.mkIso' e
  -- Smoothness holds at a later member.
  have : Smooth (pullback.snd X.hom (c.π.app j)) :=
    -- Instance search does not find this instance.
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth)
    property_pullback_snd @Smooth eY A.smooth
  obtain ⟨k, a, _⟩ := hc.exists_smooth_pullback_snd X.hom
  let Y₁ : Grp (Over (D.obj k)) := (Over.pullback (D.map a)).mapGrp.obj Y
  let e₁ : (Over.pullback (c.π.app k)).mapGrp.obj Y₁ ≅ Grp.mk A.toOver :=
    (Over.mapGrpPullbackCompOfEq (c.π.app k) (c.w a)).app Y ≪≫ eY
  have : Smooth Y₁.X.hom := ‹_›
  have : QuasiCompact Y₁.X.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom (D.map a)))
  have : QuasiSeparated Y₁.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd X.hom (D.map a)))
  -- Properness holds at a later member.
  have : IsProper (pullback.snd Y₁.X.hom (c.π.app k)) :=
    property_pullback_snd @IsProper e₁ A.isProper
  obtain ⟨l, b, _⟩ := hc.exists_isProper_pullback_snd Y₁.X.hom
  let Y₂ : Grp (Over (D.obj l)) := (Over.pullback (D.map b)).mapGrp.obj Y₁
  let e₂ : (Over.pullback (c.π.app l)).mapGrp.obj Y₂ ≅ Grp.mk A.toOver :=
    (Over.mapGrpPullbackCompOfEq (c.π.app l) (c.w b)).app Y₁ ≪≫ e₁
  have : IsProper Y₂.X.hom := ‹_›
  have : Smooth Y₂.X.hom := inferInstanceAs (Smooth (pullback.snd Y₁.X.hom (D.map b)))
  -- The locus of geometrically connected fibres is open and contains the image of the limit.
  have : GeometricallyConnected (pullback.snd Y₂.X.hom (c.π.app l)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
    property_pullback_snd @GeometricallyConnected e₂ A.geometricallyConnected
  let V : (D.obj l).Opens :=
    ⟨_, Y₂.X.hom.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField⟩
  have hV : c.π.app l ⁻¹ᵁ V = ⊤ := top_le_iff.mp fun s _ ↦
    (geometricallyConnected_fiberToSpecResidueField_iff_of_isPullback
      (IsPullback.of_hasPullback Y₂.X.hom (c.π.app l)) s).mp
        ((GeometricallyConnected.iff_geometricallyConnected_fiber _).mp this s)
  -- A later member maps into this locus.
  obtain ⟨m, d, hd⟩ := exists_map_eq_top D c hc V hV
  let Y₃ : Grp (Over (D.obj m)) := (Over.pullback (D.map d)).mapGrp.obj Y₂
  have hY₃ : GeometricallyConnected (pullback.snd Y₂.X.hom (D.map d)) := by
    rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
    exact fun t ↦ (geometricallyConnected_fiberToSpecResidueField_iff_of_isPullback
      (IsPullback.of_hasPullback Y₂.X.hom (D.map d)) t).mpr
        (show t ∈ D.map d ⁻¹ᵁ V from hd ▸ trivial)
  refine ⟨m, ⟨Y₃.X, Y₃.grp, inferInstanceAs (IsProper (pullback.snd Y₂.X.hom (D.map d))),
    inferInstanceAs (Smooth (pullback.snd Y₂.X.hom (D.map d))), hY₃⟩, ⟨InducedCategory.isoMk ?_⟩⟩
  exact (Over.mapGrpPullbackCompOfEq (c.π.app m) (c.w d)).app Y₂ ≪≫ e₂

end Limit

/-- **An abelian scheme over a local scheme extends to an open neighbourhood.** Let `s` be a point
of a locally Noetherian scheme `S`. Every abelian scheme over `Spec 𝒪_{S,s}` is isomorphic, as a
group scheme, to the base change of an abelian scheme over an open neighbourhood of `s`. -/
theorem exists_opens_baseChange_iso [IsLocallyNoetherian S] (s : S)
    (A : AbelianScheme (Spec (S.presheaf.stalk s))) :
    ∃ (U : S.Opens) (hs : s ∈ U) (B : AbelianScheme U),
      Nonempty (B.baseChange (U.fromSpecStalkOfMem s hs) ≅ A) := by
  obtain ⟨V, hV, hsV, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  have (t : (Finset (hV.primeIdealOf ⟨s, hsV⟩).asIdeal.primeCompl)ᵒᵖ) :
      IsLocallyNoetherian ((hV.specStalkDiagram hsV).obj t) :=
    isLocallyNoetherian_of_isOpenImmersion (hV.specStalkDiagramι hsV t)
  obtain ⟨t, B, ⟨e⟩⟩ := exists_baseChange_iso_of_isLimit (hV.specStalkConeIsLimit hsV) A
  -- The open neighbourhood is the image of this member of the diagram.
  let i := hV.specStalkDiagramι hsV t
  refine ⟨i.opensRange, hV.mem_opensRange_specStalkDiagramι hsV t,
    B.baseChange i.isoOpensRange.inv, ⟨B.baseChangeCompIso _ ?_ ≪≫ e⟩⟩
  rw [← cancel_mono i, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
    Scheme.Opens.fromSpecStalkOfMem_ι, hV.specStalkCone_π_app_specStalkDiagramι hsV t]

end AbelianScheme

namespace AbelianVariety

section FunctionField

variable {S : Scheme.{u}} [IsIntegral S]

/-- **Spreading out an abelian variety over a function field.** Let `S` be an integral locally
Noetherian scheme. Every abelian variety over the function field of `S` is the generic fibre, as a
group scheme, of an abelian scheme over a nonempty open subscheme of `S`. -/
theorem exists_abelianScheme_opens [IsLocallyNoetherian S] (A : AbelianVariety S.functionField) :
    ∃ (U : S.Opens) (hU : genericPoint S ∈ U) (B : AbelianScheme U),
      Nonempty (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU) ≅
        AbelianScheme.ofAbelianVariety A) :=
  AbelianScheme.exists_opens_baseChange_iso (genericPoint S) (AbelianScheme.ofAbelianVariety A)

/-- **Spreading out over a Dedekind base.** Let `S` be an integral Noetherian scheme of dimension at
most one, for instance a connected Dedekind scheme. Every abelian variety over the function field of
`S` is the generic fibre, as a group scheme, of an abelian scheme over an open subscheme whose
complement is a finite set of closed points. -/
theorem exists_abelianScheme_opens_finite_compl [IsNoetherian S] (hS : topologicalKrullDim S ≤ 1)
    (A : AbelianVariety S.functionField) :
    ∃ (U : S.Opens) (hU : genericPoint S ∈ U) (B : AbelianScheme U),
      Nonempty (B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU) ≅
        AbelianScheme.ofAbelianVariety A) ∧
      ((U : Set S)ᶜ).Finite ∧ ∀ s ∉ U, IsClosed ({s} : Set S) := by
  obtain ⟨U, hU, B, e⟩ := exists_abelianScheme_opens A
  exact ⟨U, hU, B, e,
    Scheme.finite_of_isClosed_of_genericPoint_notMem hS U.isOpen.isClosed_compl fun h ↦ h hU,
    fun s hs ↦ Scheme.isClosed_singleton_of_ne_genericPoint hS fun h ↦ hs (h ▸ hU)⟩

/-- If an abelian variety over the function field of `S` is the generic fibre of an abelian scheme
over an open subscheme `U`, then it has good reduction over the local rings of `S` at the points of
`U`. -/
theorem hasGoodModel_stalk_of_baseChange_iso {A : AbelianVariety S.functionField} {U : S.Opens}
    {hU : genericPoint S ∈ U} {B : AbelianScheme U}
    (e : B.baseChange (U.fromSpecStalkOfMem (genericPoint S) hU) ≅ AbelianScheme.ofAbelianVariety A)
    {s : S} (hs : s ∈ U) : A.HasGoodModel (S.presheaf.stalk s) := by
  refine (hasGoodModel_def _ A).mpr ⟨B.baseChange (U.fromSpecStalkOfMem s hs),
    ⟨AbelianScheme.toOverFunctor.mapIso (B.baseChangeCompIso _ ?_ ≪≫ e)⟩⟩
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι]
  exact S.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes s)

/-- **Good reduction outside a finite set.** An abelian variety over the function field of an
integral Noetherian scheme `S` of dimension at most one, for instance a connected Dedekind scheme,
has good reduction over the local rings of all but finitely many points of `S`. -/
theorem finite_setOf_not_hasGoodModel_stalk [IsNoetherian S] (hS : topologicalKrullDim S ≤ 1)
    (A : AbelianVariety S.functionField) :
    {s : S | ¬ A.HasGoodModel (S.presheaf.stalk s)}.Finite := by
  obtain ⟨U, hU, B, ⟨e⟩, hfin, -⟩ := A.exists_abelianScheme_opens_finite_compl hS
  exact hfin.subset fun s hs hsU ↦ hs (hasGoodModel_stalk_of_baseChange_iso e hsU)

end FunctionField

/-- **Spreading out an abelian variety over a fraction field.** Let `R` be a Noetherian domain with
fraction field `K`. Every abelian variety over `K` is, as a group scheme, the base change of an
abelian scheme over `R[1/f]` for some `f ≠ 0`. -/
theorem exists_abelianScheme_localizationAway {K : Type u} [Field K] (R : Type u) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Algebra R K] [IsFractionRing R K] (A : AbelianVariety K) :
    ∃ (f : R) (_ : f ≠ 0) (B : AbelianScheme (Spec (.of (Localization.Away f))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away f))),
      k ≫ Spec.algebraMap R (Localization.Away f) = Spec.algebraMap R K ∧
        Nonempty (B.baseChange k ≅ AbelianScheme.ofAbelianVariety A) := by
  let M := nonZeroDivisors R
  have (t : (Finset M)ᵒᵖ) : IsLocallyNoetherian (M.localizationAwaySpecDiagram.obj t) :=
    isLocallyNoetherian_of_isOpenImmersion
      (Spec.algebraMap R (M.localizationAwayDiagram.obj t.unop))
  let A₀ : AbelianScheme (Spec (.of K)) := AbelianScheme.ofAbelianVariety A
  obtain ⟨t, B, e⟩ := AbelianScheme.exists_baseChange_iso_of_isLimit
    (M.localizationAwaySpecConeIsLimit K) A₀
  refine ⟨∏ x ∈ t.unop, (x : R),
    nonZeroDivisors.ne_zero (M.prod_mem fun x _ ↦ x.property), ?_⟩
  -- Identify the member as an `R`-algebra, so that the abelian scheme and both maps move together.
  let model (C : CommAlgCat.{u} R) :=
    ∃ (B : AbelianScheme (Spec (.of C))) (k : Spec (.of K) ⟶ Spec (.of C)),
      k ≫ Spec.algebraMap R C = Spec.algebraMap R K ∧
        Nonempty (B.baseChange k ≅ AbelianScheme.ofAbelianVariety A)
  have ht : model (M.localizationAwayDiagram.obj t.unop) :=
    ⟨B, (M.localizationAwaySpecCone K).π.app t,
      M.localizationAwaySpecCone_π_app_comp_algebraMap K t, e⟩
  rw [M.localizationAwayDiagram_obj] at ht
  exact ht

end AbelianVariety

end TauCeti.AlgebraicGeometry
