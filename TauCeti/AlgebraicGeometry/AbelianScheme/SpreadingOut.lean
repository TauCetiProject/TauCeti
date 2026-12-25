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
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
import TauCeti.AlgebraicGeometry.Limits.GrpObj
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.FieldTheory.IntermediateField.FG
import TauCeti.FieldTheory.IsAlgClosed.Embedding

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

This is applied to three limits.

* For a point `s` of a locally Noetherian scheme `S`, the local scheme `Spec 𝒪_{S,s}` is the limit
  of affine open neighbourhoods of `s`. An abelian scheme over `Spec 𝒪_{S,s}` therefore extends to
  an open neighbourhood of `s`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.exists_opens_baseChange_iso`).
* For a localization `K` of a Noetherian ring `R` at a submonoid `M`, an abelian scheme over
  `Spec K` extends to an abelian scheme over `R[1/f]` for some `f ∈ M`
  (`TauCeti.AlgebraicGeometry.AbelianScheme.exists_localizationAway_baseChange_iso`). In particular,
  for a Noetherian domain `R` with fraction field `K`, an abelian variety over `K` extends to an
  abelian scheme over `R[1/f]` for some `f ≠ 0`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_abelianScheme_localizationAway`).
* For a field extension `L / K`, the spectrum of `L` is the limit of the spectra of the
  intermediate fields finitely generated over `K`. An abelian variety over `L` is therefore the
  base change of an abelian variety over such an intermediate field
  (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_fg_baseChange_iso`). Over a countable field
  `k`, for instance a prime field, a field finitely generated over `k` is countable, so it embeds
  over `k` into every uncountable algebraically closed extension `Ω` of `k`
  (`TauCeti.AlgebraicGeometry.AbelianVariety.exists_fg_algHom_baseChange_iso`). With `k = ℚ` and
  `Ω = ℂ`, every abelian variety in characteristic zero is the base change of an abelian variety
  over a field that embeds into `ℂ`. Statements in characteristic zero that are invariant under
  extension of the base field thereby reduce to abelian varieties over subfields of `ℂ`.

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
* The Apache-2.0
  [AxiomMath/Mordell formalization](https://github.com/AxiomMath/Mordell/blob/82a30cb7857f6e3cfdb1be91f5533c0ccb57d493/Mordell/AbelianVariety/SpreadingOut.lean)
  at revision `82a30cb7` (statement reference): there
  `Faltings.exists_isAbelianScheme_localizationAway_pullback_iso` spreads an abelian variety over
  a number field `F` out to an abelian scheme over `O_F[1/N]`, and
  `Faltings.finite_setOf_not_hasGoodReduction` deduces good reduction at all but finitely many
  finite places. The statements here over `R[1/f]` and the finiteness of bad points follow the
  same shape, over a general Noetherian base; the proofs here go through cofiltered limits.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj
open scoped Obj

universe u

namespace TauCeti.AlgebraicGeometry

namespace AbelianScheme

variable {S : Scheme.{u}}

section Limit

variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} {c : Cone D}

/-- **Abelian schemes over a cofiltered limit descend to a member of the diagram.** Let `S` be the
limit of a cofiltered diagram `D` of quasi-compact locally Noetherian schemes with affine transition
maps. Every abelian scheme over `S` is isomorphic, as a group scheme, to the base change of an
abelian scheme over some `Dᵢ`. -/
theorem exists_baseChange_iso_of_isLimit [IsCofiltered I]
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, IsLocallyNoetherian (D.obj i)] (hc : IsLimit c)
    (A : AbelianScheme c.pt) :
    ∃ (i : I) (B : AbelianScheme (D.obj i)), Nonempty (B.baseChange (c.π.app i) ≅ A) := by
  -- Properties of the structure morphism of `A` transfer along isomorphisms over the limit.
  have transfer (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {i : I}
      {Y : Grp (Over (D.obj i))} (e : (Over.pullback (c.π.app i)).mapGrp.obj Y ≅ Grp.mk A.toOver)
      (h : P A.toOver.hom) : P (pullback.snd Y.X.hom (c.π.app i)) :=
    P.overObj.prop_of_iso ((Grp.forget _).mapIso e).symm h
  -- Descend the group scheme.
  obtain ⟨j, X, _, e, _, _, _, _⟩ := hc.exists_grpObj_pullback_iso A.toOver
  let Y : Grp (Over (D.obj j)) := Grp.mk X
  let eY : (Over.pullback (c.π.app j)).mapGrp.obj Y ≅ Grp.mk A.toOver := Grp.mkIso' e
  -- Smoothness holds at a later member.
  have : Smooth (pullback.snd X.hom (c.π.app j)) :=
    -- Instance search does not find this instance.
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth)
    transfer @Smooth eY A.smooth
  obtain ⟨k, a, _⟩ := hc.exists_smooth_pullback_snd X.hom
  let Y₁ : Grp (Over (D.obj k)) := (Over.pullback (D.map a)).mapGrp.obj Y
  let e₁ : (Over.pullback (c.π.app k)).mapGrp.obj Y₁ ≅ Grp.mk A.toOver :=
    (Over.mapGrpPullbackCompOfEq (c.π.app k) (c.w a)).app Y ≪≫ eY
  -- The structure morphism of a base change is by definition the projection `pullback.snd`.
  have : Smooth Y₁.X.hom := inferInstanceAs (Smooth (pullback.snd X.hom (D.map a)))
  have : QuasiCompact Y₁.X.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom (D.map a)))
  have : QuasiSeparated Y₁.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd X.hom (D.map a)))
  -- Properness holds at a later member.
  have : IsProper (pullback.snd Y₁.X.hom (c.π.app k)) :=
    transfer @IsProper e₁ A.isProper
  obtain ⟨l, b, _⟩ := hc.exists_isProper_pullback_snd Y₁.X.hom
  let Y₂ : Grp (Over (D.obj l)) := (Over.pullback (D.map b)).mapGrp.obj Y₁
  let e₂ : (Over.pullback (c.π.app l)).mapGrp.obj Y₂ ≅ Grp.mk A.toOver :=
    (Over.mapGrpPullbackCompOfEq (c.π.app l) (c.w b)).app Y₁ ≪≫ e₁
  have : IsProper Y₂.X.hom := inferInstanceAs (IsProper (pullback.snd Y₁.X.hom (D.map b)))
  have : Smooth Y₂.X.hom := inferInstanceAs (Smooth (pullback.snd Y₁.X.hom (D.map b)))
  -- The locus of geometrically connected fibres is open and contains the image of the limit.
  have : GeometricallyConnected (pullback.snd Y₂.X.hom (c.π.app l)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
    transfer @GeometricallyConnected e₂ A.geometricallyConnected
  let V : (D.obj l).Opens :=
    ⟨_, Y₂.X.hom.isOpen_setOf_geometricallyConnected_fiberToSpecResidueField⟩
  have hV : c.π.app l ⁻¹ᵁ V = ⊤ := top_le_iff.mp fun s _ ↦ (Scheme.Hom.mem_preimage _).mpr <|
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback Y₂.X.hom (c.π.app l))).mp this s
  -- A later member maps into this locus.
  obtain ⟨m, d, hd⟩ := exists_map_eq_top D c hc V hV
  let Y₃ : Grp (Over (D.obj m)) := (Over.pullback (D.map d)).mapGrp.obj Y₂
  have hY₃ : GeometricallyConnected (pullback.snd Y₂.X.hom (D.map d)) :=
    (geometricallyConnected_iff_forall_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback Y₂.X.hom (D.map d))).mpr fun t ↦
        (Scheme.Hom.mem_preimage _).mp (hd.ge (Set.mem_univ t))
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
    B.baseChange i.isoOpensRange.inv, ⟨B.baseChangeCompIsoOfEq _ ?_ ≪≫ e⟩⟩
  rw [← cancel_mono i, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
    Scheme.Opens.fromSpecStalkOfMem_ι, hV.specStalkCone_π_app_specStalkDiagramι hsV t]

/-- **Spreading out an abelian scheme over a localization.** Let `K` be the localization of a
Noetherian ring `R` at a submonoid `M`. Every abelian scheme over `Spec K` is isomorphic, as a group
scheme, to the base change of an abelian scheme over `R[1/f]` for some `f ∈ M`. -/
theorem exists_localizationAway_baseChange_iso {K : Type u} [CommRing K] {R : Type u} [CommRing R]
    [IsNoetherianRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K]
    (A : AbelianScheme (Spec (.of K))) :
    ∃ (f : M) (B : AbelianScheme (Spec (.of (Localization.Away (f : R)))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
        Nonempty (B.baseChange k ≅ A) := by
  have (t : (Finset M)ᵒᵖ) : IsLocallyNoetherian (M.localizationAwaySpecDiagram.obj t) :=
    isLocallyNoetherian_of_isOpenImmersion
      (Spec.algebraMap R (M.localizationAwayDiagram.obj t.unop))
  obtain ⟨t, B, e⟩ := exists_baseChange_iso_of_isLimit (M.localizationAwaySpecConeIsLimit K) A
  obtain ⟨f, k, hk, B', e'⟩ := M.exists_localizationAway_of_stage K
    (fun C k ↦ ∃ B : AbelianScheme (Spec (.of C)), Nonempty (B.baseChange k ≅ A)) t ⟨B, e⟩
  exact ⟨f, B', k, hk, e'⟩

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
    ⟨AbelianScheme.toOverFunctor.mapIso (B.baseChangeCompIsoOfEq _ ?_ ≪≫ e)⟩⟩
  exact U.SpecMap_stalkSpecializes_fromSpecStalkOfMem (genericPoint_specializes s) hs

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
  obtain ⟨f, h⟩ := AbelianScheme.exists_localizationAway_baseChange_iso (nonZeroDivisors R)
    (AbelianScheme.ofAbelianVariety A)
  exact ⟨f, nonZeroDivisors.coe_ne_zero f, h⟩

section FieldExtension

variable {L : Type u} [Field L]

/-- **Abelian varieties descend along directed unions of fields.** Let `E i` be a directed family
of intermediate fields of `L / K` whose union is `L`. Every abelian variety over `L` is isomorphic
to the base change of an abelian variety over some `E i`. -/
theorem exists_baseChange_iso_of_iSup_eq_top {K : Type*} [Field K] [Algebra K L] {I : Type u}
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (E : I →o IntermediateField K L)
    (hE : ⨆ i, E i = ⊤) (A : AbelianVariety L) :
    ∃ (i : I) (B : AbelianVariety (E i)), Nonempty (B.baseChange L ≅ A) := by
  have (i : Iᵒᵖ) : IsLocallyNoetherian ((intermediateFieldSpecDiagram E).obj i) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (E i.unop))))
  obtain ⟨i, B, ⟨e⟩⟩ := AbelianScheme.exists_baseChange_iso_of_isLimit
    (isLimitIntermediateFieldSpecCone E hE) (AbelianScheme.ofAbelianVariety A)
  -- The member of the diagram at `i` is `Spec (E i)` (`intermediateFieldSpecDiagram_obj`).
  let B' : AbelianScheme (Spec (.of (E i.unop))) := B
  refine ⟨i.unop, B'.toAbelianVariety, ⟨?_⟩⟩
  rw [← AbelianScheme.toAbelianVariety_baseChange]
  -- The projection of the cone to its member at `i` is `Spec L ⟶ Spec (E i)`
  -- (`intermediateFieldSpecCone_π_app`), and `toAbelianVariety` of `ofAbelianVariety A` is `A`.
  exact AbelianScheme.toAbelianVarietyFunctor.mapIso e

/-- **Abelian varieties are defined over finitely generated fields.** Every abelian variety over a
field extension `L` of `K` is isomorphic to the base change of an abelian variety over an
intermediate field of `L / K` finitely generated over `K`. -/
theorem exists_fg_baseChange_iso (K : Type*) [Field K] [Algebra K L] (A : AbelianVariety L) :
    ∃ (E : IntermediateField K L) (_ : E.FG) (B : AbelianVariety E),
      Nonempty (B.baseChange L ≅ A) := by
  -- The finitely generated intermediate fields form a directed family (`isDirectedOrder_fg`)
  -- exhausting `L`, since each `x : L` lies in `K⟮x⟯`.
  have : Nonempty {E : IntermediateField K L // E.FG} := ⟨⟨⊥, IntermediateField.fg_bot⟩⟩
  let E : {E : IntermediateField K L // E.FG} →o IntermediateField K L := ⟨(↑), fun _ _ ↦ id⟩
  have hE : ⨆ E', E E' = ⊤ := eq_top_iff.mpr fun x _ ↦
    le_iSup E ⟨_, IntermediateField.fg_adjoin_finset {x}⟩
      (IntermediateField.subset_adjoin K _ (by simp))
  obtain ⟨⟨E', hE'⟩, B, e⟩ := exists_baseChange_iso_of_iSup_eq_top E hE A
  exact ⟨E', hE', B, e⟩

open Cardinal in
/-- **Abelian varieties descend to subfields of a large algebraically closed field.** Let `k` be a
countable field, `L` a field extension of `k` and `Ω` an uncountable algebraically closed field
extension of `k`. Every abelian variety over `L` is isomorphic to the base change of an abelian
variety over an intermediate field `E` of `L / k`, finitely generated over `k`, that embeds into
`Ω` over `k`. For `k = ℚ` and `Ω = ℂ` this defines every abelian variety in characteristic zero
over a subfield of `L` that embeds into `ℂ`. -/
theorem exists_fg_algHom_baseChange_iso (k : Type*) [Field k] [Countable k] [Algebra k L]
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (hΩ : ℵ₀ < #Ω) (A : AbelianVariety L) :
    ∃ (E : IntermediateField k L) (_ : E.FG) (_ : Nonempty (E →ₐ[k] Ω)) (B : AbelianVariety E),
      Nonempty (B.baseChange L ≅ A) := by
  obtain ⟨E, ⟨s, rfl⟩, B, e⟩ := exists_fg_baseChange_iso k A
  -- A field generated by finitely many elements over a countable field is countable.
  have hs : #(IntermediateField.adjoin k (s : Set L)) ≤ ℵ₀ := lift_le_aleph0.mp <|
    (IntermediateField.lift_cardinalMk_adjoin_le k _).trans <| by simp
  obtain ⟨ψ, -, hψ⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le hΩ
    (algebraMap k (IntermediateField.adjoin k (s : Set L))).injective (algebraMap k Ω).injective
    ((lift_le_aleph0.mpr hs).trans (aleph0_lt_lift.mpr hΩ).le)
  exact ⟨_, ⟨s, rfl⟩, ⟨{ ψ with commutes' := RingHom.congr_fun hψ }⟩, B, e⟩

end FieldExtension

end AbelianVariety

end TauCeti.AlgebraicGeometry
