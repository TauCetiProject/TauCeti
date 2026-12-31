/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.SpecialLinear
public import TauCeti.Geometry.Shimura.ShimuraData.HodgeType

/-!
# Shimura data of preabelian type

A pure Shimura datum `(G, X)` is of *preabelian type* if there are a datum `(G₁, X₁)` of Hodge type
and connected components `X⁺ ⊆ X` and `X₁⁺ ⊆ X₁` with an isomorphism of connected adjoint data
`(G₁^ad, X₁⁺) ≅ (G^ad, X⁺)`. No isogeny between the derived groups of `G₁` and `G` is required, and
the full classes `X₁` and `X` need not correspond.

A component of `X` is encoded by the connected Shimura datum of one of its members
(`TauCeti.Shimura.PureDatum.toConnected`): the class of `S → G_ℝ → G^ad_ℝ` under the identity
component `G^ad(ℝ)⁺`, on any semisimple group with adjoint group identified with `G^ad`. Since a
connected Shimura datum only depends on the adjoint group, the notion is first defined for
connected Shimura data (`TauCeti.Shimura.ConnectedDatum.IsOfPreabelianType`): a connected datum
`(H, X⁺)` is of preabelian type if `(H^ad, X⁺)` is isomorphic to the connected adjoint datum of a
member of a datum of Hodge type. A pure datum is of preabelian type if the connected datum on its
derived group attached to one of its members is
(`TauCeti.Shimura.PureDatum.IsOfPreabelianType`).

## Main definitions

* `TauCeti.Shimura.ConnectedDatum.IsOfPreabelianType`: connected Shimura data of preabelian type.
* `TauCeti.Shimura.PureDatum.IsOfPreabelianType`: pure Shimura data of preabelian type.

## Main results

* `TauCeti.Shimura.ConnectedDatum.isOfPreabelianType_adjointCongr_iff`: the notion for connected
  data only depends on the connected adjoint datum. In particular it is invariant under central
  covers (`TauCeti.Shimura.ConnectedDatum.isOfPreabelianType_centralCoverEquiv_iff`).
* `TauCeti.Shimura.PureDatum.isOfPreabelianType_iff_exists_toConnected`: the derived group may be
  replaced by any semisimple group with the same adjoint group.
* `TauCeti.Shimura.PureDatum.isOfPreabelianType_iff_exists_iso`: the definition as an isomorphism
  of adjoint groups matching the classes of two members under the identity components.
* `TauCeti.Shimura.PureDatum.IsOfHodgeType.isOfPreabelianType`: data of Hodge type, among them the
  Siegel data of nonzero rank and the datum of the modular curves, are of preabelian type.
* `TauCeti.Shimura.PureDatum.IsOfPreabelianType.of_adjointIso`: preabelian type passes along a
  morphism of data compatible with an isomorphism of adjoint groups. The morphism need not be
  surjective on groups. If it is, this says that the induced morphism of adjoint data is an
  isomorphism (`TauCeti.Shimura.PureDatum.IsOfPreabelianType.of_isIso_adjointMap`), for instance
  because the kernel is central
  (`TauCeti.Shimura.PureDatum.IsOfPreabelianType.of_injective_comap_of_isCentral`). Hence it is
  invariant under isomorphisms
  (`TauCeti.Shimura.PureDatum.isOfPreabelianType_iff_of_isIso`) and passes to the adjoint datum
  (`TauCeti.Shimura.PureDatum.IsOfPreabelianType.adjoint`).
* `TauCeti.Shimura.ConnectedDatum.isOfPreabelianType_sl2`: the connected datum of `SL₂` is of
  preabelian type, through the datum of `GL₂`, although no member of its class lifts to `SL₂`.

## References

* D. Hansen, C. Johansson, *Completed cohomology and preabelian type Shimura varieties*,
  Definition 4.1 and §4.1.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §§5 and 9.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura

noncomputable section

/-! ### Connected data -/

namespace ConnectedDatum

variable {G G' : SemisimpleCommHopfAlgCat.{0} ℚ}

/-- **Connected Shimura data of preabelian type.** A connected Shimura datum `(H, X⁺)` is of
preabelian type if there are a pure Shimura datum `(G₁, X₁)` of Hodge type, a member `h₁` of `X₁`
and an isomorphism `H^ad ≅ G₁^ad` carrying `X⁺` to the class of `S → G₁,ℝ → G₁^ad_ℝ` under the
identity component `G₁^ad(ℝ)⁺`. -/
def IsOfPreabelianType (C : ConnectedDatum G) : Prop :=
  ∃ E : PureDatum, E.IsOfHodgeType ∧
    ∃ (e : G.obj.centerQuotient.obj ≅ E.G.obj.centerQuotient.obj) (h : E.Point),
      E.toConnected e h = C

variable {C : ConnectedDatum G}

/-- The definition of connected Shimura data of preabelian type. -/
theorem isOfPreabelianType_iff :
    C.IsOfPreabelianType ↔ ∃ E : PureDatum, E.IsOfHodgeType ∧
      ∃ (e : G.obj.centerQuotient.obj ≅ E.G.obj.centerQuotient.obj) (h : E.Point),
        E.toConnected e h = C :=
  (Iff.rfl)

/-- **Preabelian type only depends on the connected adjoint datum.** Transport along an isomorphism
of adjoint groups preserves and reflects preabelian type. -/
@[simp]
theorem isOfPreabelianType_adjointCongr_iff
    (e : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj) :
    (adjointCongr e C).IsOfPreabelianType ↔ C.IsOfPreabelianType := by
  refine ⟨fun ⟨E, hE, e', h, hC⟩ ↦ ⟨E, hE, e.symm ≪≫ e', h, ?_⟩,
    fun ⟨E, hE, e', h, hC⟩ ↦ ⟨E, hE, e ≪≫ e', h, ?_⟩⟩
  · rw [← PureDatum.adjointCongr_toConnected, hC, ← adjointCongr_symm, Equiv.symm_apply_apply]
  · rw [← PureDatum.adjointCongr_toConnected, hC]

section centralCoverEquiv

variable (f : G'.obj.obj ⟶ G.obj.obj) (hf : Function.Injective f.hom)
  (hker : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)

/-- **Preabelian type is invariant under central covers.** -/
@[simp]
theorem isOfPreabelianType_centralCoverEquiv_iff :
    (centralCoverEquiv f hf hker C).IsOfPreabelianType ↔ C.IsOfPreabelianType := by
  rw [centralCoverEquiv_eq_adjointCongr, isOfPreabelianType_adjointCongr_iff]

end centralCoverEquiv

end ConnectedDatum

/-! ### Pure data -/

namespace PureDatum

variable {D E : PureDatum} {G : SemisimpleCommHopfAlgCat.{0} ℚ}

/-- **The connected datum of a member of a datum of Hodge type is of preabelian type.** -/
theorem IsOfHodgeType.isOfPreabelianType_toConnected (hD : D.IsOfHodgeType)
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) (h : D.Point) :
    (D.toConnected e h).IsOfPreabelianType :=
  ⟨D, hD, e, h, rfl⟩

/-- **Pure Shimura data of preabelian type** (Hansen–Johansson, Definition 4.1). A pure Shimura
datum `(G, X)` is of preabelian type if, for some member `h` of `X`, the connected Shimura datum
of `h` on the derived group of `G` is of preabelian type: its connected adjoint datum is isomorphic
to that of a member of a datum of Hodge type. -/
def IsOfPreabelianType (D : PureDatum) : Prop :=
  ∃ h : D.Point, (D.toConnectedDerived h).IsOfPreabelianType

/-- The definition of pure Shimura data of preabelian type. -/
theorem isOfPreabelianType_iff_exists_toConnectedDerived :
    D.IsOfPreabelianType ↔ ∃ h : D.Point, (D.toConnectedDerived h).IsOfPreabelianType :=
  (Iff.rfl)

/-- **Any semisimple group with the same adjoint group can replace the derived group.** -/
theorem isOfPreabelianType_iff_exists_toConnected
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) :
    D.IsOfPreabelianType ↔ ∃ h : D.Point, (D.toConnected e h).IsOfPreabelianType := by
  refine exists_congr fun h ↦ ?_
  rw [← ConnectedDatum.isOfPreabelianType_adjointCongr_iff
    (e ≪≫ D.G.property.centerQuotientDerivedIso), toConnectedDerived_eq_toConnected,
    adjointCongr_toConnected, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- A datum is of preabelian type as soon as the connected datum of one member, on any semisimple
group with the same adjoint group, is of preabelian type. -/
theorem isOfPreabelianType_of_toConnected
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) {h : D.Point}
    (hD : (D.toConnected e h).IsOfPreabelianType) : D.IsOfPreabelianType :=
  (isOfPreabelianType_iff_exists_toConnected e).mpr ⟨h, hD⟩

/-- **Preabelian type as an isomorphism of connected adjoint data.** A pure datum `(G, X)` is of
preabelian type exactly when there are a datum `(G₁, X₁)` of Hodge type, members `h₁` of `X₁` and
`h` of `X`, and an isomorphism `G₁^ad ≅ G^ad` carrying the class of `S → G₁^ad_ℝ` under
`G₁^ad(ℝ)⁺` to the class of `S → G^ad_ℝ` under `G^ad(ℝ)⁺`. The classes are read on the derived
group of `G₁`. -/
theorem isOfPreabelianType_iff_exists_iso :
    D.IsOfPreabelianType ↔ ∃ E : PureDatum, E.IsOfHodgeType ∧
      ∃ (e : E.G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) (h₁ : E.Point) (h : D.Point),
        E.toConnectedDerived h₁ =
          D.toConnected (E.G.property.centerQuotientDerivedIso.symm ≪≫ e) h := by
  refine ⟨fun ⟨h, E, hE, e, h₁, heq⟩ ↦
      ⟨E, hE, e.symm ≪≫ D.G.property.centerQuotientDerivedIso.symm, h₁, h, ?_⟩,
    fun ⟨E, hE, e, h₁, h, heq⟩ ↦ ⟨h, E, hE, ?_, h₁, ?_⟩⟩
  · have := congrArg (ConnectedDatum.adjointCongr (G' := E.G.derived) (G := D.G.derived)
      (E.G.property.centerQuotientDerivedIso.symm ≪≫ e.symm)) heq
    simpa only [toConnectedDerived_eq_toConnected, adjointCongr_toConnected, Iso.trans_assoc,
      Iso.symm_self_id, Iso.trans_refl] using this
  · exact Iso.trans (X := D.G.derived.obj.centerQuotient.obj)
      D.G.property.centerQuotientDerivedIso.symm e.symm
  · have := congrArg (ConnectedDatum.adjointCongr (G' := D.G.derived) (G := E.G.derived)
      (D.G.property.centerQuotientDerivedIso.symm ≪≫ e.symm ≪≫
          E.G.property.centerQuotientDerivedIso)) heq
    simpa only [toConnectedDerived_eq_toConnected, adjointCongr_toConnected, Iso.trans_assoc,
      Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.symm_self_id, Iso.trans_refl] using this

/-- **Data of Hodge type are of preabelian type.** -/
theorem IsOfHodgeType.isOfPreabelianType (hD : D.IsOfHodgeType) : D.IsOfPreabelianType := by
  obtain ⟨h⟩ := (inferInstance : Nonempty D.Point)
  exact isOfPreabelianType_of_toConnected _
    (hD.isOfPreabelianType_toConnected (G := D.G.derived)
      D.G.property.centerQuotientDerivedIso.symm h)

/-- **The Siegel data of nonzero rank are of preabelian type.** -/
@[simp]
theorem isOfPreabelianType_siegel {m : ℕ} (hm : m ≠ 0) : (siegel m).IsOfPreabelianType :=
  (isOfHodgeType_siegel_iff.mpr hm).isOfPreabelianType

/-- **The datum of the modular curves is of preabelian type.** -/
@[simp]
theorem isOfPreabelianType_gl2 : gl2.IsOfPreabelianType :=
  isOfHodgeType_gl2.isOfPreabelianType

/-! ### Functoriality -/

/-- **Preabelian type passes along morphisms of data compatible with an isomorphism of adjoint
groups.** Let `f : (G, X) → (G', X')` be a morphism of pure Shimura data and `G^ad ≅ G'^ad` an
isomorphism compatible with `f` and the projections. If `(G, X)` is of preabelian type, so is
`(G', X')`. The homomorphism `G → G'` need not be surjective: it may be the inclusion of a subgroup
with the same adjoint group. -/
theorem IsOfPreabelianType.of_adjointIso (hD : D.IsOfPreabelianType) (f : D ⟶ E)
    (a : E.G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj)
    (ha : a.hom ≫ D.G.obj.centerQuotientι = E.G.obj.centerQuotientι ≫ f.comap) :
    E.IsOfPreabelianType := by
  obtain ⟨h, hh⟩ := hD
  refine isOfPreabelianType_of_toConnected (G := D.G.derived)
    (D.G.property.centerQuotientDerivedIso.symm ≪≫ a.symm) (h := f.mapPoint h) ?_
  rwa [toConnected_mapPoint f a.hom ha _ D.G.property.centerQuotientDerivedIso.symm (by simp),
    ← toConnectedDerived_eq_toConnected]

/-- **Preabelian type passes along morphisms of data inducing isomorphisms of adjoint data.** The
morphism is surjective on groups, so that it induces a morphism of adjoint data; see
`TauCeti.Shimura.PureDatum.IsOfPreabelianType.of_adjointIso` for morphisms which are not. -/
theorem IsOfPreabelianType.of_isIso_adjointMap (hD : D.IsOfPreabelianType) (f : D ⟶ E)
    (hf : Function.Injective f.comap.hom) (ha : IsIso (adjointMap f hf)) :
    E.IsOfPreabelianType :=
  -- The group of the adjoint datum is the center quotient.
  hD.of_adjointIso f (@asIso _ _ _ _ (adjointMap f hf).comap ((isIso_iff_isIso_comap _).mp ha))
    (adjointMap_comap_comp_centerQuotientι f hf)

/-- **Preabelian type passes to central quotients.** A morphism of pure Shimura data whose group
homomorphism is surjective with central kernel, for instance a central isogeny, carries data of
preabelian type to data of preabelian type. -/
theorem IsOfPreabelianType.of_injective_comap_of_isCentral (hD : D.IsOfPreabelianType)
    (f : D ⟶ E) (hf : Function.Injective f.comap.hom)
    (hker : (CommHopfAlgCat.kernelHopfIdeal f.comap).IsCentral) : E.IsOfPreabelianType :=
  hD.of_isIso_adjointMap f hf (isIso_adjointMap f hf hker)

/-- **The adjoint datum of a datum of preabelian type is of preabelian type.** -/
theorem IsOfPreabelianType.adjoint (hD : D.IsOfPreabelianType) : D.adjoint.IsOfPreabelianType :=
  hD.of_injective_comap_of_isCentral D.toAdjoint
    (by rw [toAdjoint_comap]; exact D.G.obj.faithfullyFlat_centerQuotientι.injective)
    (by rw [toAdjoint_comap]; exact D.G.obj.isCentral_kernelHopfIdeal_centerQuotientι)

/-- **Preabelian type is invariant under isomorphisms of data.** -/
theorem isOfPreabelianType_iff_of_isIso (f : D ⟶ E) [IsIso f] :
    D.IsOfPreabelianType ↔ E.IsOfPreabelianType := by
  have key {D E : PureDatum} (f : D ⟶ E) [IsIso f] (hD : D.IsOfPreabelianType) :
      E.IsOfPreabelianType := by
    have := (isIso_iff_isIso_comap f).mp inferInstance
    have hc := CommHopfAlgCat.isCentralIsogeny_of_isIso f.comap
    exact hD.of_injective_comap_of_isCentral f hc.injective hc.isCentral_kernelHopfIdeal
  exact ⟨key f, key (inv f)⟩

end PureDatum

/-! ### The connected datum of `SL₂` -/

/-- **The connected datum of `SL₂` is of preabelian type**, through the datum of `GL₂`, although no
member of its class lifts to a homomorphism `S → SL₂`
(`TauCeti.Shimura.ConnectedDatum.not_exists_lift_sl2`). -/
@[simp]
theorem ConnectedDatum.isOfPreabelianType_sl2 : ConnectedDatum.sl2.IsOfPreabelianType := by
  rw [ConnectedDatum.sl2_eq_toConnected]
  exact PureDatum.isOfHodgeType_gl2.isOfPreabelianType_toConnected _ _

end

end TauCeti.Shimura
