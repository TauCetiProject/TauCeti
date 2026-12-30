/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.AdjointHom
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.ConjugacyClass

/-!
# Connected Shimura data

A connected Shimura datum consists of a semisimple group `G` over `ℚ` and a `G^ad(ℝ)⁺`-conjugacy
class `X⁺` of homomorphisms `S → G^ad_ℝ` from the Deligne torus satisfying SV1–SV3. Here
`G^ad = G/Z(G)` is the adjoint group and `G^ad(ℝ)⁺` is the identity component of its real points.

The homomorphisms take values in the adjoint group, not in `G`. So a connected Shimura datum on `G`
depends only on `G^ad`, and it can be transported along a central cover `G → G'` in both
directions: the cover identifies the two adjoint groups. No member of `X⁺` is required to lift to
`G`, and in general none does; `SL₂` is an example, see
`TauCeti.Shimura.ConnectedDatum.not_exists_lift_sl2`.

## Main declarations

* `TauCeti.Shimura.ConnectedDatum`: connected Shimura data on a semisimple rational group.
* `TauCeti.Shimura.ConnectedDatum.ofHom`: the datum of a single homomorphism satisfying SV1–SV3.
* `TauCeti.Shimura.ConnectedDatum.adjointCongr`: transport along an isomorphism of adjoint groups.
* `TauCeti.Shimura.ConnectedDatum.centralCoverEquiv`: invariance under central covers.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definition 4.22
  and the discussion of Definition 4.4.
* P. Deligne, *Variétés de Shimura: interprétation modulaire, et techniques de construction de
  modèles canoniques*, 2.1.8.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

namespace IsAdjointShimuraHom

/-- If one member of a class under the identity component of the real points satisfies SV1–SV3, then
every member does. -/
theorem of_mem_connected_orbit {A : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}
    {h : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀}
    {X : ShimuraData.ConnectedConjugacyClass (CommHopfAlgCat.baseChange (K := ℝ) A.obj)}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) A.obj ⟶ S₀} (hh : IsAdjointShimuraHom h)
    (hX : h ∈ X.orbit) (hX' : h' ∈ X.orbit) : IsAdjointShimuraHom h' :=
  hh.of_mem_orbit (X.orbit_subset_orbit_toConjugacyClass hX)
    (X.orbit_subset_orbit_toConjugacyClass hX')

end IsAdjointShimuraHom

/-- **Connected Shimura data** on a semisimple rational group `G`: a conjugacy class `X⁺`, under
the identity component `G^ad(ℝ)⁺`, of homomorphisms from the Deligne torus to the real extension of
the adjoint group `G^ad`, all of whose members satisfy SV1–SV3. -/
@[ext]
structure ConnectedDatum (G : SemisimpleCommHopfAlgCat.{0} ℚ) where
  /-- The conjugacy class `X⁺` under the identity component of the real points of the adjoint
  group. -/
  X : ShimuraData.ConnectedConjugacyClass
    (CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj)
  /-- The members of `X⁺` satisfy SV1–SV3. -/
  isAdjointShimuraHom (h : X.orbit) : IsAdjointShimuraHom h.val

namespace ConnectedDatum

variable {G G' G'' : SemisimpleCommHopfAlgCat.{0} ℚ}

/-- The algebraic homomorphisms in the class of a connected Shimura datum. -/
abbrev Point (D : ConnectedDatum G) := D.X.orbit

/-- The class of a connected Shimura datum has a member. -/
instance (D : ConnectedDatum G) : Nonempty D.Point :=
  D.X.nonempty_orbit.to_subtype

/-- The connected Shimura datum of a homomorphism from the Deligne torus to the adjoint group
satisfying SV1–SV3. It suffices to check the axioms on this member of the class. -/
def ofHom (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) : ConnectedDatum G where
  X := ShimuraData.ConnectedConjugacyClass.ofHom h
  isAdjointShimuraHom x := hh.of_mem_connected_orbit
    (ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mpr rfl) x.property

/-- The class of the datum of a homomorphism is the class of that homomorphism. -/
@[simp]
theorem ofHom_X (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) :
    (ofHom h hh : ConnectedDatum G).X = ShimuraData.ConnectedConjugacyClass.ofHom h :=
  (rfl)

/-- The homomorphism used to construct a connected Shimura datum is a point of that datum. -/
def ofHom.point (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) : (ofHom h hh : ConnectedDatum G).Point :=
  ⟨h, ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mpr (ofHom_X h hh).symm⟩

/-- The defining point has the given homomorphism as its value. -/
@[simp]
theorem ofHom.coe_point (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) : (ofHom.point h hh : (ofHom h hh).Point).val = h :=
  (rfl)

/-- Every member of the class of a connected Shimura datum determines the datum. -/
@[simp]
theorem ofHom_point (D : ConnectedDatum G) (h : D.Point) :
    ofHom h.val (D.isAdjointShimuraHom h) = D :=
  ConnectedDatum.ext
    ((ofHom_X _ _).trans (ShimuraData.ConnectedConjugacyClass.mem_orbit_iff.mp h.property))

/-- The image of a connected Shimura datum under an isomorphism of adjoint groups. Use the
equivalence `adjointCongr`. -/
private def mapAdjointIso (e : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj)
    (D : ConnectedDatum G) : ConnectedDatum G' where
  X := ShimuraData.ConnectedConjugacyClass.mapEquiv ((Fℝ).mapIso e) D.X
  isAdjointShimuraHom x := by
    obtain ⟨h⟩ := (inferInstance : Nonempty D.Point)
    exact ((IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff e).mpr
      (D.isAdjointShimuraHom h)).of_mem_connected_orbit
      ((ShimuraData.ConnectedConjugacyClass.map_eq_iff_mem_orbit _ h).mp
        (ShimuraData.ConnectedConjugacyClass.mapEquiv_apply ((Fℝ).mapIso e) D.X).symm) x.property

private theorem mapAdjointIso_symm_mapAdjointIso
    (e : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj) (D : ConnectedDatum G) :
    (D.mapAdjointIso e).mapAdjointIso e.symm = D :=
  ConnectedDatum.ext <| by
    dsimp only [mapAdjointIso]
    rw [Functor.mapIso_symm, ← ShimuraData.ConnectedConjugacyClass.mapEquiv_symm,
      Equiv.symm_apply_apply]

/-- **Transport along an isomorphism of adjoint groups.** An isomorphism `G^ad ≅ G'^ad`, given in
coordinates by `e`, carries connected Shimura data on `G` to connected Shimura data on `G'`. No
homomorphism between `G` and `G'` is involved. -/
def adjointCongr (e : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj) :
    ConnectedDatum G ≃ ConnectedDatum G' where
  toFun D := D.mapAdjointIso e
  invFun D := D.mapAdjointIso e.symm
  left_inv := mapAdjointIso_symm_mapAdjointIso e
  right_inv := mapAdjointIso_symm_mapAdjointIso e.symm

section adjointCongr

variable (e : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj)

/-- The class of the transported datum consists of the composites with the isomorphism. -/
@[simp]
theorem adjointCongr_X (D : ConnectedDatum G) :
    (adjointCongr e D).X = D.X.map (CommHopfAlgCat.baseChangeMap e.hom) :=
  ShimuraData.ConnectedConjugacyClass.mapEquiv_apply ((Fℝ).mapIso e) D.X

/-- Transport of the datum of a homomorphism. -/
@[simp]
theorem adjointCongr_ofHom
    (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) :
    adjointCongr e (ofHom h hh : ConnectedDatum G) =
      ofHom (CommHopfAlgCat.baseChangeMap e.hom ≫ h)
        ((IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff e).mpr hh) :=
  ConnectedDatum.ext <| by
    rw [adjointCongr_X, ofHom_X, ofHom_X, ShimuraData.ConnectedConjugacyClass.map_ofHom]

/-- The inverse of transport is transport along the inverse isomorphism. -/
@[simp]
theorem adjointCongr_symm : (adjointCongr e).symm = adjointCongr e.symm :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem adjointCongr_refl :
    adjointCongr (Iso.refl G.obj.centerQuotient.obj) = Equiv.refl (ConnectedDatum G) :=
  Equiv.ext fun D ↦ ConnectedDatum.ext <| by
    rw [adjointCongr_X, Iso.refl_hom, Equiv.refl_apply]
    -- The object `(Fℝ).obj A` is `baseChange A` by `CommHopfAlgCat.baseChangeFunctor_obj`, which
    -- holds by definition and cannot be used to rewrite in the type of `D.X`.
    exact (congrArg D.X.map ((Fℝ).map_id _)).trans D.X.map_id

/-- Transport respects composition of isomorphisms of adjoint groups. -/
@[simp]
theorem adjointCongr_trans (e' : G''.obj.centerQuotient.obj ≅ G'.obj.centerQuotient.obj) :
    (adjointCongr e).trans (adjointCongr e') = adjointCongr (e' ≪≫ e) :=
  Equiv.ext fun D ↦ ConnectedDatum.ext <| by
    simp only [Equiv.trans_apply, adjointCongr_X, Iso.trans_hom,
      ← ShimuraData.ConnectedConjugacyClass.map_comp, ← (Fℝ).map_comp]

end adjointCongr

/-! ### Central covers -/

section centralCoverEquiv

variable (f : G'.obj.obj ⟶ G.obj.obj) (hf : Function.Injective f.hom)
  (hker : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)

/-- **Connected Shimura data are invariant under central covers.** A quotient homomorphism `G → G'`
of semisimple rational groups with central kernel induces a bijection between the connected Shimura
data on `G` and those on `G'`. It is transport along the induced isomorphism `G^ad ≅ G'^ad`, so the
members of the classes need not lift to `G`. The coordinate map `f` is injective because `G → G'`
is a quotient homomorphism. -/
def centralCoverEquiv : ConnectedDatum G ≃ ConnectedDatum G' :=
  adjointCongr (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker)

/-- The bijection of a central cover is transport along the isomorphism of adjoint groups. -/
theorem centralCoverEquiv_eq_adjointCongr :
    centralCoverEquiv f hf hker =
      adjointCongr (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker) :=
  (rfl)

/-- The class of the datum on the quotient `G'` is the image of the class of the datum on `G` under
the isomorphism of adjoint groups. -/
@[simp]
theorem centralCoverEquiv_X (D : ConnectedDatum G) :
    (centralCoverEquiv f hf hker D).X = D.X.map (CommHopfAlgCat.baseChangeMap
      (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker).hom) :=
  adjointCongr_X _ D

/-- The class of the datum on the cover `G` is the image of the class of the datum on the quotient
`G'` under the inverse isomorphism of adjoint groups. -/
@[simp]
theorem centralCoverEquiv_symm_X (D : ConnectedDatum G') :
    ((centralCoverEquiv f hf hker).symm D).X = D.X.map (CommHopfAlgCat.baseChangeMap
      (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker).inv) := by
  rw [centralCoverEquiv_eq_adjointCongr, adjointCongr_symm, adjointCongr_X, Iso.symm_hom]

/-- The bijection of a central cover on the datum of a homomorphism. -/
@[simp]
theorem centralCoverEquiv_ofHom
    (h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) :
    centralCoverEquiv f hf hker (ofHom h hh) =
      ofHom (CommHopfAlgCat.baseChangeMap
        (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker).hom ≫ h)
        ((IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff _).mpr hh) :=
  adjointCongr_ofHom _ h hh

/-- The inverse of the bijection of a central cover on the datum of a homomorphism. -/
@[simp]
theorem centralCoverEquiv_symm_ofHom
    (h : CommHopfAlgCat.baseChange (K := ℝ) G'.obj.centerQuotient.obj ⟶ S₀)
    (hh : IsAdjointShimuraHom h) :
    (centralCoverEquiv f hf hker).symm (ofHom h hh) =
      ofHom (CommHopfAlgCat.baseChangeMap
        (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker).inv ≫ h)
        ((IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff
          (G.property.reductive.centerQuotientIsoOfIsCentral f hf hker).symm).mpr hh) := by
  rw [centralCoverEquiv_eq_adjointCongr, adjointCongr_symm, adjointCongr_ofHom]

/-- When a member of the class of a datum on `G` does lift to a homomorphism `h : S → G_ℝ`, the
corresponding datum on `G'` is given by the composite `S → G_ℝ → G'_ℝ`. -/
theorem centralCoverEquiv_X_eq_ofHom {D : ConnectedDatum G}
    {h : CommHopfAlgCat.baseChange (K := ℝ) G.obj.obj ⟶ S₀}
    (hD : CommHopfAlgCat.baseChangeMap G.obj.centerQuotientι ≫ h ∈ D.X.orbit) :
    (centralCoverEquiv f hf hker D).X = ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap G'.obj.centerQuotientι ≫
        CommHopfAlgCat.baseChangeMap f ≫ h) := by
  rw [centralCoverEquiv_X, ShimuraData.ConnectedConjugacyClass.map_eq_iff_mem_orbit _ ⟨_, hD⟩,
    ShimuraData.ConnectedConjugacyClass.mem_orbit_iff]
  simp only [← (Fℝ).map_comp_assoc,
    reductiveCommHopfAlgProperty.centerQuotientIsoOfIsCentral_hom_comp]

/-- The identity cover induces the identity. -/
@[simp]
theorem centralCoverEquiv_id :
    centralCoverEquiv (𝟙 G.obj.obj) (CommHopfAlgCat.isCentralIsogeny_id G.obj.obj).injective
      (CommHopfAlgCat.isCentralIsogeny_id G.obj.obj).isCentral_kernelHopfIdeal =
        Equiv.refl (ConnectedDatum G) :=
  (centralCoverEquiv_eq_adjointCongr _ _ _).trans <|
    (congrArg adjointCongr G.property.reductive.centerQuotientIsoOfIsCentral_id).trans
      adjointCongr_refl

/-- The bijections of central covers respect composition. -/
@[simp]
theorem centralCoverEquiv_trans (g : G''.obj.obj ⟶ G'.obj.obj) (hg : Function.Injective g.hom)
    (hker' : (CommHopfAlgCat.kernelHopfIdeal g).IsCentral) :
    (centralCoverEquiv f hf hker).trans (centralCoverEquiv g hg hker') =
      centralCoverEquiv (g ≫ f) (hf.comp hg)
        (G.property.reductive.isCentral_kernelHopfIdeal_comp f hker g hker') := by
  simp only [centralCoverEquiv_eq_adjointCongr, adjointCongr_trans]
  exact congrArg adjointCongr (G.property.reductive.centerQuotientIsoOfIsCentral_trans f hf hker
    g hg hker')

end centralCoverEquiv

end ConnectedDatum

end

end TauCeti.Shimura
