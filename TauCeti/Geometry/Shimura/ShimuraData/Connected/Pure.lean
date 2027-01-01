/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Semisimple
public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.Connected.Basic
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Connected Shimura data and pure Shimura data

Let `(G, X)` be a pure Shimura datum and `h` a member of `X`. The composite of `h` with
`G → G^ad` satisfies SV1–SV3, and the derived group `G_der` has the same adjoint group as `G`. So
`h` determines a connected Shimura datum on `G_der`, whose class is the `G^ad(ℝ)⁺`-conjugacy class
of `S → G_ℝ → G^ad_ℝ`. It does not change when `h` is conjugated by an element of `G(ℝ)` with image
in `G^ad(ℝ)⁺`, for instance by an element of `G(ℝ)⁺`. The same construction
applies to every semisimple group with a chosen isomorphism of its adjoint group with `G^ad`.

Conversely, a connected Shimura datum on `G` gives a pure Shimura datum on `G^ad`, by enlarging the
class to a full `G^ad(ℝ)`-conjugacy class. Starting from a member of a pure datum, the two
constructions recover the adjoint datum.

## Main declarations

* `TauCeti.Shimura.PureDatum.toConnected`: the connected Shimura datum of a member of a pure Shimura
  datum, on a semisimple group with the same adjoint group.
* `TauCeti.Shimura.PureDatum.toConnected_mapPoint`: a morphism of data `f` carries the connected
  datum of a member `h` to that of its image `f(h)`, through a compatible morphism of adjoint
  groups.
* `TauCeti.Shimura.PureDatum.toConnectedDerived`: the case of the derived group.
* `TauCeti.Shimura.ConnectedDatum.toPureDatum`: the pure Shimura datum on the adjoint group.
* `TauCeti.Shimura.PureDatum.adjointIsoToPureDatum`: the comparison with the adjoint datum.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Proposition 5.7
  and Corollary 5.8.
-/

public section

open CategoryTheory

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

namespace PureDatum

variable (D : PureDatum) {G G' : SemisimpleCommHopfAlgCat.{0} ℚ}

section toConnected

variable (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj)

/-- **The connected Shimura datum of a member of a pure Shimura datum** `(G, X)`, on a semisimple
group whose adjoint group is identified with `G^ad` by `e`: the class of the composite
`S → G_ℝ → G^ad_ℝ` under the identity component of the real points. -/
def toConnected (h : D.Point) : ConnectedDatum G :=
  .ofHom (CommHopfAlgCat.baseChangeMap e.hom ≫
      CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val)
    ((IsAdjointShimuraHom.baseChangeMap_iso_hom_comp_iff e).mpr
      (D.isAdjointShimuraHom_centerQuotientι_comp h))

/-- The class of the connected Shimura datum of a member `h` is the class of the composite of `h`
with the projection to the adjoint group. -/
@[simp]
theorem toConnected_X (h : D.Point) :
    (D.toConnected e h).X = ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap e.hom ≫
        CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val) :=
  ConnectedDatum.ofHom_X _ _

/-- The composite of a member `h` of a pure Shimura datum with the projection to the adjoint group,
as a point of the connected Shimura datum of `h`. -/
def toConnected.point (h : D.Point) : (D.toConnected e h).Point :=
  ConnectedDatum.ofHom.point _ _

/-- The defining point of the connected Shimura datum of `h` is the composite of `h` with the
projection to the adjoint group. -/
@[simp]
theorem toConnected.coe_point (h : D.Point) :
    (toConnected.point D e h).val = CommHopfAlgCat.baseChangeMap e.hom ≫
      CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val :=
  ConnectedDatum.ofHom.coe_point _ _

/-- The connected Shimura datum of a member of `X` is unchanged under conjugation by the real points
of `G` whose image in `G^ad(ℝ)` lies in the identity component `G^ad(ℝ)⁺`. -/
theorem toConnected_smul
    {g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)}
    (hg : BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι).hom g ∈
      Subgroup.connectedComponentOfOne _) (h : D.Point) :
    D.toConnected e (g • h) = D.toConnected e h := by
  refine ConnectedDatum.ext ?_
  rw [toConnected_X, toConnected_X,
    ← ShimuraData.ConnectedConjugacyClass.map_ofHom (CommHopfAlgCat.baseChangeMap e.hom),
    ← ShimuraData.ConnectedConjugacyClass.map_ofHom (CommHopfAlgCat.baseChangeMap e.hom)]
  -- The action on the members of a class is by definition the action on homomorphisms.
  exact congrArg _ (ShimuraData.ConnectedConjugacyClass.ofHom_eq_ofHom_iff.mpr
    ⟨_, hg, (CommHopfAlgCat.Hom.comp_smul _ g h.val).symm⟩)

/-- The connected Shimura datum of a member of `X` is unchanged under conjugation by the identity
component of `G(ℝ)`. -/
theorem toConnected_smul_of_mem_connectedComponentOfOne
    {g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)}
    (hg : g ∈ Subgroup.connectedComponentOfOne _) (h : D.Point) :
    D.toConnected e (g • h) = D.toConnected e h :=
  D.toConnected_smul e (Subgroup.map_connectedComponentOfOne_le
    (BialgHom.continuous_mapDomain _) (Subgroup.mem_map_of_mem _ hg)) h

/-- Transport of the connected Shimura datum of a member of a pure Shimura datum. -/
@[simp]
theorem adjointCongr_toConnected (e' : G'.obj.centerQuotient.obj ≅ G.obj.centerQuotient.obj)
    (h : D.Point) :
    ConnectedDatum.adjointCongr e' (D.toConnected e h) = D.toConnected (e' ≪≫ e) h := by
  refine ConnectedDatum.ext ?_
  simp only [ConnectedDatum.adjointCongr_X, toConnected_X,
    ShimuraData.ConnectedConjugacyClass.map_ofHom, Iso.trans_hom,
    ← (Fℝ).map_comp_assoc, Category.assoc]

/-- **Connected data of members along a morphism of data.** Let `f : (G, X) → (G', X')` be a
morphism of pure Shimura data and `g : G^ad → G'^ad` a homomorphism of adjoint groups compatible
with `f` and the projections. If isomorphisms `e : H^ad ≅ G'^ad` and `e' : H^ad ≅ G^ad` are
compatible with `g`, then `f` carries the connected datum of a member `h` of `X` to that of
`f(h)`. -/
theorem toConnected_mapPoint {D E : PureDatum} (f : D ⟶ E)
    (g : E.G.obj.centerQuotient.obj ⟶ D.G.obj.centerQuotient.obj)
    (hg : g ≫ D.G.obj.centerQuotientι = E.G.obj.centerQuotientι ≫ f.comap)
    (e : G.obj.centerQuotient.obj ≅ E.G.obj.centerQuotient.obj)
    (e' : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj)
    (he : e.hom ≫ g = e'.hom) (h : D.Point) :
    E.toConnected e (f.mapPoint h) = D.toConnected e' h := by
  refine ConnectedDatum.ext ?_
  rw [toConnected_X, toConnected_X, Hom.coe_mapPoint, ← he]
  have hR := congrArg (CommHopfAlgCat.baseChangeMap (K := ℝ)) hg
  simp only [CommHopfAlgCat.baseChangeMap_comp] at hR
  simp only [CommHopfAlgCat.baseChangeMap_comp, Category.assoc, reassoc_of% hR]

end toConnected

/-- **The connected Shimura datum on the derived group** of a member of a pure Shimura datum
`(G, X)`. The derived group has the same adjoint group as `G`. -/
def toConnectedDerived (h : D.Point) : ConnectedDatum D.G.derived :=
  D.toConnected D.G.property.centerQuotientDerivedIso.symm h

/-- The connected Shimura datum on the derived group is defined by the isomorphism of the adjoint
group of the derived group with `G^ad`. -/
theorem toConnectedDerived_eq_toConnected (h : D.Point) :
    D.toConnectedDerived h = D.toConnected D.G.property.centerQuotientDerivedIso.symm h :=
  (rfl)

/-- The class of the connected Shimura datum on the derived group is the class of the composite of
`h` with the projection to `G^ad`, read in the adjoint group of the derived group. -/
@[simp]
theorem toConnectedDerived_X (h : D.Point) :
    (D.toConnectedDerived h).X = ShimuraData.ConnectedConjugacyClass.ofHom
      (CommHopfAlgCat.baseChangeMap D.G.property.centerQuotientDerivedIso.inv ≫
        CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val) := by
  rw [toConnectedDerived_eq_toConnected, toConnected_X, Iso.symm_hom]

/-- The composite of a member `h` of a pure Shimura datum with the projection to `G^ad`, as a point
of the connected Shimura datum of `h` on the derived group. -/
def toConnectedDerived.point (h : D.Point) : (D.toConnectedDerived h).Point :=
  toConnected.point D _ h

/-- The defining point of the connected Shimura datum of `h` on the derived group is the composite
of `h` with the projection to `G^ad`, read in the adjoint group of the derived group. -/
@[simp]
theorem toConnectedDerived.coe_point (h : D.Point) :
    (toConnectedDerived.point D h).val =
      CommHopfAlgCat.baseChangeMap D.G.property.centerQuotientDerivedIso.inv ≫
        CommHopfAlgCat.baseChangeMap D.G.obj.centerQuotientι ≫ h.val :=
  toConnected.coe_point D _ h

end PureDatum

namespace ConnectedDatum

variable {G : SemisimpleCommHopfAlgCat.{0} ℚ} (D : ConnectedDatum G)

/-- **The pure Shimura datum of a connected Shimura datum** `(G, X⁺)`: the adjoint group `G^ad` with
the full `G^ad(ℝ)`-conjugacy class containing `X⁺`. -/
@[expose, simps! G X]
def toPureDatum : PureDatum :=
  .ofAdjoint ⟨G.obj, G.property.reductive⟩ D.X.toConjugacyClass <| by
    obtain ⟨h⟩ := (inferInstance : Nonempty D.Point)
    exact ⟨h, D.X.orbit_subset_orbit_toConjugacyClass h.property, D.isAdjointShimuraHom h⟩

end ConnectedDatum

/-- **Recovery of the adjoint datum.** Enlarging the class of the connected Shimura datum of a
member of `(G, X)` to a full conjugacy class gives the adjoint datum `(G^ad, X^ad)`. -/
def PureDatum.adjointIsoToPureDatum (D : PureDatum) {G : SemisimpleCommHopfAlgCat.{0} ℚ}
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) (h : D.Point) :
    D.adjoint ≅ (D.toConnected e h).toPureDatum :=
  let f : D.adjoint ⟶ (D.toConnected e h).toPureDatum :=
    { comap := e.hom
      map_X := by
        refine (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ (D.toAdjoint.mapPoint h)).mpr ?_
        rw [ShimuraData.ConjugacyClass.mem_orbit_iff, ConnectedDatum.toPureDatum_X,
          PureDatum.toConnected_X, ShimuraData.ConnectedConjugacyClass.toConjugacyClass_ofHom,
          PureDatum.Hom.coe_mapPoint, PureDatum.toAdjoint_comap]
        -- It remains to identify the functor maps with `baseChangeMap`. The rewrite with
        -- `CommHopfAlgCat.baseChangeFunctor_map` does not apply, because the groups are here those
        -- of the bundled data `D.adjoint` and `toPureDatum`, which unfold to center quotients.
        rfl }
  -- The groups of `D.adjoint` and `toPureDatum` are the center quotients by definition.
  have : IsIso f := (PureDatum.isIso_iff_isIso_comap f).mpr (inferInstanceAs (IsIso e.hom))
  asIso f

/-- The isomorphism with the adjoint datum is given by the identification of adjoint groups. -/
@[simp]
theorem PureDatum.adjointIsoToPureDatum_hom_comap (D : PureDatum)
    {G : SemisimpleCommHopfAlgCat.{0} ℚ}
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) (h : D.Point) :
    (D.adjointIsoToPureDatum e h).hom.comap = e.hom :=
  (rfl)

/-- The inverse of the isomorphism with the adjoint datum is given by the inverse identification of
adjoint groups. -/
@[simp]
theorem PureDatum.adjointIsoToPureDatum_inv_comap (D : PureDatum)
    {G : SemisimpleCommHopfAlgCat.{0} ℚ}
    (e : G.obj.centerQuotient.obj ≅ D.G.obj.centerQuotient.obj) (h : D.Point) :
    (D.adjointIsoToPureDatum e h).inv.comap = e.inv := by
  have h' := congrArg Hom.comap (D.adjointIsoToPureDatum e h).inv_hom_id
  rw [comp_comap, id_comap, adjointIsoToPureDatum_hom_comap] at h'
  -- The groups of `D.adjoint` and `toPureDatum` are the center quotients by definition.
  exact (Iso.hom_comp_eq_id e).mp h'

end

end TauCeti.Shimura
