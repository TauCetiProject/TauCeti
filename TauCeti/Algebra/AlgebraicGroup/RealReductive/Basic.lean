/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Topology.Algebra.Group.FiniteComponents
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.RealComponents

/-!
# Real reductive data

A **real reductive datum** is a connected reductive group `𝐆` over `ℝ` together with an open
subgroup `G` of the group of real points `𝐆(ℝ)`, for the topology of the real points. This is the
class of real reductive groups which contains both `𝐆(ℝ)` and its identity component, such as
`PGL₂(ℝ)` and `PSL₂(ℝ)`.

The group `𝐆` is given by its coordinate Hopf algebra, of finite type over `ℝ`, and `𝐆(ℝ)` is the
convolution group `WithConv (H →ₐ[ℝ] ℝ)` with the point topology. The real points of an affine
variety have finitely many connected components, so `G` contains the identity component of `𝐆(ℝ)`,
has finite index in `𝐆(ℝ)`, and has finitely many components.

A morphism of data is a homomorphism of real algebraic groups that maps the first open subgroup into
the second. Data form a category, in which each datum lies between the datum of the identity
component and the datum of all real points.

This algebraic notion remembers `𝐆`. It is therefore finer than notions of real reductive Lie group
phrased in terms of the Lie group `G` alone.

## Main definitions

* `TauCeti.RealReductiveDatum`: a connected reductive real group and an open subgroup of its real
  points.
* `TauCeti.RealReductiveDatum.Hom`: morphisms of data.
* `TauCeti.RealReductiveDatum.Hom.pointsHom`: the continuous homomorphism of real groups induced
  by a morphism.
* `TauCeti.RealReductiveDatum.full`, `TauCeti.RealReductiveDatum.identityComponent`: the data of all
  real points and of the identity component.

## Main results

* `TauCeti.RealReductiveDatum.connectedComponentOfOne_le`: the open subgroup contains the identity
  component of the real points.
* `TauCeti.RealReductiveDatum.instFiniteIndexPoints`: it has finite index in the real points.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Chapter VI, §§1-2.
-/

public section

open CategoryTheory WithConv
open scoped TauCeti.PointTopology

namespace TauCeti

/-- A **real reductive datum**: a connected reductive group over `ℝ`, given by its coordinate Hopf
algebra, and an open subgroup of its group of real points. Connectedness is geometric
connectedness and is part of `reductiveCommHopfAlgProperty`; the group of real points need not be
connected. -/
structure RealReductiveDatum where
  /-- The coordinate Hopf algebra of the real algebraic group. -/
  coordinateRing : FiniteTypeCommHopfAlgCat.{0, 0} ℝ
  /-- The algebraic group is connected and reductive. -/
  reductive : reductiveCommHopfAlgProperty ℝ coordinateRing
  /-- The open subgroup of the real points. -/
  points : OpenSubgroup (WithConv (coordinateRing →ₐ[ℝ] ℝ))

section Points

variable {H₁ H₂ : FiniteTypeCommHopfAlgCat.{0, 0} ℝ}

private theorem mapDomain_id_mem {U V : OpenSubgroup (WithConv (H₁ →ₐ[ℝ] ℝ))} (h : U ≤ V)
    {g : WithConv (H₁ →ₐ[ℝ] ℝ)} (hg : g ∈ U) : BialgHom.mapDomain (BialgHom.id ℝ H₁) g ∈ V := by
  simpa using h hg

private theorem mapDomain_mem_identityComponent (φ : H₂ →ₐc[ℝ] H₁) {g : WithConv (H₁ →ₐ[ℝ] ℝ)}
    (hg : g ∈ OpenSubgroup.identityComponent (WithConv (H₁ →ₐ[ℝ] ℝ))) :
    BialgHom.mapDomain φ g ∈ OpenSubgroup.identityComponent (WithConv (H₂ →ₐ[ℝ] ℝ)) :=
  (OpenSubgroup.mem_identityComponent _).mpr <|
    Subgroup.map_connectedComponentOfOne_le (BialgHom.continuous_mapDomain φ)
      (Subgroup.mem_map_of_mem _ ((OpenSubgroup.mem_identityComponent _).mp hg))

end Points

namespace RealReductiveDatum

variable (D E K : RealReductiveDatum)

/-- The group of real points of the algebraic group of a real reductive datum has finitely many
connected components. -/
instance instFiniteConnectedComponentsRealPoints :
    Finite (ConnectedComponents (WithConv (D.coordinateRing →ₐ[ℝ] ℝ))) :=
  inferInstance

/-- The open subgroup of a real reductive datum contains the identity component of the group of real
points. -/
theorem connectedComponentOfOne_le :
    Subgroup.connectedComponentOfOne (WithConv (D.coordinateRing →ₐ[ℝ] ℝ)) ≤ D.points :=
  Subgroup.connectedComponentOfOne_le_of_isOpen D.points.isOpen

/-- The open subgroup of a real reductive datum has finite index in the group of real points. -/
instance instFiniteIndexPoints :
    (D.points : Subgroup (WithConv (D.coordinateRing →ₐ[ℝ] ℝ))).FiniteIndex :=
  D.points.finiteIndex_of_finite_connectedComponents

/-- A **morphism of real reductive data** is a homomorphism of real algebraic groups, given by the
bialgebra homomorphism of coordinate rings in the opposite direction, that maps the first open
subgroup into the second. -/
@[ext]
structure Hom where
  /-- The homomorphism of coordinate rings. -/
  comap : E.coordinateRing →ₐc[ℝ] D.coordinateRing
  /-- The homomorphism maps the first open subgroup into the second. -/
  mapDomain_mem : ∀ g ∈ D.points, BialgHom.mapDomain comap g ∈ E.points

/-- Real reductive data and their morphisms form a category. -/
instance category : Category RealReductiveDatum where
  Hom := Hom
  id D := ⟨BialgHom.id ℝ D.coordinateRing, fun g hg ↦ by simpa using hg⟩
  comp f g := ⟨f.comap.comp g.comap, fun x hx ↦ by
    simpa [BialgHom.mapDomain_comp] using g.mapDomain_mem _ (f.mapDomain_mem x hx)⟩

variable {D E K}

/-- Morphisms of real reductive data are equal when their homomorphisms of coordinate rings are. -/
@[ext]
theorem hom_ext {f g : D ⟶ E} (h : f.comap = g.comap) : f = g :=
  Hom.ext h

/-- The identity morphism is the identity on coordinate rings. -/
@[simp]
theorem comap_id : Hom.comap (𝟙 D) = BialgHom.id ℝ D.coordinateRing := (rfl)

/-- Composition of morphisms is composition of the homomorphisms of coordinate rings in the
opposite order. -/
@[simp]
theorem comap_comp (f : D ⟶ E) (g : E ⟶ K) : Hom.comap (f ≫ g) = f.comap.comp g.comap := (rfl)

/-- The continuous homomorphism between the open subgroups of real points induced by a morphism of
real reductive data. -/
noncomputable def Hom.pointsHom (f : D.Hom E) : D.points →ₜ* E.points where
  toFun g := ⟨BialgHom.mapDomain f.comap g.val, f.mapDomain_mem g g.property⟩
  map_one' := Subtype.ext (map_one (BialgHom.mapDomain f.comap))
  map_mul' g h := Subtype.ext (map_mul (BialgHom.mapDomain f.comap) g.val h.val)
  continuous_toFun :=
    ((BialgHom.continuous_mapDomain f.comap).comp continuous_subtypeVal).subtype_mk _

/-- The homomorphism of open subgroups is the restriction of the homomorphism of real points. -/
@[simp]
theorem Hom.coe_pointsHom_apply (f : D.Hom E) (g : D.points) :
    (f.pointsHom g : WithConv (E.coordinateRing →ₐ[ℝ] ℝ)) =
      BialgHom.mapDomain f.comap g.val := (rfl)

/-- The identity morphism induces the identity on the open subgroup of real points. -/
@[simp]
theorem pointsHom_id : Hom.pointsHom (𝟙 D) = ContinuousMonoidHom.id D.points := by
  ext g : 2
  simp

/-- The homomorphisms of open subgroups are functorial. -/
@[simp]
theorem pointsHom_comp (f : D ⟶ E) (g : E ⟶ K) :
    Hom.pointsHom (f ≫ g) = (Hom.pointsHom g).comp (Hom.pointsHom f) := by
  ext x : 2
  simp [BialgHom.mapDomain_comp]

variable (D)

/-- The real reductive datum of all real points of the algebraic group of a datum. -/
@[expose, simps]
noncomputable def full : RealReductiveDatum where
  coordinateRing := D.coordinateRing
  reductive := D.reductive
  points := ⊤

/-- The real reductive datum of the identity component of the real points of the algebraic group of
a datum. -/
@[expose, simps]
noncomputable def identityComponent : RealReductiveDatum where
  coordinateRing := D.coordinateRing
  reductive := D.reductive
  points := OpenSubgroup.identityComponent _

/-- A real reductive datum maps to the datum of all real points. -/
def toFull : D ⟶ D.full where
  comap := BialgHom.id ℝ D.coordinateRing
  mapDomain_mem _ _ := OpenSubgroup.mem_top _

/-- The datum of the identity component maps to every datum with the same algebraic group. -/
def fromIdentityComponent : D.identityComponent ⟶ D where
  comap := BialgHom.id ℝ D.coordinateRing
  mapDomain_mem _ hg := mapDomain_id_mem (OpenSubgroup.identityComponent_le D.points) hg

/-- The map to the datum of all real points is the identity on coordinate rings. -/
@[simp]
theorem comap_toFull : D.toFull.comap = BialgHom.id ℝ D.coordinateRing := (rfl)

/-- The map from the datum of the identity component is the identity on coordinate rings. -/
@[simp]
theorem comap_fromIdentityComponent :
    D.fromIdentityComponent.comap = BialgHom.id ℝ D.coordinateRing := (rfl)

variable {D}

/-- A homomorphism of the algebraic groups of two data is a morphism between the data of the
identity components. -/
def homIdentityComponent (φ : E.coordinateRing →ₐc[ℝ] D.coordinateRing) :
    D.identityComponent ⟶ E.identityComponent where
  comap := φ
  mapDomain_mem _ hg := mapDomain_mem_identityComponent φ hg

/-- The morphism of identity components is the given homomorphism on coordinate rings. -/
@[simp]
theorem comap_homIdentityComponent (φ : E.coordinateRing →ₐc[ℝ] D.coordinateRing) :
    (homIdentityComponent φ).comap = φ := (rfl)

end RealReductiveDatum

end TauCeti
