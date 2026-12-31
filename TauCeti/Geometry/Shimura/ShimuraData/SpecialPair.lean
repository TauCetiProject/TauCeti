/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Connected
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Special pairs in pure Shimura data

A special pair consists of a point of the marked class and a rational subtorus through
which it factors. We record the subtorus by its defining Hopf ideal, so equality of pairs
is independent of a presentation of the subtorus. The lift of the point is unique.

Under a morphism of data the composite from the torus need no longer be an immersion.
We take its image via `TauCeti.CommHopfAlgCat.imageι` and retain the induced map
of torus data. This is the map needed to compare reciprocity laws at special points.

The Mumford–Tate criterion identifies the smallest possible torus
using the connectedness of the Mumford–Tate group and Cartier’s smoothness theorem.

See J. S. Milne, *Introduction to Shimura varieties*, Definition 12.5 and §13.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

noncomputable section

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- A special pair in a pure datum consists of a point and a rational subtorus containing
its Mumford–Tate group. Inclusion of subgroups reverses inclusion of defining ideals. -/
@[ext]
structure SpecialPair (D : PureDatum) where
  /-- The homomorphism in the marked class. -/
  point : D.Point
  /-- The ideal of the closed rational subgroup. -/
  ideal : HopfIdeal ℚ D.G.obj.obj
  /-- The subgroup is a torus. -/
  isTorus : torusCommHopfAlgProperty ℚ (FiniteTypeCommHopfAlgCat.quotient D.G.obj ideal)
  /-- The homomorphism factors through the real extension of the subgroup. -/
  le_mumfordTateHopfIdeal : ideal ≤ DeligneTorus.mumfordTateHopfIdeal point.val

variable {D E F : PureDatum}

namespace SpecialPair

variable (P : D.SpecialPair)

/-- The rational torus of a special pair, with its quotient coordinate algebra. -/
abbrev torus : TorusCommHopfAlgCat ℚ :=
  ⟨FiniteTypeCommHopfAlgCat.quotient D.G.obj P.ideal, P.isTorus⟩

/-- The homomorphism from the Deligne torus to the real extension of the special torus. -/
def lift : (Fℝ).obj P.torus.obj.obj ⟶ S₀ :=
  CommHopfAlgCat.baseChangeLiftQuotient P.ideal P.point.val
    (DeligneTorus.le_mumfordTateHopfIdeal_iff.mp P.le_mumfordTateHopfIdeal)

/-- The lift recovers the marked point under the torus inclusion. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_lift :
    (Fℝ).map (CommHopfAlgCat.mkQuotient D.G.obj.obj P.ideal) ≫ P.lift = P.point.val :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient _ _ _

/-- The factorization of a special point through its specified torus is unique. -/
theorem lift_unique (h : (Fℝ).obj P.torus.obj.obj ⟶ S₀)
    (hh : (Fℝ).map (CommHopfAlgCat.mkQuotient D.G.obj.obj P.ideal) ≫ h = P.point.val) :
    h = P.lift :=
  CommHopfAlgCat.baseChangeLiftQuotient_unique _ _ _ _ hh

/-- The torus datum associated to a special pair. -/
abbrev datum : PureDatum := ofTorus P.torus P.lift

/-- The closed immersion of the torus datum of a special pair into the ambient datum. -/
def inclusion : P.datum ⟶ D :=
  ofTorus.homMk (CommHopfAlgCat.mkQuotient _ P.ideal) P.point P.baseChangeMap_mkQuotient_comp_lift

/-- The comorphism of the inclusion is the quotient by the defining ideal. -/
@[simp]
theorem inclusion_comap :
    P.inclusion.comap = CommHopfAlgCat.mkQuotient D.G.obj.obj P.ideal :=
  ofTorus.homMk_comap ..

/-- The unique point of the torus datum maps to the point of the pair. -/
@[simp]
theorem inclusion_mapPoint (x : P.datum.Point) :
    P.inclusion.mapPoint x = P.point :=
  ofTorus.homMk_mapPoint ..

section

variable {T : TorusCommHopfAlgCat ℚ} {h : (Fℝ).obj T.obj.obj ⟶ S₀}
  (f : ofTorus T h ⟶ D)

/-- A morphism from a torus datum gives a special pair with the image torus.
This works even if the morphism has positive-dimensional kernel. -/
-- The ideal must reduce to the kernel in the source type of the image inclusion.
@[expose]
def ofTorusHom : D.SpecialPair where
  point := f.mapPoint (ofTorus.point T h)
  ideal := HopfIdeal.ker f.comap.hom
  isTorus := T.property.of_injective
    (ObjectProperty.homMk (CommHopfAlgCat.imageι f.comap))
    (CommHopfAlgCat.imageι_injective f.comap)
  le_mumfordTateHopfIdeal := by
    rw [DeligneTorus.le_mumfordTateHopfIdeal_iff, Hom.coe_mapPoint]
    have hker := CommHopfAlgCat.baseChangeHopfIdeal_toIdeal_le_ker_baseChangeMap
      (K := ℝ) (HopfIdeal.ker f.comap.hom) f.comap (HopfIdeal.ker_toIdeal _).le
    rw [CommHopfAlgCat.hom_comp]
    apply hker.trans
    simpa only [HopfIdeal.ker_toIdeal, AlgHom.toRingHom_eq_coe] using
      HopfIdeal.toIdeal_le_toIdeal.mpr
        (HopfIdeal.ker_le_ker_comp (CommHopfAlgCat.baseChangeMap (K := ℝ) f.comap).hom
          (ofTorus.point T h).val.hom)

/-- The point of the image pair is the image of the unique source point. -/
@[simp]
theorem ofTorusHom_point :
    (ofTorusHom f).point = f.mapPoint (ofTorus.point T h) :=
  (rfl)

/-- The defining ideal of the image is the kernel of the coordinate morphism. -/
@[simp]
theorem ofTorusHom_ideal : (ofTorusHom f).ideal = HopfIdeal.ker f.comap.hom :=
  (rfl)

end

/-- The image of a special pair under a morphism of pure Shimura data. -/
-- The coordinate algebra in mapTorus_comap must reduce to the image quotient.
@[expose]
def map (f : D ⟶ E) : E.SpecialPair :=
  ofTorusHom (P.inclusion ≫ f)

/-- The image pair lies over the image of the original point. -/
@[simp]
theorem map_point (f : D ⟶ E) : (P.map f).point = f.mapPoint P.point := by
  rw [map, ofTorusHom_point, comp_mapPoint, inclusion_mapPoint]

/-- The ideal of the image torus is the inverse image of the ideal of the source torus. -/
@[simp]
theorem map_ideal (f : D ⟶ E) : (P.map f).ideal = P.ideal.comap f.comap.hom := by
  rw [map, ofTorusHom_ideal, comp_comap, CommHopfAlgCat.hom_comp, HopfIdeal.ker_comp]
  apply congrArg (fun I ↦ HopfIdeal.comap I f.comap.hom)
  erw [inclusion_comap, CommHopfAlgCat.hom_mkQuotient, HopfIdeal.ker_mkBialgHom]

/-- Mapping by the identity preserves a special pair. -/
@[simp]
theorem map_id : P.map (𝟙 D) = P := by
  apply SpecialPair.ext
  · rw [map_point, id_mapPoint]
  · rw [map_ideal, id_comap]
    exact P.ideal.comap_id

/-- Taking the image of a special pair respects composition. -/
@[simp]
theorem map_comp (f : D ⟶ E) (g : E ⟶ F) : P.map (f ≫ g) = (P.map f).map g := by
  apply SpecialPair.ext
  · simp only [map_point, comp_mapPoint]
  · simp only [map_ideal, comp_comap, CommHopfAlgCat.hom_comp, HopfIdeal.comap_comap]

/-- If a morphism `g` from the torus datum of `P` to `E` factors on coordinate algebras through the
torus of a special pair `Q`, and maps the point of `P` to the point of `Q`, then the factorization
carries the lift of `P` to the lift of `Q`. -/
private theorem map_comp_lift_of_factorization (Q : E.SpecialPair) (g : P.datum ⟶ E)
    (i : Q.torus.obj.obj ⟶ P.datum.G.obj.obj)
    (hi : CommHopfAlgCat.mkQuotient _ Q.ideal ≫ i = g.comap)
    (hx : g.mapPoint (ofTorus.point P.torus P.lift) = Q.point) :
    (Fℝ).map i ≫ (ofTorus.point P.torus P.lift).val = Q.lift := by
  apply Q.lift_unique
  rw [← Category.assoc, ← (Fℝ).map_comp, hi, ← Hom.coe_mapPoint, hx]

/-- The quotient map to the image torus, as a morphism of torus data. -/
def mapTorus (f : D ⟶ E) : P.datum ⟶ (P.map f).datum :=
  ofTorus.map (CommHopfAlgCat.imageι (P.inclusion ≫ f).comap) <| by
    have h := P.map_comp_lift_of_factorization (P.map f) (P.inclusion ≫ f) _
      (CommHopfAlgCat.mkImage_comp_imageι (P.inclusion ≫ f).comap)
      (by rw [comp_mapPoint, inclusion_mapPoint, map_point])
    rwa [coe_point_ofTorus, CommHopfAlgCat.baseChangeFunctor_map] at h

/-- The coordinate map of the quotient onto the image torus is the image inclusion. -/
@[simp]
theorem mapTorus_comap (f : D ⟶ E) :
    (P.mapTorus f).comap = CommHopfAlgCat.imageι (P.inclusion ≫ f).comap :=
  ofTorus.map_comap ..

/-- The torus map and the ambient morphism commute with both closed immersions. -/
@[reassoc (attr := simp)]
theorem mapTorus_comp_inclusion (f : D ⟶ E) :
    P.mapTorus f ≫ (P.map f).inclusion = P.inclusion ≫ f := by
  apply hom_ext
  rw [comp_comap, inclusion_comap, mapTorus_comap]
  -- The ideal of the image pair reduces to the kernel of the composite coordinate map.
  exact CommHopfAlgCat.mkImage_comp_imageι (P.inclusion ≫ f).comap

/-- A morphism `f : (G, X) → (G', X')` sends a point of the torus of a special pair, viewed in `G`,
to its image in the image torus, viewed in `G'`. -/
theorem mapDomain_comap_mapDomain_inclusion_comap (f : D ⟶ E) {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : WithConv (P.datum.G.obj.obj →ₐ[ℚ] R)) :
    BialgHom.mapDomain f.comap.hom (BialgHom.mapDomain P.inclusion.comap.hom x) =
      BialgHom.mapDomain (P.map f).inclusion.comap.hom
        (BialgHom.mapDomain (P.mapTorus f).comap.hom x) := by
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← BialgHom.mapDomain_comp]
  have h := congrArg Hom.comap (P.mapTorus_comp_inclusion f)
  rw [comp_comap, comp_comap] at h
  exact congr(BialgHom.mapDomain (CommHopfAlgCat.Hom.hom $h) x).symm

/-- The map to the image torus carries the lifted Deligne torus homomorphism to the
lift for the image pair. In particular this compares the individual cocharacters. -/
-- Match the composite before mapTorus_comap simplifies its first factor.
@[reassoc (attr := simp↓)]
theorem baseChangeMap_mapTorus_comap_comp_lift (f : D ⟶ E) :
    (Fℝ).map (P.mapTorus f).comap ≫ P.lift = (P.map f).lift := by
  have h := coe_point_ofTorus (P.map f).torus (P.map f).lift
    ((P.mapTorus f).mapPoint (ofTorus.point P.torus P.lift))
  rw [Hom.coe_mapPoint, coe_point_ofTorus] at h
  exact h

/-- The morphism onto the image torus is faithfully flat. -/
theorem faithfullyFlat_mapTorus_comap (f : D ⟶ E) :
    (P.mapTorus f).comap.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [mapTorus_comap]
  exact CommHopfAlgCat.faithfullyFlat_imageι (P.inclusion ≫ f).comap

/-- The closed immersion of a special pair is a monomorphism of Shimura data. -/
instance : Mono P.inclusion where
  right_cancellation g h he := by
    apply hom_ext
    apply CommHopfAlgCat.mkQuotient_hom_ext
    have hc := congrArg Hom.comap he
    rw [comp_comap, comp_comap, inclusion_comap] at hc
    exact hc

end SpecialPair

/-- A point is special if it factors through a rational subtorus. -/
def IsSpecial (x : D.Point) : Prop := ∃ P : D.SpecialPair, P.point = x

/-- Specialness is witnessed by a special pair over the given point. -/
theorem isSpecial_def (x : D.Point) : IsSpecial x ↔ ∃ P : D.SpecialPair, P.point = x :=
  (Iff.rfl)

/-- The point of a special pair is special. -/
@[simp]
theorem SpecialPair.isSpecial (P : D.SpecialPair) : IsSpecial P.point :=
  ⟨P, rfl⟩

/-- A point is special precisely when it is the image of the point of a torus datum
under a closed immersion. Surjectivity is on coordinate algebras. -/
theorem isSpecial_iff (x : D.Point) :
    IsSpecial x ↔ ∃ (T : TorusCommHopfAlgCat ℚ) (h : (Fℝ).obj T.obj.obj ⟶ S₀)
      (f : ofTorus T h ⟶ D), Function.Surjective f.comap.hom ∧
        f.mapPoint (ofTorus.point T h) = x := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.torus, P.lift, P.inclusion, ?_, P.inclusion_mapPoint _⟩
    rw [SpecialPair.inclusion_comap]
    exact CommHopfAlgCat.mkQuotient_surjective _ P.ideal
  · rintro ⟨T, h, f, -, rfl⟩
    exact ⟨SpecialPair.ofTorusHom f, SpecialPair.ofTorusHom_point f⟩

/-- Every point of a torus datum is special, including for the trivial homomorphism. -/
@[simp]
theorem isSpecial_ofTorus {T : TorusCommHopfAlgCat ℚ} {h : (Fℝ).obj T.obj.obj ⟶ S₀}
    (x : (ofTorus T h).Point) : IsSpecial x :=
  ⟨SpecialPair.ofTorusHom (𝟙 (ofTorus T h)), Subsingleton.elim _ _⟩

/-- Morphisms of pure Shimura data carry special points to special points. -/
@[simp]
theorem IsSpecial.mapPoint {x : D.Point} (hx : IsSpecial x) (f : D ⟶ E) :
    IsSpecial (f.mapPoint x) := by
  obtain ⟨P, rfl⟩ := hx
  exact ⟨P.map f, P.map_point f⟩

open torusCommHopfAlgProperty in
/-- A point is special precisely when its Mumford–Tate group is a torus. -/
theorem isSpecial_iff_torusCommHopfAlgProperty_quotient_mumfordTateHopfIdeal (x : D.Point) :
    IsSpecial x ↔ torusCommHopfAlgProperty ℚ
      (FiniteTypeCommHopfAlgCat.quotient D.G.obj (DeligneTorus.mumfordTateHopfIdeal x.val)) := by
  constructor
  · rintro ⟨P, rfl⟩
    rw [iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced]
    refine ⟨P.isTorus.multiplicativeType.of_surjective
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe D.G.obj P.le_mumfordTateHopfIdeal)
      (FiniteTypeCommHopfAlgCat.quotientMapOfLe_surjective _ _),
      DeligneTorus.geometricallyConnectedCommHopfAlgProperty_quotient_mumfordTateHopfIdeal _,
      ?_⟩
    exact (smoothCommHopfAlgProperty_iff_geometricallyReduced ℚ _).mp
      (smoothCommHopfAlgProperty_of_charZero ℚ _)
  · intro hx
    exact ⟨⟨x, _, hx, le_rfl⟩, rfl⟩

end

end TauCeti.Shimura.PureDatum
