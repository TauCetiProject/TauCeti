/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.Geometry.Shimura.ShimuraData.Pure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Pure Shimura data for tori

Every algebraic map from the Deligne torus to the real extension of a rational torus
defines a pure Shimura datum. Its marked class consists of exactly that map. The adjoint
action is trivial and the center quotient is the trivial group, so the Cartan and rational
nontriviality conditions are automatic. For any pure Shimura datum whose group is trivial, the
conjugacy class is likewise a single point. A homomorphism from the torus to the group of a pure
Shimura datum that carries the map to a point of the datum gives a morphism of data.
-/

public section

open CategoryTheory

namespace TauCeti

noncomputable section

variable (T : TorusCommHopfAlgCat ℚ)
  (h : CommHopfAlgCat.baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- The Deligne torus homomorphism projected to a torus's center quotient satisfies SV2. -/
theorem DeligneTorus.isCartanInvolutionAtI_baseChangeMap_centerQuotientι_comp_of_torus :
    DeligneTorus.IsCartanInvolutionAtI
      (CommHopfAlgCat.baseChangeMap T.obj.centerQuotientι ≫ h) := by
  apply DeligneTorus.IsCartanInvolutionAtI.of_augmentation_eq_bot
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation,
    T.obj.augmentation_centerQuotient_eq_bot_of_isCocomm,
    CommHopfAlgCat.baseChangeHopfIdeal_bot]

namespace Shimura

/-- The center quotient of a torus has no nontrivial rational quotients, so SV3 holds. -/
theorem IsNontrivialOnRationalQuotients.baseChangeMap_centerQuotientι_comp_of_torus :
    IsNontrivialOnRationalQuotients
      (CommHopfAlgCat.baseChangeMap T.obj.centerQuotientι ≫ h) :=
  of_augmentation_eq_bot T.obj.augmentation_centerQuotient_eq_bot_of_isCocomm

namespace PureDatum

/-- If `G` is commutative, then `X` is a single point. -/
instance {D : PureDatum} [Coalgebra.IsCocomm ℚ D.G.obj.obj] : Subsingleton D.Point :=
  ShimuraData.ConjugacyClass.subsingleton_orbit D.X

/-- The pure Shimura datum of a rational torus and an algebraic Deligne torus homomorphism. -/
-- The underlying point homomorphisms have the given torus as their target.
@[expose, simps! G X]
def ofTorus : PureDatum :=
  ofHom ⟨T.obj, T.property.reductive⟩ h (DeligneTorus.hasShimuraAdjointHodgeTypes_of_isCocomm h)
    (DeligneTorus.isCartanInvolutionAtI_baseChangeMap_centerQuotientι_comp_of_torus T h)
    (IsNontrivialOnRationalQuotients.baseChangeMap_centerQuotientι_comp_of_torus T h)

/-- The defining Deligne torus homomorphism is a point of the torus datum. -/
def ofTorus.point : (ofTorus T h).Point :=
  ofHom.point _ _ _ _ _

/-- The group of a torus datum is commutative. -/
instance : Coalgebra.IsCocomm ℚ (ofTorus T h).G.obj.obj := by
  rw [ofTorus_G]
  infer_instance

/-- The point type of a torus datum has its defining homomorphism as its sole element. -/
instance : Unique (ofTorus T h).Point where
  default := ofTorus.point T h
  uniq x := Subsingleton.elim x _

/-- The unique point of the torus datum is its defining homomorphism. -/
@[simp]
theorem coe_point_ofTorus (x : (ofTorus T h).Point) : x.val = h := by
  rw [Subsingleton.elim x (ofTorus.point T h), ofTorus.point, ofHom.coe_point]

/-- If `G` is the trivial group, then `X` is a single point. -/
theorem subsingleton_point_of_augmentation_eq_bot {D : PureDatum}
    (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥) : Subsingleton D.Point :=
  ⟨fun x y ↦ Subtype.ext <| CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    AlgHom.ext_of_augmentation_eq_bot _ _ <| by
      rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, hD,
        CommHopfAlgCat.baseChangeHopfIdeal_bot]⟩

variable {T h}

/-- A homomorphism from a rational torus to the group of a pure Shimura datum that carries `h` to a
point `x` of the datum gives a morphism from the torus datum. -/
def ofTorus.homMk {E : PureDatum} (f : E.G.obj.obj ⟶ T.obj.obj) (x : E.Point)
    (hf : CommHopfAlgCat.baseChangeMap f ≫ h = x.val) : ofTorus T h ⟶ E where
  comap := f
  map_X := by
    rw [← CommHopfAlgCat.baseChangeFunctor_map] at hf
    rw [ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ (ofTorus.point T h), coe_point_ofTorus]
    -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
    exact Set.mem_of_eq_of_mem hf x.property

/-- The coordinate map of `ofTorus.homMk f x hf` is `f`. -/
@[simp]
theorem ofTorus.homMk_comap {E : PureDatum} (f : E.G.obj.obj ⟶ T.obj.obj) (x : E.Point)
    (hf : CommHopfAlgCat.baseChangeMap f ≫ h = x.val) : (ofTorus.homMk f x hf).comap = f :=
  (rfl)

/-- The unique point of the torus datum maps to `x` under `ofTorus.homMk f x hf`. -/
@[simp]
theorem ofTorus.homMk_mapPoint {E : PureDatum} (f : E.G.obj.obj ⟶ T.obj.obj) (x : E.Point)
    (hf : CommHopfAlgCat.baseChangeMap f ≫ h = x.val) (y : (ofTorus T h).Point) :
    (ofTorus.homMk f x hf).mapPoint y = x := by
  rw [← CommHopfAlgCat.baseChangeFunctor_map] at hf
  apply Subtype.ext
  rw [Hom.coe_mapPoint, homMk_comap, coe_point_ofTorus]
  -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
  exact hf

/-- A homomorphism of rational tori that carries `h` to `h'` induces a morphism of the torus
data. -/
def ofTorus.map {T' : TorusCommHopfAlgCat ℚ}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : CommHopfAlgCat.baseChangeMap f ≫ h = h') :
    ofTorus T h ⟶ ofTorus T' h' :=
  ofTorus.homMk f (ofTorus.point T' h') (hf.trans (coe_point_ofTorus T' h' _).symm)

/-- The coordinate map of `ofTorus.map f hf` is `f`. -/
@[simp]
theorem ofTorus.map_comap {T' : TorusCommHopfAlgCat ℚ}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : CommHopfAlgCat.baseChangeMap f ≫ h = h') :
    (ofTorus.map f hf).comap = f :=
  (rfl)

/-- The identity homomorphism of a rational torus induces the identity of its datum. -/
@[simp]
theorem ofTorus.map_id (hf : CommHopfAlgCat.baseChangeMap (𝟙 T.obj.obj) ≫ h = h) :
    ofTorus.map (𝟙 T.obj.obj) hf = 𝟙 (ofTorus T h) := by
  apply hom_ext
  rw [ofTorus.map_comap, id_comap]
  -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
  rfl

/-- Morphisms of torus data induced by homomorphisms of rational tori compose. -/
@[reassoc (attr := simp)]
theorem ofTorus.map_comp_map {T' T'' : TorusCommHopfAlgCat ℚ}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    {h'' : CommHopfAlgCat.baseChange (K := ℝ) T''.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : CommHopfAlgCat.baseChangeMap f ≫ h = h')
    (g : T''.obj.obj ⟶ T'.obj.obj) (hg : CommHopfAlgCat.baseChangeMap g ≫ h' = h'') :
    ofTorus.map f hf ≫ ofTorus.map g hg = ofTorus.map (g ≫ f) (by
      rw [← CommHopfAlgCat.baseChangeFunctor_map] at hf hg ⊢
      rw [Functor.map_comp, Category.assoc, hf, hg]) := by
  apply hom_ext
  rw [comp_comap, ofTorus.map_comap, ofTorus.map_comap, ofTorus.map_comap]
  -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
  rfl

end PureDatum

end Shimura

end

end TauCeti
