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
nontriviality conditions are automatic. A homomorphism of rational tori that carries one map to the
other induces a morphism of the data.
-/

public section

open CategoryTheory

namespace TauCeti

noncomputable section

/-- The coordinate coalgebra of a rational torus is cocommutative. -/
local instance (T : TorusCommHopfAlgCat ℚ) : Coalgebra.IsCocomm ℚ T.obj.obj :=
  torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property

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

/-- The point type of a torus datum has its defining homomorphism as its sole element. -/
instance : Unique (ofTorus T h).Point where
  default := ofTorus.point T h
  uniq x := (ShimuraData.ConjugacyClass.subsingleton_orbit
    (ShimuraData.ConjugacyClass.ofHom h)).elim x _

/-- The unique point of the torus datum is its defining homomorphism. -/
@[simp]
theorem coe_point_ofTorus (x : (ofTorus T h).Point) : x.val = h := by
  rw [Subsingleton.elim x (ofTorus.point T h), ofTorus.point, ofHom.coe_point]

variable {T h}

/-- A homomorphism of rational tori that carries `h` to `h'` induces a morphism of the torus
data. -/
def ofTorus.map {T' : TorusCommHopfAlgCat ℚ}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : CommHopfAlgCat.baseChangeMap f ≫ h = h') :
    ofTorus T h ⟶ ofTorus T' h' where
  comap := f
  map_X := by
    rw [← CommHopfAlgCat.baseChangeFunctor_map] at hf
    rw [ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ (ofTorus.point T h), coe_point_ofTorus]
    refine Set.mem_of_eq_of_mem ?_ (ofTorus.point T' h').property
    rw [coe_point_ofTorus]
    -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
    exact hf

/-- The coordinate map of `ofTorus.map f hf` is `f`. -/
@[simp]
theorem ofTorus.map_comap {T' : TorusCommHopfAlgCat ℚ}
    {h' : CommHopfAlgCat.baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : CommHopfAlgCat.baseChangeMap f ≫ h = h') :
    (ofTorus.map f hf).comap = f :=
  (rfl)

end PureDatum

end Shimura

end

end TauCeti
