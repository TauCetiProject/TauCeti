/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# Stalk subrings of the base function field

Along a dominant morphism `p : Y ⟶ X` inducing an isomorphism on generic stalks,
`stalkToBaseFunctionField` maps a stalk of `Y` to the generic stalk of `X`. Its image is
`stalkSubringOver`. The map is injective for a domain stalk. The image subrings compare under
composition and under lifts from the spectrum of a local subring of the function field.
For integral `X`, every element of `K(X)` is a fraction of elements in the stalk image. If `Y`
is also integral, stalk elements of `Y` are ratios of images from the stalk of `X` below. If some
element of `κ(η)` is transcendental over `κ(p η)`, then some ratio of images from the stalk of `X`
below has transcendental residue (`AlgebraicGeometry.Scheme.Hom.exists_ratio_of_transcendental`).
The generic point of `X` factors through each local scheme by the map of the local ring to the
function field (`AlgebraicGeometry.Scheme.SpecMap_algebraMap_stalk_functionField_fromSpecStalk`).
A morphism `Spec V ⟶ Y` from a local ring is compatible with the function fields if its composite to
`X` is (`AlgebraicGeometry.Scheme.Hom.algebraMap_stalkClosedPointTo_of_comp`).
Transporting sections gives finite generation bounds for locally finite type morphisms.
These subrings let us compare successive center stalks in a blowup tower inside one field.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The generic point of `X` factors through the local scheme at `x` by the map of the local ring to
the function field. -/
@[reassoc (attr := simp)]
theorem SpecMap_algebraMap_stalk_functionField_fromSpecStalk (X : Scheme.{u}) [IrreducibleSpace X]
    (x : X) :
    Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      X.fromSpecStalk x = fromSpecFunctionField X := by
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, fromSpecFunctionField_def]
  exact X.specFunctionFieldToSpecStalk_fromSpecStalk x

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [IrreducibleSpace X]

/-- The ring homomorphism from `𝒪_{Y,y}` into the generic stalk of the irreducible base `X`, along a
dominant morphism `p : Y ⟶ X` inducing an isomorphism on generic stalks.
It is injective when the source stalk is a domain. -/
noncomputable def stalkToBaseFunctionField [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Y.presheaf.stalk y →+* X.functionField :=
  (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField) ≫ inv p.functionFieldMap).hom

@[simp]
theorem stalkToBaseFunctionField_apply [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    stalkToBaseFunctionField p y a =
      (inv p.functionFieldMap).hom (algebraMap (Y.presheaf.stalk y) Y.functionField a) := by
  rw [stalkToBaseFunctionField, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]

/-- Transport is injective at a point whose local ring is a domain. -/
theorem stalkToBaseFunctionField_injective [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) [IsDomain (Y.presheaf.stalk y)] :
    Function.Injective (stalkToBaseFunctionField p y) := by
  have h : genericPoint Y ⤳ y := (genericPoint_spec Y).specializes trivial
  let := (Y.presheaf.stalkSpecializes h).hom.toAlgebra
  have := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  let P := (IsLocalRing.maximalIdeal Y.functionField).comap (Y.presheaf.stalkSpecializes h).hom
  exact (ConcreteCategory.bijective_of_isIso (inv p.functionFieldMap)).injective.comp
    (IsLocalization.injective Y.functionField P.primeCompl_le_nonZeroDivisors)

/-- The image of `𝒪_{Y,y}` in `X.functionField` under `stalkToBaseFunctionField p y`. -/
noncomputable def stalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) : Subring X.functionField :=
  (stalkToBaseFunctionField p y).range

theorem stalkSubringOver_def [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) :
    p.stalkSubringOver y = (p.stalkToBaseFunctionField y).range := (rfl)

theorem stalkSubringOver_congr [IrreducibleSpace Y] {p q : Y ⟶ X} [IsDominant p]
    {hq : IsDominant q}
    [IsIso p.functionFieldMap] {iq : IsIso q.functionFieldMap}
    (h : p = q) (y : Y) :
    p.stalkSubringOver y = q.stalkSubringOver y := by subst q; rfl

/-- The stalk is isomorphic to its image in the base function field. -/
noncomputable def stalkEquivStalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) [IsDomain (Y.presheaf.stalk y)] :
    Y.presheaf.stalk y ≃+* p.stalkSubringOver y :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun (p.stalkToBaseFunctionField_injective y))

@[simp]
theorem coe_stalkEquivStalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) [IsDomain (Y.presheaf.stalk y)] (a : Y.presheaf.stalk y) :
    (p.stalkEquivStalkSubringOver y a : X.functionField) = p.stalkToBaseFunctionField y a :=
  (rfl)

/-- Membership in the stalk subring is witnessed by an element of the stalk. -/
theorem mem_stalkSubringOver_iff [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] {y : Y} {a : X.functionField} :
    a ∈ p.stalkSubringOver y ↔ ∃ b, p.stalkToBaseFunctionField y b = a := by
  rw [stalkSubringOver, RingHom.mem_range]

/-- At the generic point, transport undoes the pullback of a rational function. -/
@[simp↓]
theorem stalkToBaseFunctionField_genericPoint_functionFieldMap [IrreducibleSpace Y] (p : Y ⟶ X)
    [IsDominant p] [IsIso p.functionFieldMap] (x : X.functionField) :
    p.stalkToBaseFunctionField (genericPoint Y) (p.functionFieldMap.hom x) = x := by
  rw [stalkToBaseFunctionField_apply, RingHom.algebraMap_toAlgebra,
    TopCat.Presheaf.stalkSpecializes_refl]
  simp

/-- The image of the generic stalk is the whole base function field. -/
@[simp]
theorem stalkSubringOver_genericPoint [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] : p.stalkSubringOver (genericPoint Y) = ⊤ := by
  rw [eq_top_iff]
  refine fun x _ ↦ p.mem_stalkSubringOver_iff.mpr ⟨p.functionFieldMap.hom x, ?_⟩
  exact p.stalkToBaseFunctionField_genericPoint_functionFieldMap x

/-- The image of each stalk element lies in the stalk subring. -/
theorem stalkToBaseFunctionField_mem_stalkSubringOver [IrreducibleSpace Y] (p : Y ⟶ X)
    [IsDominant p] [IsIso p.functionFieldMap] (y : Y) (a : Y.presheaf.stalk y) :
    p.stalkToBaseFunctionField y a ∈ p.stalkSubringOver y :=
  p.mem_stalkSubringOver_iff.mpr ⟨a, rfl⟩

/-- Compatibility of `stalkSubringOver` with composition along `q : Z ⟶ Y` sending `z ↦ y`. -/
theorem stalkSubringOver_le_comp [IrreducibleSpace Y] [IrreducibleSpace Z] (p : Y ⟶ X)
    [IsDominant p] [IsIso p.functionFieldMap] (q : Z ⟶ Y) [IsDominant q] [IsIso q.functionFieldMap]
    {z : Z} {y : Y} (hqz : q z = y) : stalkSubringOver p y ≤ stalkSubringOver (q ≫ p) z := by
  intro b hb
  obtain ⟨a, rfl⟩ := (p.mem_stalkSubringOver_iff).mp hb
  apply ((q ≫ p).mem_stalkSubringOver_iff).mpr
  let e := Y.presheaf.stalkSpecializes (specializes_of_eq hqz)
  refine ⟨q.stalkMap z (e a), ?_⟩
  have hinv_q : (inv q.functionFieldMap).hom
      (algebraMap (Z.presheaf.stalk z) Z.functionField (q.stalkMap z (e a))) =
      algebraMap (Y.presheaf.stalk y) Y.functionField a := by
    rw [← q.functionFieldMap_algebraMap_stalk z (e a),
      ← Scheme.algebraMap_stalkSpecializes (specializes_of_eq hqz) a]
    exact IsIso.hom_inv_id_apply q.functionFieldMap _
  simp only [stalkToBaseFunctionField_apply, Scheme.Hom.functionFieldMap_comp, IsIso.inv_comp,
    CommRingCat.hom_comp, RingHom.comp_apply, hinv_q]

section ValuativeLift

variable [IsIntegral X]

variable [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
  {V : Subring X.functionField} [IsLocalRing V] (l : Spec (.of V) ⟶ Y)
  (hl : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫ l = fromBaseFunctionField p)

include hl in
/-- Along a valuative lift `l : Spec V ⟶ Y`, the stalk at the center maps into `V`. -/
theorem stalkSubringOver_le_of_lift :
    stalkSubringOver p (l (closedPoint (CommRingCat.of V))) ≤ V := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨v, hv⟩ := p.functionFieldEquiv_symm_algebraMap_stalk_mem_range_of_specMap_comp_eq
    (algebraMap V X.functionField) l hl a
  rw [stalkToBaseFunctionField_apply, ← p.functionFieldEquiv_symm_apply, ← hv]
  rw [Algebra.algebraMap_ofSubsemiring_apply]
  exact v.property

include hl in
/-- Units in `V` lying in `stalkSubringOver` at the center are units in `stalkSubringOver`. -/
theorem inv_mem_stalkSubringOver_of_isUnit {x : X.functionField}
    (hx : x ∈ stalkSubringOver p (l (closedPoint (CommRingCat.of V))))
    (hunit : IsUnit (⟨x, stalkSubringOver_le_of_lift p l hl hx⟩ : V)) :
    x⁻¹ ∈ stalkSubringOver p (l (closedPoint (CommRingCat.of V))) := by
  obtain ⟨a, rfl⟩ := hx
  have haV : Scheme.stalkClosedPointTo l a =
      ⟨_, stalkSubringOver_le_of_lift p l hl ⟨a, rfl⟩⟩ := by
    apply Subtype.ext
    have ha := p.stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq_apply
      (algebraMap V X.functionField) l hl a
    rw [Algebra.algebraMap_ofSubsemiring_apply] at ha
    simpa only [stalkToBaseFunctionField_apply] using ha
  obtain ⟨u, hu⟩ := isUnit_of_map_unit (Scheme.stalkClosedPointTo l).hom a (haV ▸ hunit)
  exact ⟨(u⁻¹ : _), (inv_eq_of_mul_eq_one_right (by rw [← map_mul, ← hu, u.mul_inv, map_one])).symm⟩

include hl in
/-- When `V ≠ ⊤`, the stalk at the center of `l : Spec V ⟶ Y` has positive Krull dimension. -/
theorem ringKrullDim_pos_of_lift (hV : V ≠ ⊤) :
    0 < ringKrullDim (Y.presheaf.stalk (l (closedPoint (CommRingCat.of V)))) := by
  by_contra h
  have hle := not_lt.mp h
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_le_coe] at hle
  have hgen : l (closedPoint (CommRingCat.of V)) = genericPoint Y :=
    Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp (le_antisymm hle bot_le))
  have hleV := stalkSubringOver_le_of_lift p l hl
  rw [hgen, stalkSubringOver_genericPoint] at hleV
  exact hV (top_le_iff.mp hleV)

/-- Elements of an affine chart containing the valuative lift map into the stalk subring
at the image of the closed point. -/
theorem coe_ringHom_mem_stalkSubringOver_of_specMap_comp_eq {Y' : Scheme.{u}} [IrreducibleSpace Y']
    (p' : Y' ⟶ X) [IsDominant p'] [IsIso p'.functionFieldMap]
    {V : Subring X.functionField} [IsLocalRing V] {B : Type u} [CommRing B]
    (c : Spec (.of B) ⟶ Y') [IsOpenImmersion c] (ψ : B →+* V)
    (hl' : Spec.map (CommRingCat.ofHom (algebraMap V X.functionField)) ≫
      (Spec.map (CommRingCat.ofHom ψ) ≫ c) = fromBaseFunctionField p') (z : B) :
    (ψ z : X.functionField) ∈ stalkSubringOver p'
      ((Spec.map (CommRingCat.ofHom ψ) ≫ c) (closedPoint (CommRingCat.of V))) := by
  let w : Spec (.of B) := Spec.map (CommRingCat.ofHom ψ) (closedPoint (CommRingCat.of V))
  let m : CommRingCat.of B ⟶ Y'.presheaf.stalk (c w) :=
    (Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ w trivial ≫ inv (c.stalkMap w)
  have hm : m ≫ Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom ψ) ≫ c) =
      CommRingCat.ofHom ψ := by
    rw [Scheme.stalkClosedPointTo_comp]
    dsimp only [m]
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc,
      Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  have hcomp : m ≫ CommRingCat.ofHom (algebraMap
      (Y'.presheaf.stalk ((Spec.map (CommRingCat.ofHom ψ) ≫ c) (closedPoint (CommRingCat.of V))))
      Y'.functionField) ≫
      inv p'.functionFieldMap =
      CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap V X.functionField) := by
    refine (congrArg (m ≫ ·)
      (p'.stalkClosedPointTo_comp_ofHom_of_specMap_comp_eq _ _ hl').symm).trans ?_
    exact (Category.assoc m _ _).symm.trans (congrArg (· ≫ _) hm)
  refine ⟨m z, (stalkToBaseFunctionField_apply _ _ _).trans ?_⟩
  have hval := ConcreteCategory.congr_hom hcomp z
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom,
    Algebra.algebraMap_ofSubsemiring_apply] at hval
  exact hval

end ValuativeLift

section

variable {Y : Scheme.{u}} [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]

/-- The stalk image is local, even when the map to the function field has a kernel. -/
instance isLocalRing_stalkSubringOver (y : Y) : IsLocalRing (p.stalkSubringOver y) := by
  rw [stalkSubringOver_def]
  exact IsLocalRing.of_surjective' _ (p.stalkToBaseFunctionField y).rangeRestrict_surjective

instance isNoetherianRing_stalkSubringOver (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)] :
    IsNoetherianRing (p.stalkSubringOver y) := by
  rw [stalkSubringOver_def]
  exact isNoetherianRing_range _

/-- Transport the domain structure of the local stalk along `stalkEquivStalkSubringOver`. -/
instance (y : Y) [IsDomain (Y.presheaf.stalk y)] : IsDomain (p.stalkSubringOver y) :=
  (p.stalkEquivStalkSubringOver y).symm.injective.isDomain (p.stalkEquivStalkSubringOver y).symm

/-- The image of a Noetherian stalk is Noetherian. -/
instance (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)] :
    IsNoetherianRing (p.stalkSubringOver y) :=
  isNoetherianRing_of_surjective _ _ (p.stalkToBaseFunctionField y).rangeRestrict
    (p.stalkToBaseFunctionField y).rangeRestrict_surjective

/-- The stalk image inherits every upper bound on the Krull dimension of the stalk. -/
instance (y : Y) (n : ℕ) [Ring.KrullDimLE n (Y.presheaf.stalk y)] :
    Ring.KrullDimLE n (p.stalkSubringOver y) := by
  rw [Ring.krullDimLE_iff, stalkSubringOver_def]
  apply (ringKrullDim_le_of_surjective _
    (p.stalkToBaseFunctionField y).rangeRestrict_surjective).trans
  exact Ring.krullDimLE_iff.mp inferInstance

/-- The image of a discrete valuation stalk is a discrete valuation ring. -/
instance (y : Y) [IsDomain (Y.presheaf.stalk y)] [IsDiscreteValuationRing (Y.presheaf.stalk y)] :
    IsDiscreteValuationRing (p.stalkSubringOver y) :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (p.stalkEquivStalkSubringOver y)

end

section

variable {Y : Scheme.{u}} [IrreducibleSpace Y] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]

/-- At a point of coheight zero the stalk image is the target function field. -/
theorem stalkSubringOver_eq_top_of_coheight_eq_zero {y : Y} (hy : Order.coheight y = 0) :
    p.stalkSubringOver y = ⊤ := by
  rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hy)]
  exact p.stalkSubringOver_genericPoint

end


section

variable [IsIntegral X] [IrreducibleSpace Y]

/-- The image of any local ring of a birational model has fraction field `K(X)`. -/
theorem exists_eq_div_stalkSubringOver (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (x : X.functionField) :
    ∃ a ∈ p.stalkSubringOver y, ∃ b ∈ p.stalkSubringOver y, b ≠ 0 ∧ x = a / b := by
  have hm (r : X.presheaf.stalk (p y)) :
      algebraMap _ X.functionField r ∈ p.stalkSubringOver y := by
    refine p.mem_stalkSubringOver_iff.mpr ⟨p.stalkMap y r, ?_⟩
    rw [stalkToBaseFunctionField_apply, ← p.functionFieldMap_algebraMap_stalk]
    simp
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk (p y)) x
  exact ⟨_, hm a, _, hm b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb, hab.symm⟩

/-- The stalk image of a birational map has the target function field as fraction field. -/
noncomputable instance (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap] (y : Y) :
    IsFractionRing (p.stalkSubringOver y) X.functionField :=
  IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, ha, b, hb, _, hab⟩ := p.exists_eq_div_stalkSubringOver y z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩

end

section FiniteType

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : Y ⟶ X) [IsDominant f] [IsIso f.functionFieldMap]

/-- Along a birational morphism of integral schemes, every element `u` of a local ring `𝒪_{Y,y}`
is a ratio of images of the local ring `𝒪_{X,p y}`: `p^* a = u * p^* b` with `p^* b ≠ 0`, since
both rings have fraction field `K(X) ≅ K(Y)`. -/
theorem exists_stalkMap_eq_mul_of_isIso_functionFieldMap (p : Y ⟶ X) [IsDominant p]
    [IsIso p.functionFieldMap] (y : Y) (u : Y.presheaf.stalk y) :
    ∃ a b : X.presheaf.stalk (p y), p.stalkMap y a = u * p.stalkMap y b ∧ p.stalkMap y b ≠ 0 := by
  obtain ⟨e, he⟩ := (ConcreteCategory.bijective_of_isIso p.functionFieldMap).2
    (algebraMap (Y.presheaf.stalk y) Y.functionField u)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk (p y)) e
  rw [map_div₀, p.functionFieldMap_algebraMap_stalk, p.functionFieldMap_algebraMap_stalk] at he
  have hb' : p.stalkMap y b ≠ 0 := fun h0 ↦
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb (p.functionFieldMap.hom.injective
      (by rw [p.functionFieldMap_algebraMap_stalk, h0, map_zero, map_zero]))
  refine ⟨a, b, IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField ?_, hb'⟩
  rw [map_mul, ← he, div_mul_cancel₀ _
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb')]

/-- Let `p : Y ⟶ X` be a birational morphism of integral schemes, `V` a local ring with a map to the
function field of `X`, and `t : Spec V ⟶ Y`. If `t ≫ p` is compatible with the maps of `V` and of
the local ring of `X` to the function field, then `t` is compatible with those of `V` and of the
local ring of `Y`. -/
theorem algebraMap_stalkClosedPointTo_of_comp {V : Type u} [CommRing V] [IsLocalRing V]
    [Algebra V X.functionField] (p : Y ⟶ X) [IsDominant p] [IsIso p.functionFieldMap]
    (t : Spec (.of V) ⟶ Y)
    (ht : ∀ a, algebraMap V X.functionField (Scheme.stalkClosedPointTo (t ≫ p) a) =
      algebraMap _ X.functionField a) (a : Y.presheaf.stalk (t (closedPoint (CommRingCat.of V)))) :
    algebraMap V X.functionField (Scheme.stalkClosedPointTo t a) =
      inv p.functionFieldMap (algebraMap _ Y.functionField a) := by
  let z : Y := t (closedPoint (CommRingCat.of V))
  obtain ⟨b, c, hbc, hc⟩ := p.exists_stalkMap_eq_mul_of_isIso_functionFieldMap z a
  have hst (x : X.presheaf.stalk (p z)) :
      algebraMap V X.functionField (Scheme.stalkClosedPointTo t (p.stalkMap z x)) =
        algebraMap _ X.functionField x :=
    (congrArg _ (Scheme.stalkClosedPointTo_comp_apply t p x).symm).trans (ht x)
  have hinv (x : X.presheaf.stalk (p z)) :
      inv p.functionFieldMap (algebraMap _ Y.functionField (p.stalkMap z x)) =
        algebraMap _ X.functionField x := by
    rw [← p.functionFieldMap_algebraMap_stalk, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id,
      ConcreteCategory.id_apply]
  have hc0 : algebraMap _ X.functionField c ≠ 0 := fun h ↦ hc <| by
    rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h, map_zero]
  refine mul_right_cancel₀ hc0 ?_
  conv_lhs => rw [← hst c, ← map_mul, ← map_mul, ← hbc, hst]
  rw [← hinv c, ← map_mul, ← map_mul, ← hbc, hinv]

/-- Transport sections on a nonempty open to the base function field. -/
noncomputable def sectionToBaseFunctionField (W : Y.Opens) [Nonempty W] :
    Γ(Y, W) →+* X.functionField :=
  f.functionFieldEquiv.symm.toRingHom.comp (Y.germToFunctionField W).hom

@[simp]
theorem sectionToBaseFunctionField_apply (W : Y.Opens) [Nonempty W] (r : Γ(Y, W)) :
    f.sectionToBaseFunctionField W r = (inv f.functionFieldMap).hom (Y.germToFunctionField W r) :=
  f.functionFieldEquiv_symm_apply _

/-- Transporting the germ of a section gives the same element as transporting the section. -/
theorem stalkToBaseFunctionField_germ {η : Y} {W : Y.Opens} [Nonempty W]
    (hηW : η ∈ W) (r : Γ(Y, W)) :
    f.stalkToBaseFunctionField η (Y.presheaf.germ W η hηW r) =
      f.sectionToBaseFunctionField W r := by
  rw [stalkToBaseFunctionField_apply, Y.algebraMap_germ_eq_germToFunctionField hηW,
    sectionToBaseFunctionField_apply]

/-- The image of an affine chart lies in the subring generated by the base stalk
at `f η` and finitely many elements of the chart image. -/
theorem exists_finset_range_le_closure_of_locallyOfFiniteType [LocallyOfFiniteType f] {η : Y}
    {U : X.Opens} (hU : IsAffineOpen U) (hηU : f η ∈ U) {W : Y.Opens} (hW : IsAffineOpen W)
    (hηW : η ∈ W) (hWU : W ≤ f ⁻¹ᵁ U) :
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    ∃ s' : Finset X.functionField,
      (s' : Set X.functionField) ⊆ Set.range (f.sectionToBaseFunctionField W) ∧
      (f.sectionToBaseFunctionField W).range ≤ Subring.closure
        ((stalkSubringOver (𝟙 X) (f η) : Set X.functionField) ∪ (s' : Set X.functionField)) := by
  classical
  intro _
  have : Nonempty U := ⟨⟨f η, hηU⟩⟩
  let ιW := f.sectionToBaseFunctionField W
  let _ := (f.appLE U W hWU).hom.toAlgebra
  obtain ⟨s, hs⟩ := (f.finiteType_appLE hU hW hWU).out
  refine ⟨s.image ιW, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨g, _, rfl⟩ := hx; exact ⟨g, rfl⟩
  · have hgerm (r : Γ(X, U)) : ιW (algebraMap Γ(X, U) Γ(Y, W) r) ∈
        stalkSubringOver (𝟙 X) (f η) := by
      refine (mem_stalkSubringOver_iff (𝟙 X)).mpr ⟨X.presheaf.germ U (f η) hηU r, ?_⟩
      have hcomp : f.appLE U W hWU ≫ Y.germToFunctionField W ≫ inv f.functionFieldMap =
          X.germToFunctionField U := by
        rw [reassoc_of% (f.appLE_germToFunctionField U W hWU)]
        simp
      have h1 : ιW (algebraMap Γ(X, U) Γ(Y, W) r) = X.germToFunctionField U r := by
        dsimp only [ιW]
        rw [sectionToBaseFunctionField_apply,
          RingHom.algebraMap_toAlgebra]
        exact ConcreteCategory.congr_hom hcomp r
      simp [h1]
    rintro _ ⟨y, rfl⟩
    have hy' : y ∈ Subring.closure
        (Set.range (algebraMap Γ(X, U) Γ(Y, W)) ∪ (s : Set Γ(Y, W))) :=
      Algebra.mem_adjoin_iff.mp (hs ▸ Algebra.mem_top)
    refine Subring.closure_mono ?_ (Subring.mem_closure_image_of ιW hy')
    rintro _ ⟨y, ⟨r, rfl⟩ | hy, rfl⟩
    · exact Or.inl (hgerm r)
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιW hy))

end FiniteType

section Ratio

open Polynomial

variable {X Y : Scheme.{u}} {V : CommRingCat.{u}} [IsLocalRing V]

/-- Some ratio of images under the local homomorphism defined by `s : Spec V ⟶ X` has residue
transcendental over the residue field of its centre, given a local homomorphism `ψ` out of the
stalk at a point `x` that is the centre of `s`, when `ψ` is the homomorphism defined by `s` up to
the identification of the stalks at `x` and at the centre, every element of `V` is a ratio of
images under `ψ`, and some residue is transcendental over `κ(x)`. -/
private theorem exists_ratio_of_stalkClosedPointTo_eq (s : Spec V ⟶ X) {x : X}
    (hx : s (closedPoint V) = x) (ψ : X.presheaf.stalk x ⟶ V) [IsLocalHom ψ.hom]
    (hψ : Scheme.stalkClosedPointTo s = (X.presheaf.stalkCongr (.of_eq hx)).hom ≫ ψ)
    (hfrac : ∀ u : V, ∃ a b, ψ a = u * ψ b ∧ ψ b ≠ 0) {w : ResidueField V}
    (hw : ∀ p : (ResidueField (X.presheaf.stalk x))[X],
      p.eval₂ (ResidueField.map ψ.hom) w = 0 → p = 0) :
    ∃ (a b : X.presheaf.stalk (s (closedPoint V))) (u : V),
      (Scheme.stalkClosedPointTo s).hom a = u * (Scheme.stalkClosedPointTo s).hom b ∧
      (Scheme.stalkClosedPointTo s).hom b ≠ 0 ∧
      ∀ p : (ResidueField (X.presheaf.stalk (s (closedPoint V))))[X],
        p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo s).hom)
          (IsLocalRing.residue V u) = 0 → p = 0 := by
  subst hx
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] at hψ
  subst hψ
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective w
  obtain ⟨a, b, hab, hb⟩ := hfrac u
  exact ⟨a, b, u, hab, hb, hw⟩

/-- **Some ratio of images has transcendental residue.** Let `f : Y ⟶ X` be a dominant morphism of
integral schemes inducing an isomorphism of function fields, and `η` a point of `Y` with some
residue transcendental over `κ(f η)`. Then, for the local homomorphism defined by the canonical
morphism `Spec 𝒪_{Y,η} ⟶ Y ⟶ X`, some ratio `u` of images of elements of the local ring at `f η`
has residue transcendental over `κ(f η)`. When the local ring at `η` is a discrete valuation ring,
this is the hypothesis under which point blowups at the successive centres separate its
valuation. -/
theorem exists_ratio_of_transcendental [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    [IsIso f.functionFieldMap] (η : Y) {w : Y.residueField η}
    (hw : ∀ p : (X.residueField (f η))[X], p.eval₂ (f.residueFieldMap η).hom w = 0 → p = 0) :
    ∃ (a b : X.presheaf.stalk ((Y.fromSpecStalk η ≫ f) (closedPoint (Y.presheaf.stalk η))))
      (u : Y.presheaf.stalk η),
      (Scheme.stalkClosedPointTo (Y.fromSpecStalk η ≫ f)).hom a =
        u * (Scheme.stalkClosedPointTo (Y.fromSpecStalk η ≫ f)).hom b ∧
      (Scheme.stalkClosedPointTo (Y.fromSpecStalk η ≫ f)).hom b ≠ 0 ∧
      ∀ p : (ResidueField
          (X.presheaf.stalk ((Y.fromSpecStalk η ≫ f) (closedPoint (Y.presheaf.stalk η)))))[X],
        p.eval₂ (ResidueField.map (Scheme.stalkClosedPointTo (Y.fromSpecStalk η ≫ f)).hom)
          (IsLocalRing.residue _ u) = 0 → p = 0 := by
  have hx : (Y.fromSpecStalk η ≫ f) (closedPoint (Y.presheaf.stalk η)) = f η :=
    congrArg f Scheme.fromSpecStalk_closedPoint
  refine exists_ratio_of_stalkClosedPointTo_eq _ hx (f.stalkMap η) ?_
    (f.exists_stalkMap_eq_mul_of_isIso_functionFieldMap η) hw
  rw [Scheme.stalkClosedPointTo_comp, Scheme.stalkClosedPointTo_fromSpecStalk]
  exact f.stalkMap_congr f rfl _ η Scheme.fromSpecStalk_closedPoint

end Ratio

end AlgebraicGeometry.Scheme.Hom
