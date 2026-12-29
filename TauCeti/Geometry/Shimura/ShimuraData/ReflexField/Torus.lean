/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization

/-!
# The reflex field of a torus datum

For the pure Shimura datum of a rational torus `T` and an algebraic homomorphism `h` from the
Deligne torus to `T_ℝ`, conjugation is trivial, so the reflex field `E(T, h)` is the field of
definition of the single cocharacter `μ_h`. All cocharacters of a split torus are defined over the
base field, so `E(T, h)` is `ℚ` if `T` is split. It is also `ℚ` if `T` is the trivial group, which
has only one cocharacter.

See J. S. Milne, *Introduction to Shimura varieties*, §12, Example 12.4 and Definition 12.5.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Shimura.PureDatum

variable (T : TorusCommHopfAlgCat ℚ)
  (h : baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- An automorphism of `ℂ` preserves the cocharacter class of a torus datum exactly when it fixes
the individual cocharacter `μ_h`. -/
theorem smul_cocharacterClass_ofTorus_eq_self_iff (σ : Gal(ℂ/ℚ)) :
    σ • (ofTorus T h).cocharacterClass = (ofTorus T h).cocharacterClass ↔
      CocharacterClass.scalarConjCocharacter σ (cocharacter (ofTorus.point T h)) =
        cocharacter (ofTorus.point T h) := by
  rw [← ofHom_cocharacter (ofTorus.point T h), CocharacterClass.smul_ofHom,
    CocharacterClass.ofHom_inj_of_isCocomm]

/-- The automorphisms of `ℂ` fixing the reflex field `E(T, h)` of a torus datum are exactly those
fixing the cocharacter `μ_h`. -/
theorem mem_fixingSubgroup_reflexField_ofTorus_iff (σ : Gal(ℂ/ℚ)) :
    σ ∈ (ofTorus T h).reflexField.fixingSubgroup ↔
      CocharacterClass.scalarConjCocharacter σ (cocharacter (ofTorus.point T h)) =
        cocharacter (ofTorus.point T h) := by
  rw [fixingSubgroup_reflexField, MulAction.mem_stabilizer_iff,
    smul_cocharacterClass_ofTorus_eq_self_iff]

/-- An automorphism of `ℂ` that fixes the inclusion of the reflex field `E(T, h)` in `ℂ` fixes the
cocharacter `μ_h`. -/
theorem scalarConjCocharacter_hom_cocharacter_ofTorus_eq_self_of_smul_val_eq (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hσ : σ • (ofTorus T h).reflexField.val = (ofTorus T h).reflexField.val) :
    BialgHom.scalarConjCocharacter σ (cocharacter (ofTorus.point T h)).hom =
      (cocharacter (ofTorus.point T h)).hom := by
  rw [← CocharacterClass.scalarConjCocharacter_hom, ← CommHopfAlgCat.hom_ext_iff,
    ← mem_fixingSubgroup_reflexField_ofTorus_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact fun x hx ↦ AlgEquiv.smul_algHom_eq_self_iff.mp hσ ⟨x, hx⟩

variable {T h} in
/-- **The cocharacter `μ_h` is functorial in the torus.** If a homomorphism `f : T → T'` over `ℚ`
carries `h` to `h'`, given on coordinate algebras, then `f ∘ μ_h = μ_{h'}`. -/
theorem cocharacter_ofTorus_point_eq_comp {T' : TorusCommHopfAlgCat ℚ}
    {h' : baseChange (K := ℝ) T'.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S}
    (f : T'.obj.obj ⟶ T.obj.obj) (hf : baseChangeMap f ≫ h = h') :
    cocharacter (ofTorus.point T' h') =
      baseChangeMap (K := ℂ) f ≫ cocharacter (ofTorus.point T h) := by
  rw [Subsingleton.elim (ofTorus.point T' h') ((ofTorus.map f hf).mapPoint (ofTorus.point T h)),
    cocharacter_mapPoint, ofTorus.map_comap]
  -- The coordinate algebra of `ofTorus T h` reduces to that of `T`.
  rfl

/-- The reflex field of the datum of a split rational torus is `ℚ`. -/
theorem reflexField_ofTorus_eq_bot (hT : splitTorusCommHopfAlgProperty ℚ T.obj) :
    (ofTorus T h).reflexField = ⊥ := by
  rw [eq_bot_iff, reflexField_le_iff]
  exact fun σ _ ↦ MulAction.mem_stabilizer_iff.mpr <|
    CocharacterClass.smul_eq_self_of_span_groupLike (H := T.obj.obj)
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
        ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp (hT.groupLikeSpanned ℚ _))) σ _

/-- The reflex field of the datum of the trivial torus is `ℚ`. -/
theorem reflexField_ofTorus_eq_bot_of_augmentation_eq_bot
    (hT : HopfIdeal.augmentation ℚ T.obj.obj = ⊥) : (ofTorus T h).reflexField = ⊥ := by
  rw [eq_bot_iff, reflexField_le_iff]
  refine fun σ _ ↦ MulAction.mem_stabilizer_iff.mpr <|
    (smul_cocharacterClass_ofTorus_eq_self_iff T h σ).2 <| CommHopfAlgCat.hom_ext <|
      BialgHom.coe_toAlgHom_injective <| AlgHom.ext_of_augmentation_eq_bot _ _ ?_
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_augmentation, ofTorus_G, hT,
    CommHopfAlgCat.baseChangeHopfIdeal_bot]

end TauCeti.Shimura.PureDatum
