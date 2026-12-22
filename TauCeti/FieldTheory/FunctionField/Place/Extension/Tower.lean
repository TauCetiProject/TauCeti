/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.FieldTheory.SeparableDegree

/-!
# Towers of extensions of places

Restriction of places is functorial through a tower of algebraic field extensions. The
ramification index, the relative residue degree, and the inseparable degree of the residue
extension are multiplicative in the same tower. These are
the tower statements in Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 3.1.6.

The constants are allowed to grow with the function fields. Thus the setup contains parallel
towers `k₀ → k₁ → k₂` and `F₀ → F₁ → F₂`, with each `Fᵢ` an algebra over `kᵢ` and the
expected commuting scalar towers. No function-field, finite-dimensionality, separability, or
perfectness hypothesis is needed: restriction uses only integrality of the field extensions,
and the degree identity is the ordinary finrank tower formula for the residue fields. The
inseparable residue degrees are multiplicative as well, since integrality makes every residue
extension algebraic. Separability of the residue extension holds for the whole tower
exactly when it holds for both steps.

## Main results

* `TauCeti.Place.restrict_restrict`: restricting first to `F₁` and then to `F₀` agrees with
  restricting directly to `F₀`.
* `TauCeti.Place.ramificationIdx_restrict_mul`: ramification indices multiply in a tower.
* `TauCeti.Place.relativeDegree_restrict_mul`: relative residue degrees multiply in a tower.
* `TauCeti.Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict` and
  `TauCeti.Place.relativeDegree_eq_one_iff_relativeDegree_eq_one_and_restrict`: `e = 1`,
  respectively `f = 1`, over the bottom of a tower holds exactly when it holds on both steps.
* `TauCeti.Place.finInsepDegree_residueField_restrict_mul`: inseparable degrees of residue
  extensions multiply in a tower.
* `TauCeti.Place.isSeparable_residueField_restrict_top` and
  `TauCeti.Place.isSeparable_residueField_restrict_bot`: a separable residue extension stays
  separable on each step of the tower.
* `TauCeti.Place.isSeparable_residueField_restrict_trans`: conversely, residue extensions that are
  separable on both steps of the tower compose to a separable residue extension.
* `TauCeti.Place.isSeparable_algebraMap_residueField_restrict`: a separable element of the
  intermediate residue field stays separable over the bottom residue field after mapping up,
  using Mathlib's `IsSeparable.map`.

## Mathematical context

Multiplicativity in towers for extensions of places is Stichtenoth, Proposition 3.1.6. The
restriction identity also supplies the functoriality needed to define induced places and to
construct dual isogenies.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.1.6.
-/

public section

namespace TauCeti

namespace Place

universe u₀ u₁ u₂ v₀ v₁ v₂

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]

/-- **Restriction of places is functorial in a tower**: restricting a place of `F₂ / k₂`
first to `F₁ / k₁` and then to `F₀ / k₀` gives its direct restriction to `F₀ / k₀`.

This is the normalized-place form of transitivity of valuation restriction. -/
@[simp]
theorem restrict_restrict (P : Place k₂ F₂) :
    (P.restrict k₁ F₁).restrict k₀ F₀ =
      @restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P
        (Algebra.IsIntegral.trans F₁) := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  rw [restrict_eq_iff_integers_le]
  intro x hx
  rw [mem_integers_restrict_iff]
  rw [← IsScalarTower.algebraMap_apply F₀ F₁ F₂]
  exact (mem_integers_restrict_iff k₀ F₀ P x).mp hx

omit [Algebra.IsIntegral F₀ F₁] in
/-- **Ramification indices are multiplicative in towers** (Stichtenoth, Proposition 3.1.6):
`e(P₂ / F₀) = e(P₂ / F₁) e(P₂|F₁ / F₀)`. Only `F₂ / F₁` needs to be algebraic;
the restrictions to `F₀` may be trivial, in which case both corresponding indices vanish. -/
theorem ramificationIdx_restrict_mul (P : Place k₂ F₂) :
    P.ramificationIdx F₀ =
      P.ramificationIdx F₁ * (P.restrict k₁ F₁).ramificationIdx F₀ := by
  rw [ramificationIdx_def, ramificationIdx_def, ramificationIdx_def]
  apply Valuation.ordIndex_eq_mul_of_forall_ord_eq _ _
    (e := Valuation.ordIndex (P.valuation.comap (algebraMap F₁ F₂)))
  intro x
  rw [Valuation.ord_comap, Valuation.ord_comap,
    IsScalarTower.algebraMap_apply F₀ F₁ F₂, ord_valuation, ord_valuation,
    ord_algebraMap_restrict k₁ F₁ P,
    ramificationIdx_def]

omit [Algebra.IsIntegral F₀ F₁] in
/-- **A place is unramified over the bottom of a tower exactly when it is unramified on both
steps**: `e(P₂ / F₀) = 1` if and only if `e(P₂ / F₁) = 1` and `e(P₂|F₁ / F₀) = 1`. -/
theorem ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict (P : Place k₂ F₂) :
    P.ramificationIdx F₀ = 1 ↔
      P.ramificationIdx F₁ = 1 ∧ (P.restrict k₁ F₁).ramificationIdx F₀ = 1 := by
  rw [ramificationIdx_restrict_mul (k₁ := k₁) (F₁ := F₁), mul_eq_one]

/-- Read through the identification `(P ∩ F₁) ∩ F₀ = P ∩ F₀` of `TauCeti.Place.restrict_restrict`,
the residue-field map of the twice-restricted place `(P ∩ F₁) ∩ F₀` into `F₂_P` is the
residue-field map of `P ∩ F₀`.  The algebra structure of `𝒪_P` over `𝒪_{(P ∩ F₁) ∩ F₀}` is
arbitrary here, as long as it factors through `𝒪_{P ∩ F₁}`. -/
private theorem algebraMap_comp_cast_restrict_restrict (P : Place k₂ F₂)
    [Algebra ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers]
    [IsLocalHom (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers)]
    [IsScalarTower ((P.restrict k₁ F₁).restrict k₀ F₀).integers (P.restrict k₁ F₁).integers
      P.integers] :
    letI : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
    (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField P.ResidueField).comp
        (RingEquiv.cast (R := fun Q : Place k₀ F₀ ↦ Q.ResidueField)
          (restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P).symm : _ →+* _) =
      algebraMap (P.restrict k₀ F₀).ResidueField P.ResidueField := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  let h := restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P
  ext x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have cast_residue (Q : Place k₀ F₀) (hQ : Q = P.restrict k₀ F₀)
      (x : (P.restrict k₀ F₀).integers) (y : Q.integers) (hy : (y : F₀) = x) :
      RingEquiv.cast (R := fun R : Place k₀ F₀ ↦ R.ResidueField) hQ.symm
          (IsLocalRing.residue (P.restrict k₀ F₀).integers x) =
        IsLocalRing.residue Q.integers y := by
    subst Q
    have hxy : y = x := Subtype.ext hy
    subst y
    rfl
  let y : ((P.restrict k₁ F₁).restrict k₀ F₀).integers := ⟨x, by rw [h]; exact x.property⟩
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [cast_residue _ h x y rfl, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue, IsScalarTower.algebraMap_apply _
      (P.restrict k₁ F₁).integers P.integers]
  refine congrArg (IsLocalRing.residue P.integers) (Subtype.ext ?_)
  simp only [coe_algebraMap_integers, IsScalarTower.algebraMap_apply F₀ F₁ F₂]
  -- `y` and `x` have the same representative in `F₀`.
  rfl

/-- **Relative residue degrees are multiplicative in towers** (Stichtenoth, Proposition 3.1.6):
`f(P₂ / P₀) = f(P₂ / P₁) f(P₁ / P₀)` for the restrictions `P₁` and `P₀` of `P₂`. -/
theorem relativeDegree_restrict_mul (P : Place k₂ F₂) :
    @relativeDegree k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P
        (Algebra.IsIntegral.trans F₁) =
      P.relativeDegree k₁ F₁ * (P.restrict k₁ F₁).relativeDegree k₀ F₀ := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  rw [relativeDegree_def, relativeDegree_def, relativeDegree_def]
  let _ : Algebra ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers :=
    ((algebraMap (P.restrict k₁ F₁).integers P.integers).comp
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers
        (P.restrict k₁ F₁).integers)).toAlgebra
  let _ : IsLocalHom
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers) :=
    RingHom.isLocalHom_comp _ _
  let _ : IsScalarTower ((P.restrict k₁ F₁).restrict k₀ F₀).integers
      (P.restrict k₁ F₁).integers P.integers :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hfinrank : Module.finrank (P.restrict k₀ F₀).ResidueField P.ResidueField =
      Module.finrank ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField P.ResidueField := by
    refine Algebra.finrank_eq_of_equiv_equiv
      (RingEquiv.cast (R := fun Q : Place k₀ F₀ ↦ Q.ResidueField)
        (restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P).symm)
      (RingEquiv.refl P.ResidueField) ?_
    exact (algebraMap_comp_cast_restrict_restrict P).trans (RingHom.id_comp _).symm
  rw [hfinrank]
  simpa only [mul_comm] using
    (Module.finrank_mul_finrank
      ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField
      (P.restrict k₁ F₁).ResidueField P.ResidueField).symm

/-- **A place has relative degree one over the bottom of a tower exactly when it does on both
steps**: `f(P₂ / P₀) = 1` if and only if `f(P₂ / P₁) = 1` and `f(P₁ / P₀) = 1`. -/
theorem relativeDegree_eq_one_iff_relativeDegree_eq_one_and_restrict (P : Place k₂ F₂) :
    @relativeDegree k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁) = 1 ↔
      P.relativeDegree k₁ F₁ = 1 ∧ (P.restrict k₁ F₁).relativeDegree k₀ F₀ = 1 := by
  rw [relativeDegree_restrict_mul (k₁ := k₁) (F₁ := F₁), mul_eq_one]

/-- **Inseparable residue degrees are multiplicative in towers**:
`[F₂_P : F₀_{P ∩ F₀}]ᵢ = [F₂_P : F₁_{P ∩ F₁}]ᵢ [F₁_{P ∩ F₁} : F₀_{P ∩ F₀}]ᵢ`, the bottom step read
at the twice-restricted place `(P ∩ F₁) ∩ F₀`. -/
theorem finInsepDegree_residueField_restrict_mul (P : Place k₂ F₂) :
    Field.finInsepDegree
        (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P
          (Algebra.IsIntegral.trans F₁)).ResidueField P.ResidueField =
      Field.finInsepDegree (P.restrict k₁ F₁).ResidueField P.ResidueField *
        Field.finInsepDegree ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField
          (P.restrict k₁ F₁).ResidueField := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  let _ : Algebra ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers :=
    ((algebraMap (P.restrict k₁ F₁).integers P.integers).comp
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers
        (P.restrict k₁ F₁).integers)).toAlgebra
  let _ : IsLocalHom
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers) :=
    RingHom.isLocalHom_comp _ _
  let _ : IsScalarTower ((P.restrict k₁ F₁).restrict k₀ F₀).integers
      (P.restrict k₁ F₁).integers P.integers :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Compare the two bottom residue fields along the identification of the two places.
  let c := RingEquiv.cast (R := fun Q : Place k₀ F₀ ↦ Q.ResidueField)
    (restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P).symm
  let _ : Algebra (P.restrict k₀ F₀).ResidueField
      ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField := (c : _ →+* _).toAlgebra
  let _ : IsScalarTower (P.restrict k₀ F₀).ResidueField
      ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField P.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (RingHom.congr_fun (algebraMap_comp_cast_restrict_restrict P) x).symm
  rw [← Field.finInsepDegree_eq_of_surjective
    (E := ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField) c.surjective, mul_comm]
  exact (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic
    ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField (P.restrict k₁ F₁).ResidueField
    P.ResidueField).symm

/-- The residue extension of `P` over `F₀` is separable exactly when both steps of the tower of
residue fields through `P ∩ F₁` are, the bottom step read at the twice-restricted place
`(P ∩ F₁) ∩ F₀`. -/
private theorem isSeparable_residueField_restrict_iff (P : Place k₂ F₂) :
    Algebra.IsSeparable
        (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁)).ResidueField
        P.ResidueField ↔
      Algebra.IsSeparable (P.restrict k₁ F₁).ResidueField P.ResidueField ∧
        Algebra.IsSeparable ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField
          (P.restrict k₁ F₁).ResidueField := by
  let _ : Algebra ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers :=
    ((algebraMap (P.restrict k₁ F₁).integers P.integers).comp
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers
        (P.restrict k₁ F₁).integers)).toAlgebra
  let _ : IsLocalHom
      (algebraMap ((P.restrict k₁ F₁).restrict k₀ F₀).integers P.integers) :=
    RingHom.isLocalHom_comp _ _
  let _ : IsScalarTower ((P.restrict k₁ F₁).restrict k₀ F₀).integers
      (P.restrict k₁ F₁).integers P.integers :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [Algebra.IsSeparable.iff_of_equiv_equiv
    (RingEquiv.cast (R := fun Q : Place k₀ F₀ ↦ Q.ResidueField)
      (restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P).symm)
    (RingEquiv.refl P.ResidueField)
    ((algebraMap_comp_cast_restrict_restrict P).trans (RingHom.id_comp _).symm)]
  exact ⟨fun _ ↦ ⟨Algebra.isSeparable_tower_top_of_isSeparable
      ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField _ _,
    Algebra.isSeparable_tower_bot_of_isSeparable _ _ P.ResidueField⟩,
    fun ⟨_, _⟩ ↦ .trans _ (P.restrict k₁ F₁).ResidueField _⟩

/-- An element of the intermediate residue field that is separable over the bottom residue
field has separable image in the top residue field. -/
theorem isSeparable_algebraMap_residueField_restrict (P : Place k₂ F₂)
    {x : (P.restrict k₁ F₁).ResidueField}
    (hx : IsSeparable ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField x) :
    IsSeparable
      (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁)).ResidueField
      (algebraMap (P.restrict k₁ F₁).ResidueField P.ResidueField x) := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  let Q := P.restrict k₁ F₁
  let R := Q.restrict k₀ F₀
  let _ : Algebra R.integers P.integers :=
    ((algebraMap Q.integers P.integers).comp (algebraMap R.integers Q.integers)).toAlgebra
  let _ : IsLocalHom (algebraMap R.integers P.integers) := RingHom.isLocalHom_comp _ _
  let _ : IsScalarTower R.integers Q.integers P.integers :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := IsScalarTower.toAlgHom R.ResidueField Q.ResidueField P.ResidueField
  let e := RingEquiv.cast (R := fun S : Place k₀ F₀ ↦ S.ResidueField)
    (restrict_restrict (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P)
  have he : (algebraMap (P.restrict k₀ F₀).ResidueField P.ResidueField).comp e =
      (RingEquiv.refl P.ResidueField : P.ResidueField →+* P.ResidueField).comp
        (algebraMap R.ResidueField P.ResidueField) := by
    have hcomp := algebraMap_comp_cast_restrict_restrict
      (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P
    rw [← hcomp]
    ext y
    exact congrArg (algebraMap R.ResidueField P.ResidueField) (e.symm_apply_apply y)
  exact (hx.map f f.injective).of_equiv_equiv e (.refl _) he

variable (k₀ F₀) in
/-- **Separability of residue extensions passes to the top of a tower**: if the residue extension
of `P` over `F₀` is separable, so is its residue extension over `F₁`. -/
theorem isSeparable_residueField_restrict_top (P : Place k₂ F₂)
    [Algebra.IsSeparable
      (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁)).ResidueField
      P.ResidueField] :
    Algebra.IsSeparable (P.restrict k₁ F₁).ResidueField P.ResidueField :=
  ((isSeparable_residueField_restrict_iff (k₀ := k₀) (F₀ := F₀) (k₁ := k₁) (F₁ := F₁) P).1 ‹_›).1

/-- **Separability of residue extensions passes to the bottom of a tower**: if the residue
extension of `P` over `F₀` is separable, so is the residue extension of `P ∩ F₁` over `F₀`. -/
theorem isSeparable_residueField_restrict_bot (P : Place k₂ F₂)
    [Algebra.IsSeparable
      (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁)).ResidueField
      P.ResidueField] :
    Algebra.IsSeparable ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField
      (P.restrict k₁ F₁).ResidueField :=
  ((isSeparable_residueField_restrict_iff P).1 ‹_›).2

/-- **Separability of residue extensions is transitive in a tower**: if the residue extension of
`P` over `F₁` and the residue extension of `P ∩ F₁` over `F₀` are separable, so is the residue
extension of `P` over `F₀`. -/
theorem isSeparable_residueField_restrict_trans (P : Place k₂ F₂)
    [Algebra.IsSeparable (P.restrict k₁ F₁).ResidueField P.ResidueField]
    [Algebra.IsSeparable ((P.restrict k₁ F₁).restrict k₀ F₀).ResidueField
      (P.restrict k₁ F₁).ResidueField] :
    Algebra.IsSeparable
      (@restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P (Algebra.IsIntegral.trans F₁)).ResidueField
      P.ResidueField :=
  (isSeparable_residueField_restrict_iff P).2 ⟨‹_›, ‹_›⟩

end Place

end TauCeti

end
