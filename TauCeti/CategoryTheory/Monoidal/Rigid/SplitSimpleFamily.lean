/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rotation
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Duals and split simple families

Let `S` be a split simple family of a monoidal `R`-linear category `C`. Every object of `C` is a
finite biproduct of members of `S`, so `C` is rigid as soon as every member has a right and a left
dual. If `R` is nontrivial, a right dual of a member is again isomorphic to a member, because its
endomorphisms have rank one.

If the members involved have two-sided duals, the double right adjoint mate of a morphism
`S a ⊗ S b ⟶ S c` is its threefold rotation (`CategoryTheory.ExactPairing.rotate`) up to an explicit
scalar, a quotient of products of the values of the loops of the six objects. No pivotal structure
is assumed.

## Main definitions

* `TauCeti.IsSplitSimpleFamily.rigidCategory`: duals of the members give duals of all objects.
* `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` and
  `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso`: the duals of a member obtained in this way
  are isomorphic to the given ones, compatibly with evaluation and coevaluation.

## Main results

* `TauCeti.IsSplitSimpleFamily.existsUnique_nonempty_iso_of_exactPairing`: over a nontrivial
  commutative semiring, a right dual of a member is isomorphic to exactly one member.
* `TauCeti.IsSplitSimpleFamily.injective_algebraMap_end_tensorUnit` and
  `TauCeti.IsSplitSimpleFamily.injective_smul_id_tensorUnit`: the scalars act faithfully on the
  tensor unit.
* `TauCeti.IsSplitSimpleFamily.rightMate_rightMate_eq_smul_rotate_rotate_rotate`: the double
  mate of a morphism `S a ⊗ S b ⟶ S c` is a scalar multiple of its threefold rotation.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace TauCeti.IsSplitSimpleFamily

universe w v u

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)

include hS in
/-- Over a nontrivial commutative semiring, a right dual of a member of a split simple family is
isomorphic to exactly one member. -/
theorem existsUnique_nonempty_iso_of_exactPairing [MonoidalLinear R C] [Nontrivial R]
    (i : ι) (Y : C) [ExactPairing (S i) Y] : ∃! j, Nonempty (Y ≅ S j) := by
  -- `End Y ≃ Hom(Y, 𝟙 ⊗ Y) ≃ Hom(Y ⊗ S i, 𝟙) ≃ Hom(S i, S i ⊗ 𝟙) ≃ End (S i)`
  let e := (Linear.homCongr R (Iso.refl Y) (λ_ Y).symm).trans
    ((tensorRightHomLinearEquiv R Y (S i) Y (𝟙_ C)).symm.trans
      ((tensorLeftHomLinearEquiv R (S i) (S i) Y (𝟙_ C)).trans
        (Linear.homCongr R (Iso.refl (S i)) (ρ_ (S i)))))
  rw [← hS.finrank_end_eq_one_iff, e.finrank_eq, hS.finrank_hom_self]

include hS in
/-- If a split simple family is nonempty, scalars are determined by their multiples of the identity
of the tensor unit. The tensor unit need not be a member of the family. -/
theorem injective_smul_id_tensorUnit (i : ι) :
    Function.Injective fun r : R ↦ r • 𝟙 (𝟙_ C) := fun r s h ↦ by
  have inj (j : ι) (hj : r • 𝟙 (S j) = s • 𝟙 (S j)) : r = s :=
    (hS.bijective_algebraMap j).1 <| End.ext <| by
      rwa [End.algebraMap_asHom, End.algebraMap_asHom]
  obtain ⟨κ, _, k, ⟨e⟩⟩ := hS.exists_iso_biproduct (𝟙_ C)
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    -- The tensor unit is zero, so `S i ≅ 𝟙_ C ⊗ S i` is zero.
    have h0 : 𝟙 (𝟙_ C) = 0 := by
      rw [← e.hom_inv_id, biproduct.hom_ext e.hom 0 fun j ↦ isEmptyElim j, zero_comp]
    have h1 : 𝟙 (S i) = 0 := by
      simpa using congrArg (fun f ↦ (λ_ (S i)).inv ≫ f ▷ S i ≫ (λ_ (S i)).hom) h0
    exact inj i (by rw [h1, smul_zero, smul_zero])
  | inr hκ =>
    -- The scalars act faithfully on any summand of the tensor unit.
    obtain ⟨j⟩ := hκ
    refine inj (k j) ?_
    simpa using congrArg (fun f ↦ biproduct.ι (fun j ↦ S (k j)) j ≫ e.inv ≫ f ≫ e.hom ≫
      biproduct.π (fun j ↦ S (k j)) j) h

include hS in
/-- If a split simple family is nonempty, the scalars act faithfully on the tensor unit. The tensor
unit need not be a member of the family. -/
theorem injective_algebraMap_end_tensorUnit (i : ι) :
    Function.Injective (algebraMap R (End (𝟙_ C))) := fun r s h ↦
  hS.injective_smul_id_tensorUnit i <| by
    simpa only [End.algebraMap_asHom] using congrArg End.asHom h

section DoubleMate

open ExactPairing

variable [MonoidalLinear R C]

omit [HasFiniteBiproducts C] in
/-- Closing up scalars: if `g ≫ f` is the scalar `r` and the composite of the rotations of `g` and
`f` is the scalar `r'`, then `r' * x = r * z`, where `x` and `z` are the values of the loops of `X`
and `Z`. -/
private theorem mul_eq_mul_of_corotate_comp_rotate
    (hu : Function.Injective (algebraMap R (End (𝟙_ C)))) {X X' Y Z Z' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X) (pZ : ExactPairing Z Z') (pZ' : ExactPairing Z' Z) {x z r r' : R}
    (hx : η_ X X' ≫ ε_ X' X = x • 𝟙 (𝟙_ C)) (hz : η_ Z Z' ≫ ε_ Z' Z = z • 𝟙 (𝟙_ C))
    {g : Z ⟶ X ⊗ Y} {f : X ⊗ Y ⟶ Z} (hr : g ≫ f = r • 𝟙 Z)
    (hr' : corotate pX pZ g ≫ rotate pX' pZ' f = r' • 𝟙 X') : r' * x = r * z := by
  have h := coevaluation_comp_corotate_comp_rotate_evaluation pX pX' pZ pZ' g f
  rw [hr, hr', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, whiskerLeft_id,
    id_whiskerRight, Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, hx, hz, smul_smul, smul_smul] at h
  refine hu (End.ext ?_)
  rwa [End.algebraMap_asHom, End.algebraMap_asHom]

include hS in
/-- **The double mate is a threefold rotation**, up to a scalar. Let `S a'`, `S b'` and `S c'` be
two-sided duals of `S a`, `S b` and `S c`, and let the loops of the six objects have the values
`s⁻¹`. Then the double right adjoint mate of `f : S a ⊗ S b ⟶ S c`, for the tensor product pairings
of `S a ⊗ S b` with `S b' ⊗ S a'` and back, is `(s_{a'} s_{b'} s_c) / (s_a s_b s_{c'})` times the
threefold rotation of `f`. -/
theorem rightMate_rightMate_eq_smul_rotate_rotate_rotate {a a' b b' c c' : ι}
    (pa : ExactPairing (S a) (S a')) (pa' : ExactPairing (S a') (S a))
    (pb : ExactPairing (S b) (S b')) (pb' : ExactPairing (S b') (S b))
    (pc : ExactPairing (S c) (S c')) (pc' : ExactPairing (S c') (S c))
    {sa sa' sb sb' sc sc' : Rˣ}
    (ha : η_ (S a) (S a') ≫ ε_ (S a') (S a) = (↑sa⁻¹ : R) • 𝟙 (𝟙_ C))
    (ha' : η_ (S a') (S a) ≫ ε_ (S a) (S a') = (↑sa'⁻¹ : R) • 𝟙 (𝟙_ C))
    (hb : η_ (S b) (S b') ≫ ε_ (S b') (S b) = (↑sb⁻¹ : R) • 𝟙 (𝟙_ C))
    (hb' : η_ (S b') (S b) ≫ ε_ (S b) (S b') = (↑sb'⁻¹ : R) • 𝟙 (𝟙_ C))
    (hc : η_ (S c) (S c') ≫ ε_ (S c') (S c) = (↑sc⁻¹ : R) • 𝟙 (𝟙_ C))
    (hc' : η_ (S c') (S c) ≫ ε_ (S c) (S c') = (↑sc'⁻¹ : R) • 𝟙 (𝟙_ C))
    (f : S a ⊗ S b ⟶ S c) :
    rightMate pc' (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b))
        (rightMate (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) pc f) =
      (↑(sa' * sb' * sc * (sa * sb * sc')⁻¹) : R) •
        rotate pc pb (rotate pb' pa (rotate pa' pc' f)) := by
  -- It is enough to compose with the double mates of the morphisms `g : S c ⟶ S a ⊗ S b`.
  refine hS.homTo_ext c fun h ↦ ?_
  obtain ⟨g, rfl⟩ : ∃ g : S c ⟶ S a ⊗ S b,
      rightMate (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b)) pc'
        (rightMate pc (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) g) = h :=
    ⟨leftMate (tensor : ExactPairing (S a ⊗ S b) (S b' ⊗ S a')) pc
      (leftMate pc' (tensor : ExactPairing (S b' ⊗ S a') (S a ⊗ S b)) h), by
        rw [rightMate_leftMate, rightMate_leftMate]⟩
  have hsc (e : ι) (t : S e ⟶ S e) : ∃ r : R, r • 𝟙 (S e) = t :=
    End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap e).2 t
  obtain ⟨r, hr⟩ := hsc _ (g ≫ f)
  -- On the left the double mate preserves the scalar `g ≫ f`; on the right each rotation
  -- multiplies it by a quotient of loops.
  rw [← comp_rightMate, ← comp_rightMate, ← hr, rightMate_smul, rightMate_smul,
    rightMate_id, rightMate_id,
    ← corotate_corotate_corotate_eq_rightMate_rightMate pa pb pc pa' pb' pc', Linear.comp_smul]
  obtain ⟨r₁, hr₁⟩ := hsc _ (corotate pa pc g ≫ rotate pa' pc' f)
  obtain ⟨r₂, hr₂⟩ := hsc _ (corotate pb pa' (corotate pa pc g) ≫
    rotate pb' pa (rotate pa' pc' f))
  obtain ⟨r₃, hr₃⟩ := hsc _ (corotate pc' pb' (corotate pb pa' (corotate pa pc g)) ≫
    rotate pc pb (rotate pb' pa (rotate pa' pc' f)))
  have hu := hS.injective_algebraMap_end_tensorUnit a
  have h₁ := mul_eq_mul_of_corotate_comp_rotate hu pa pa' pc pc' ha hc hr.symm hr₁.symm
  have h₂ := mul_eq_mul_of_corotate_comp_rotate hu pb pb' pa' pa hb ha' hr₁.symm hr₂.symm
  have h₃ := mul_eq_mul_of_corotate_comp_rotate hu pc' pc pb' pb hc' hb' hr₂.symm hr₃.symm
  rw [← hr₃, smul_smul]
  congr 1
  rw [Units.mul_inv_eq_iff_eq_mul] at h₁ h₂ h₃
  rw [h₃, h₂, h₁]
  simp only [mul_inv, Units.val_mul]
  calc
    r = (sa * ↑sa⁻¹) * (sa' * ↑sa'⁻¹) * (sb * ↑sb⁻¹) * (sb' * ↑sb'⁻¹) * (sc * ↑sc⁻¹) *
        (sc' * ↑sc'⁻¹) * r := by simp
    _ = _ := by ring

end DoubleMate

variable [∀ i, HasRightDual (S i)] [∀ i, HasLeftDual (S i)]

/-- **A category with a split simple family is rigid** if every member of the family has a right and
a left dual. The right dual of `X` is the biproduct of the right duals of the members in a chosen
decomposition of `X` as a finite biproduct of members, and similarly for the left dual. For a member
`S i` it is isomorphic to the given dual, by `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso`
and `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso`. -/
@[instance_reducible]
def rigidCategory : RigidCategory C where
  rightDual X :=
    let D := hS.exists_iso_biproduct X
    let _ : Fintype D.choose := D.choose_spec.choose
    let f := D.choose_spec.choose_spec.choose
    { rightDual := ⨁ fun k ↦ (S (f k))ᘁ
      exact := exactPairingCongrLeft D.choose_spec.choose_spec.choose_spec.some }
  leftDual X :=
    let D := hS.exists_iso_biproduct X
    let _ : Fintype D.choose := D.choose_spec.choose
    let f := D.choose_spec.choose_spec.choose
    { leftDual := ⨁ fun k ↦ ᘁ(S (f k))
      exact := exactPairingCongrRight D.choose_spec.choose_spec.choose_spec.some }

/-- The right dual of a member `S i` in `TauCeti.IsSplitSimpleFamily.rigidCategory` is isomorphic to
the given right dual of `S i`. -/
def rigidCategoryRightDualIso (i : ι) : (hS.rigidCategory.rightDual (S i)).rightDual ≅ (S i)ᘁ :=
  rightDualIso (hS.rigidCategory.rightDual (S i)).exact HasRightDual.exact

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` carries the evaluation
of the right dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem rigidCategoryRightDualIso_hom_whiskerRight_evaluation (i : ι) :
    (hS.rigidCategoryRightDualIso i).hom ▷ S i ≫ ε_ (S i) (S i)ᘁ =
      @ExactPairing.evaluation _ _ _ (S i) _ (hS.rigidCategory.rightDual (S i)).exact :=
  ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryRightDualIso` carries the coevaluation
of the right dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rigidCategoryRightDualIso_hom (i : ι) :
    @ExactPairing.coevaluation _ _ _ (S i) _ (hS.rigidCategory.rightDual (S i)).exact ≫
      S i ◁ (hS.rigidCategoryRightDualIso i).hom = η_ (S i) (S i)ᘁ :=
  ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom _ _

/-- The left dual of a member `S i` in `TauCeti.IsSplitSimpleFamily.rigidCategory` is isomorphic to
the given left dual of `S i`. -/
def rigidCategoryLeftDualIso (i : ι) : (hS.rigidCategory.leftDual (S i)).leftDual ≅ ᘁ(S i) :=
  leftDualIso (hS.rigidCategory.leftDual (S i)).exact HasLeftDual.exact

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso` carries the evaluation of
the left dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem whiskerLeft_rigidCategoryLeftDualIso_hom_evaluation (i : ι) :
    S i ◁ (hS.rigidCategoryLeftDualIso i).hom ≫ ε_ (ᘁ(S i)) (S i) =
      @ExactPairing.evaluation _ _ _ _ (S i) (hS.rigidCategory.leftDual (S i)).exact :=
  ExactPairing.whiskerLeft_leftDualIso_hom_evaluation _ _

/-- The isomorphism `TauCeti.IsSplitSimpleFamily.rigidCategoryLeftDualIso` carries the coevaluation
of the left dual in `TauCeti.IsSplitSimpleFamily.rigidCategory` to the given one. -/
@[reassoc]
theorem coevaluation_comp_rigidCategoryLeftDualIso_hom_whiskerRight (i : ι) :
    @ExactPairing.coevaluation _ _ _ _ (S i) (hS.rigidCategory.leftDual (S i)).exact ≫
      (hS.rigidCategoryLeftDualIso i).hom ▷ S i = η_ (ᘁ(S i)) (S i) :=
  ExactPairing.coevaluation_comp_leftDualIso_hom_whiskerRight _ _

end TauCeti.IsSplitSimpleFamily
