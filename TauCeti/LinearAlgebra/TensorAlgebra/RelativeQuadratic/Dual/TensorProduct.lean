/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Grading
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.TensorProduct.Pure.Orthogonal

/-!
# Right quadratic duals of tensor products

The dual of the product with crossing `yx = q • (xy)` is the product of the right
quadratic duals with parameter `-q`. In particular, the dual of the ordinary product
has crossing sign `(-1) ^ (i * j)` in lengths `i` and `j`. The dual of the signed
product is the ordinary tensor product. No inverse of `q` is needed.

The two comparison hypotheses separate the identification of generators from
detection of mixed relations. For finitely generated projective right modules
they follow from `generatorDualEquiv` and `BimoduleRightDual.external_bijective`.
Projectivity of the coefficient algebras over the ground ring controls the pure blocks.

## Source

Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation
by The Tau Ceti contributors, stages 27 and 30 (final Git tree
`6d0dc7a24351c35a40022ed385c50c9c9c1e0fd0`).
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation

variable {k A B V W : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [Module A V] [Module Aᵐᵒᵖ V]
  [IsScalarTower k A V] [IsScalarTower k Aᵐᵒᵖ V] [SMulCommClass A Aᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module B W] [Module Bᵐᵒᵖ W]
  [IsScalarTower k B W] [IsScalarTower k Bᵐᵒᵖ W] [SMulCommClass B Bᵐᵒᵖ W]
  [Module.Projective k A] [Module.Projective k B]
  (R : Relations k A V) (P : Relations k B W) (q : k)
  (hgen : Function.Bijective (generatorDualMap k A B V W))
  (hinj : Function.Injective (BimoduleRightDual.external k A B V W))

local notation "Vd" => BimoduleRightDual A V
local notation "Wd" => BimoduleRightDual B W
local notation "Gd" => GeneratorModule k A B Vd Wd
local notation "e" => generatorDualMap k A B V W
local notation "Qd" => orthogonal (productRelations R P q)
local notation "Rd" => orthogonal R
local notation "Pd" => orthogonal P
local notation "D" => productRelations Rd Pd (-q)
local notation "tp" =>
  BraidedTensorProduct.tmul (lengthPiece Rd) (lengthPiece Pd) (AddChar.natBichar (-q))

/-- The external generator pairing identifies the product presentation of the dual
factors with the presentation by the orthogonal of the original product relations. -/
def dualPresentationEquiv : RelativeQuadraticAlgebra D ≃ₐ[k] rightQuadraticDual
    (productRelations R P q) := by
  let d := LinearEquiv.ofBijective e hgen
  have hl (c : A ⊗[k] B) (g : Gd) : d (c • g) = c • d g := generatorDualMap_smul k A B V W c g
  have hr (c : A ⊗[k] B) (g : Gd) : d (op c • g) = op c • d g :=
    generatorDualMap_op_smul k A B V W c g
  have hs : (BalancedTensorProduct.congr d d hr hl).toLinearMap = dualSquareMap k A B V W :=
    BalancedTensorProduct.hom_ext fun x y ↦ by
      simp only [LinearEquiv.coe_toLinearMap, BalancedTensorProduct.congr_tmul, dualSquareMap_tmul,
        d, LinearEquiv.ofBijective_apply]
  refine congrGenerators D Qd d hl hr fun z ↦ ?_
  rw [← LinearEquiv.coe_toLinearMap, hs]
  exact dualSquareMap_mem_orthogonal_iff R P q hinj z

/-- The change of presentation is over the tensor product of the base algebras. -/
@[simp] theorem dualPresentationEquiv_base (c : A ⊗[k] B) :
    dualPresentationEquiv R P q hgen hinj (base D c) = base Qd c := by
  unfold dualPresentationEquiv
  apply congrGenerators_base

/-- The comparison acts on each generator by the external pairing. -/
@[simp] theorem dualPresentationEquiv_ι (g : Gd) :
    dualPresentationEquiv R P q hgen hinj (ι D g) = ι Qd (e g) := by
  unfold dualPresentationEquiv
  apply congrGenerators_ι

/-- The inverse change of presentation fixes the base. -/
@[simp] theorem dualPresentationEquiv_symm_base (c : A ⊗[k] B) :
    (dualPresentationEquiv R P q hgen hinj).symm (base Qd c) = base D c := by
  rw [AlgEquiv.symm_apply_eq, dualPresentationEquiv_base]

/-- On any dual generator the inverse acts by the inverse generator pairing. -/
@[simp] theorem dualPresentationEquiv_symm_ι
    (φ : BimoduleRightDual (A ⊗[k] B) (GeneratorModule k A B V W)) :
    (dualPresentationEquiv R P q hgen hinj).symm (ι Qd φ) =
      ι D ((LinearEquiv.ofBijective e hgen).symm φ) := by
  rw [AlgEquiv.symm_apply_eq, dualPresentationEquiv_ι, LinearEquiv.apply_ofBijective_symm_apply]

/-- The right quadratic dual of a product is the length product of the right quadratic
duals with the opposite crossing parameter. -/
def dualProductEquiv : rightQuadraticDual (productRelations R P q) ≃ₐ[k]
    lengthProduct Rd Pd (-q) :=
  (dualPresentationEquiv R P q hgen hinj).symm.trans (presentationEquiv Rd Pd (-q))

/-- The equivalence identifies tensor length in the dual with total degree on the product. -/
@[simp] theorem dualProductEquiv_mem_grading_iff {n : ℕ}
    {x : rightQuadraticDual (productRelations R P q)} :
    dualProductEquiv R P q hgen hinj x ∈
      BraidedTensorProduct.grading (lengthPiece Rd) (lengthPiece Pd) (AddChar.natBichar (-q)) n ↔
    x ∈ lengthPiece Qd n := by
  rw [dualProductEquiv, AlgEquiv.trans_apply, presentationEquiv_mem_grading_iff]
  obtain ⟨y, rfl⟩ := (dualPresentationEquiv R P q hgen hinj).surjective x
  rw [AlgEquiv.symm_apply_apply, dualPresentationEquiv]
  exact (congrGenerators_mem_lengthPiece_iff _ _ _ _ _ _).symm

/-- On the identified dual presentation, the comparison is the product presentation map. -/
@[simp] theorem dualProductEquiv_dualPresentationEquiv (x : RelativeQuadraticAlgebra D) :
    dualProductEquiv R P q hgen hinj (dualPresentationEquiv R P q hgen hinj x) =
      presentationEquiv Rd Pd (-q) x := by
  simp only [dualProductEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- Base tensors map to the tensor of their two base classes. -/
@[simp] theorem dualProductEquiv_base (a : A) (b : B) :
    dualProductEquiv R P q hgen hinj (base Qd (a ⊗ₜ[k] b)) = tp (base Rd a) (base Pd b) := by
  rw [← dualPresentationEquiv_base R P q hgen hinj, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_base]

/-- A left dual letter with a right coefficient retains that coefficient. -/
@[simp] theorem dualProductEquiv_left (f : Vd) (b : B) :
    dualProductEquiv R P q hgen hinj (ι Qd (e (GeneratorModule.mk k A B Vd Wd (f ⊗ₜ[k] b) 0))) =
      tp (ι Rd f) (base Pd b) := by
  rw [← dualPresentationEquiv_ι R P q hgen hinj, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_left]

/-- A right dual letter with a left coefficient retains that coefficient. -/
@[simp] theorem dualProductEquiv_right (a : A) (g : Wd) :
    dualProductEquiv R P q hgen hinj (ι Qd (e (GeneratorModule.mk k A B Vd Wd 0 (a ⊗ₜ[k] g)))) =
      tp (base Rd a) (ι Pd g) := by
  rw [← dualPresentationEquiv_ι R P q hgen hinj, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_right]

/-- A left dual generator maps to the first tensor factor. -/
@[simp] theorem dualProductEquiv_leftGenerator (f : Vd) :
    dualProductEquiv R P q hgen hinj (ι Qd (e (leftGenerator k A B Vd Wd f))) =
      tp (ι Rd f) 1 := by
  rw [← dualPresentationEquiv_ι R P q hgen hinj, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_leftGenerator]

/-- A right dual generator maps to the second tensor factor. -/
@[simp] theorem dualProductEquiv_rightGenerator (g : Wd) :
    dualProductEquiv R P q hgen hinj (ι Qd (e (rightGenerator k A B Vd Wd g))) =
      tp 1 (ι Pd g) := by
  rw [← dualPresentationEquiv_ι R P q hgen hinj, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_rightGenerator]

/-- The inverse multiplies the images of the dual factors in left-to-right order. -/
@[simp] theorem dualProductEquiv_symm_tmul (x : rightQuadraticDual R) (y : rightQuadraticDual P) :
    (dualProductEquiv R P q hgen hinj).symm (tp x y) =
      dualPresentationEquiv R P q hgen hinj (includeLeftFactor Rd Pd (-q) x) *
      dualPresentationEquiv R P q hgen hinj (includeRightFactor Rd Pd (-q) y) := by
  simp only [dualProductEquiv, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    presentationEquiv_symm_tmul, map_mul]

/-- Interchanging homogeneous dual factors raises the new crossing parameter to the
product of their lengths. For the ordinary product this gives the Koszul sign. -/
theorem dualPresentationEquiv_mul_of_mem {i j : ℕ} {x : rightQuadraticDual R}
    {y : rightQuadraticDual P} (hx : x ∈ lengthPiece Rd i) (hy : y ∈ lengthPiece Pd j) :
    dualPresentationEquiv R P q hgen hinj (includeRightFactor Rd Pd (-q) y) *
      dualPresentationEquiv R P q hgen hinj (includeLeftFactor Rd Pd (-q) x) =
    (-q) ^ (j * i) •
      (dualPresentationEquiv R P q hgen hinj (includeLeftFactor Rd Pd (-q) x) *
        dualPresentationEquiv R P q hgen hinj (includeRightFactor Rd Pd (-q) y)) := by
  apply (dualProductEquiv R P q hgen hinj).injective
  simp only [map_mul, map_smul, dualProductEquiv_dualPresentationEquiv,
    presentationEquiv_includeLeftFactor, presentationEquiv_includeRightFactor,
    BraidedTensorProduct.tmul_one_mul_one_tmul,
    BraidedTensorProduct.one_tmul_mul_tmul_one_of_mem _ _ _ hx hy, AddChar.natBichar_apply]

/-- The right quadratic dual of the signed product is the ordinary tensor product
of the two right quadratic duals. -/
def dualSignedProductEquiv :
    rightQuadraticDual (productRelations R P (-1 : k)) ≃ₐ[k]
      (rightQuadraticDual R ⊗[k] rightQuadraticDual P) :=
  (dualProductEquiv R P (-1) hgen hinj).trans
    (ordinaryLengthProductEquivOfEqOne Rd Pd _ (neg_neg (1 : k)))

/-- The signed comparison returns the underlying tensor of the general comparison. -/
@[simp] theorem dualSignedProductEquiv_apply (x : rightQuadraticDual (productRelations R P (-1))) :
    dualSignedProductEquiv R P hgen hinj x =
      (dualProductEquiv R P (-1) hgen hinj x).toTensorProduct := by
  rw [dualSignedProductEquiv, AlgEquiv.trans_apply, ordinaryLengthProductEquivOfEqOne_apply]

/-- The inverse comparison for the signed product is the inverse of the general
comparison on the same underlying tensor. -/
@[simp] theorem dualSignedProductEquiv_symm_apply
    (z : rightQuadraticDual R ⊗[k] rightQuadraticDual P) :
    (dualSignedProductEquiv R P hgen hinj).symm z =
      (dualProductEquiv R P (-1) hgen hinj).symm
        (BraidedTensorProduct.of (lengthPiece Rd) (lengthPiece Pd) (AddChar.natBichar (-(-1 : k)))
          z) := by
  rw [dualSignedProductEquiv, AlgEquiv.symm_trans_apply,
    ordinaryLengthProductEquivOfEqOne_symm_apply]

end TauCeti.RelativeQuadraticAlgebra.TensorProductPresentation
