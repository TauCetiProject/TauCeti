/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Nat
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Grading
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Basic

/-!
# Braiding relative quadratic algebras by tensor length

Crossing an element of right length `j` with one of left length `i` contributes
the scalar `q ^ (j * i)`. Parameter one gives the ordinary tensor product,
and parameter minus one gives the sign braiding. Checking the four crossings of
base elements and generators suffices to construct a map out of the product.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.RelativeQuadraticAlgebra

variable {k S V T W : Type*} [CommRing k]
  [Ring S] [Algebra k S] [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]
  [Ring T] [Algebra k T] [AddCommGroup W] [Module k W] [Module T W] [Module Tᵐᵒᵖ W]
  [IsScalarTower k T W] [IsScalarTower k Tᵐᵒᵖ W] [SMulCommClass T Tᵐᵒᵖ W]
  (R : Relations k S V) (P : Relations k T W) (q : k)

local notation "A" => RelativeQuadraticAlgebra R
local notation "B" => RelativeQuadraticAlgebra P

/-- The braided tensor product of two relative quadratic algebras, graded by tensor length. -/
abbrev lengthProduct := BraidedTensorProduct k (lengthPiece R) (lengthPiece P) (AddChar.natBichar q)

local notation "inclL" => BraidedTensorProduct.includeLeft (lengthPiece R) (lengthPiece P)
  (AddChar.natBichar q)
local notation "inclR" => BraidedTensorProduct.includeRight (lengthPiece R) (lengthPiece P)
  (AddChar.natBichar q)
local notation "tp" => BraidedTensorProduct.tmul (lengthPiece R) (lengthPiece P)
  (AddChar.natBichar q)

/-- Crossing the length-one generators contributes one factor of the braiding parameter. -/
theorem lengthProduct_generator_mul (v : V) (w : W) :
    inclR (ι P w) * inclL (ι R v) = q • (inclL (ι R v) * inclR (ι P w)) := by
  simpa only [AddChar.natBichar_apply, Nat.mul_one, pow_one] using
    BraidedTensorProduct.includeRight_mul_includeLeft_of_mem (lengthPiece R) (lengthPiece P)
      (AddChar.natBichar q) (ι_mem_lengthPiece_one R v) (ι_mem_lengthPiece_one P w)

private def ordinaryLengthProductEquivAux (χ : AddChar ℕ (AddChar ℕ k)) (hχ : χ = 1) :
    {e : BraidedTensorProduct k (lengthPiece R) (lengthPiece P) χ ≃ₐ[k] (A ⊗[k] B) //
      ∀ z, e z = z.toTensorProduct} := by
  subst χ
  exact ⟨BraidedTensorProduct.trivialAlgEquiv _ _, BraidedTensorProduct.trivialAlgEquiv_apply _ _⟩

/-- When the crossing parameter equals one, the length product is the ordinary tensor
product. The source retains the given parameter in its algebra structure. -/
def ordinaryLengthProductEquivOfEqOne (hq : q = 1) :
    lengthProduct R P q ≃ₐ[k] (A ⊗[k] B) :=
  (ordinaryLengthProductEquivAux R P (AddChar.natBichar q)
    ((congrArg AddChar.natBichar hq).trans AddChar.natBichar_one)).val

/-- The comparison at a trivial parameter recovers the underlying tensor. -/
@[simp]
theorem ordinaryLengthProductEquivOfEqOne_apply (hq : q = 1) (z : lengthProduct R P q) :
    ordinaryLengthProductEquivOfEqOne R P q hq z = z.toTensorProduct :=
  (ordinaryLengthProductEquivAux R P (AddChar.natBichar q)
    ((congrArg AddChar.natBichar hq).trans AddChar.natBichar_one)).property z

/-- The inverse equips an ordinary tensor with the given trivial braiding. -/
@[simp]
theorem ordinaryLengthProductEquivOfEqOne_symm_apply (hq : q = 1) (z : A ⊗[k] B) :
    (ordinaryLengthProductEquivOfEqOne R P q hq).symm z =
      BraidedTensorProduct.of (lengthPiece R) (lengthPiece P) (AddChar.natBichar q) z := by
  apply (ordinaryLengthProductEquivOfEqOne R P q hq).injective
  simp only [AlgEquiv.apply_symm_apply, ordinaryLengthProductEquivOfEqOne_apply,
    BraidedTensorProduct.toTensorProduct_of]

/-- At parameter one the length product is canonically the ordinary algebra tensor product. -/
def ordinaryLengthProductEquiv : lengthProduct R P (1 : k) ≃ₐ[k] (A ⊗[k] B) :=
  ordinaryLengthProductEquivOfEqOne R P 1 rfl

/-- The canonical comparison with the ordinary product recovers the underlying tensor. -/
@[simp]
theorem ordinaryLengthProductEquiv_apply (z : lengthProduct R P (1 : k)) :
    ordinaryLengthProductEquiv R P z = z.toTensorProduct :=
  ordinaryLengthProductEquivOfEqOne_apply R P 1 rfl z

/-- The inverse comparison regards an ordinary tensor as a braided tensor. -/
@[simp]
theorem ordinaryLengthProductEquiv_symm_apply (z : A ⊗[k] B) :
    (ordinaryLengthProductEquiv R P).symm z =
      BraidedTensorProduct.of (lengthPiece R) (lengthPiece P) (AddChar.natBichar (1 : k)) z :=
  ordinaryLengthProductEquivOfEqOne_symm_apply R P 1 rfl z

variable {C : Type*} [Semiring C] [Algebra k C]

variable (f : RelativeQuadraticAlgebra R →ₐ[k] C)
  (g : RelativeQuadraticAlgebra P →ₐ[k] C)

private theorem cross_right {i : ℕ} (a : C)
    (hb : ∀ t, g (base P t) * a = a * g (base P t))
    (hv : ∀ w, g (ι P w) * a = q ^ i • (a * g (ι P w)))
    {j : ℕ} {y : B} (hy : HasLength P j y) : g y * a = q ^ (j * i) • (a * g y) := by
  induction hy with
  | base t => simpa using hb t
  | gen w => simpa using hv w
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [add_mul, mul_add, smul_add, ih₁, ih₂]
  | smul c _ ih => rw [map_smul, smul_mul_assoc, ih, mul_smul_comm, smul_comm c]
  | @mul _ l _ _ _ _ ih₁ ih₂ =>
    rw [map_mul, mul_assoc, ih₂, mul_smul_comm, ← mul_assoc, ih₁]
    simp only [smul_mul_assoc, mul_assoc, smul_smul, Nat.add_mul, pow_add,
      mul_comm (q ^ (l * i))]

/-- The four crossings of bases and generators imply the crossing formula for all
homogeneous elements. -/
theorem crossing_of_mem_lengthPiece
    (hbb : ∀ s t, g (base P t) * f (base R s) = f (base R s) * g (base P t))
    (hbg : ∀ s w, g (ι P w) * f (base R s) = f (base R s) * g (ι P w))
    (hgb : ∀ v t, g (base P t) * f (ι R v) = f (ι R v) * g (base P t))
    (hgg : ∀ v w, g (ι P w) * f (ι R v) = q • (f (ι R v) * g (ι P w)))
    {i j : ℕ} {x : A} (hx : x ∈ lengthPiece R i) {y : B} (hy : y ∈ lengthPiece P j) :
    g y * f x = q ^ (j * i) • (f x * g y) := by
  have hx' := (mem_lengthPiece R i x).1 hx
  have hy' := (mem_lengthPiece P j y).1 hy
  clear hx hy
  induction hx' with
  | base s => exact cross_right P q g _ (hbb s) (by simpa using hbg s) hy'
  | gen v => exact cross_right P q g _ (hgb v) (by simpa using hgg v) hy'
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [add_mul, mul_add, smul_add, ih₁, ih₂]
  | smul c _ ih => rw [map_smul, mul_smul_comm, ih, smul_mul_assoc, smul_comm c]
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul, ← mul_assoc, ih₁, smul_mul_assoc, mul_assoc, ih₂, mul_smul_comm]
    simp only [smul_smul, Nat.mul_add, pow_add, mul_assoc]

variable (hbb : ∀ s t, g (base P t) * f (base R s) = f (base R s) * g (base P t))
  (hbg : ∀ s w, g (ι P w) * f (base R s) = f (base R s) * g (ι P w))
  (hgb : ∀ v t, g (base P t) * f (ι R v) = f (ι R v) * g (base P t))
  (hgg : ∀ v w, g (ι P w) * f (ι R v) = q • (f (ι R v) * g (ι P w)))

/-- Algebra maps from the two factors extend to the length product when they respect
the four crossings of bases and generators. -/
def lengthProductLift : lengthProduct R P q →ₐ[k] C :=
  BraidedTensorProduct.lift (lengthPiece R) (lengthPiece P) (AddChar.natBichar q) f g
    fun _ _ _ hx _ hy ↦ by
      rw [AddChar.natBichar_apply]
      exact crossing_of_mem_lengthPiece R P q f g hbb hbg hgb hgg hx hy

/-- The lift sends a pure tensor to the ordered product of its factor images. -/
@[simp]
theorem lengthProductLift_tmul (x : A) (y : B) :
    lengthProductLift R P q f g hbb hbg hgb hgg (tp x y) = f x * g y := by
  unfold lengthProductLift
  apply BraidedTensorProduct.lift_tmul

/-- The lift restricts along the left factor inclusion to the given left map. -/
@[simp]
theorem lengthProductLift_comp_includeLeft :
    (lengthProductLift R P q f g hbb hbg hgb hgg).comp inclL = f := by
  unfold lengthProductLift
  apply BraidedTensorProduct.lift_comp_includeLeft

/-- The lift restricts along the right factor inclusion to the given right map. -/
@[simp]
theorem lengthProductLift_comp_includeRight :
    (lengthProductLift R P q f g hbb hbg hgb hgg).comp inclR = g := by
  unfold lengthProductLift
  apply BraidedTensorProduct.lift_comp_includeRight

/-- Base and generator values in both factors determine an algebra map out of the length product. -/
theorem lengthProduct_hom_ext {h h' : lengthProduct R P q →ₐ[k] C}
    (hlb : ∀ s, h (inclL (base R s)) = h' (inclL (base R s)))
    (hlv : ∀ v, h (inclL (ι R v)) = h' (inclL (ι R v)))
    (hrb : ∀ t, h (inclR (base P t)) = h' (inclR (base P t)))
    (hrw : ∀ w, h (inclR (ι P w)) = h' (inclR (ι P w))) : h = h' := by
  -- Extensionality for each quadratic factor needs a ring target; this construction
  -- supplies additive inverses while keeping the given semiring structure on C.
  let : Ring C := Algebra.semiringToRing k
  apply BraidedTensorProduct.algHom_ext (𝒜 := lengthPiece R) (ℬ := lengthPiece P)
    (χ := AddChar.natBichar q)
  · apply hom_ext R
    · simpa only [AlgHom.comp_apply] using hlb
    · simpa only [AlgHom.comp_apply] using hlv
  · apply hom_ext P
    · simpa only [AlgHom.comp_apply] using hrb
    · simpa only [AlgHom.comp_apply] using hrw

end TauCeti.RelativeQuadraticAlgebra
