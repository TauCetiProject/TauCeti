/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Filtration.Tensor
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ConstantForms
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.LinearForms
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Filtration
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid

/-!
# Tensor products and tensor powers filtered by binary forms and by their duals

Let `R` be a commutative Noetherian ring, let `R_d` be the representation of `SL₂` on the binary
forms of degree `d` over `R`, and let `R_d*` be its dual. If `R` is a field, these are the
costandard objects `∇(d)` and the standard objects `Δ(d)` of the finite-dimensional representations
of `SL₂`. This file proves that the representations with a finite filtration by `R_d`'s are closed
under tensor products, that so are those with a finite filtration by `R_d*`'s, and that the tensor
powers of the standard representation `V` have filtrations of both kinds. So over a field of any
characteristic the tensor powers of `V` are tilting objects.

The filtration of `R_a ⊗ R_b` is `TauCeti.SpecialLinear.exists_finiteFlag_tensor_binaryForms`. The
case of `R_a* ⊗ R_b*` follows from it, because this is the dual of `R_b ⊗ R_a`, and the dual of a
filtered representation is filtered by the duals of the factors
(`TauCeti.FGComoduleCat.hasFiniteFlag_dual`). For the tensor powers note that `V ≅ R_1` is
self-dual.

## Main results

* `TauCeti.SpecialLinear.hasFiniteFlag_binaryForms_tensor`,
  `TauCeti.SpecialLinear.hasFiniteFlag_dual_binaryForms_tensor`: tensor products.
* `TauCeti.SpecialLinear.hasFiniteFlag_binaryForms_tensorPow`,
  `TauCeti.SpecialLinear.hasFiniteFlag_dual_binaryForms_tensorPow`: tensor powers of `V`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.4.21 and II.E.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace TauCeti.SpecialLinear

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

attribute [local instance] standardComodule polynomialComodule Comodule.dual Comodule.tensor

/-- The binary forms of degree `d` as an object of the category of finitely generated
representations of `SL₂`. -/
private noncomputable abbrev binaryFormsObj (R : Type u) [CommRing R] (d : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  FGComoduleCat.of (binaryForms R d)

/-- **Tensor products of representations filtered by binary forms.** If two finitely generated
representations `M` and `N` of `SL₂` over a commutative Noetherian ring have finite filtrations
whose factors are binary forms, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_binaryForms_tensor
    {M N : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms R d) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms R d) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure N) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms R d) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure (M ⊗ N) := by
  refine FGComoduleCat.hasFiniteFlag_tensor hM hN fun a b ↦ ?_
  obtain ⟨F, -⟩ := exists_finiteFlag_tensor_binaryForms R a b
  exact F.hasFiniteFlag

/-- **Tensor products of representations filtered by duals of binary forms.** If two finitely
generated representations `M` and `N` of `SL₂` over a commutative Noetherian ring have finite
filtrations whose factors are duals of binary forms, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_dual_binaryForms_tensor
    {M N : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual R (binaryForms R d)) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual R (binaryForms R d)) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure N) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual R (binaryForms R d)) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure (M ⊗ N) := by
  refine FGComoduleCat.hasFiniteFlag_tensor hM hN fun a b ↦ ?_
  obtain ⟨F, -⟩ := exists_finiteFlag_tensor_binaryForms R b a
  -- `R_a* ⊗ R_b*` is the dual of `R_b ⊗ R_a`.
  have : Module.Projective R (binaryFormsObj R b ⊗ binaryFormsObj R a :
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) :=
    (FGComoduleCat.isProjective_iff _).mp (ObjectProperty.prop_tensor
      ((FGComoduleCat.isProjective_iff (binaryFormsObj R b)).mpr inferInstance)
      ((FGComoduleCat.isProjective_iff (binaryFormsObj R a)).mpr inferInstance))
  -- The chosen right dual `Xᘁ` in `rightDualTensorIso` is `FGComoduleCat.dual R _ X` by definition,
  -- see `FGComoduleCat.rightDual_eq_dual`.
  let t : FGComoduleCat.dual R _ (binaryFormsObj R b ⊗ binaryFormsObj R a) ≅
      FGComoduleCat.dual R _ (binaryFormsObj R a) ⊗ FGComoduleCat.dual R _ (binaryFormsObj R b) :=
    rightDualTensorIso (binaryFormsObj R b) (binaryFormsObj R a)
  exact ObjectProperty.prop_of_iso _ t
    (FGComoduleCat.hasFiniteFlag_dual (Θ := binaryFormsObj R) F.hasFiniteFlag)

variable (R) in
/-- **The tensor powers of the standard representation** of `SL₂` over a commutative Noetherian ring
have finite filtrations whose factors are binary forms. -/
theorem hasFiniteFlag_binaryForms_tensorPow (n : ℕ) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms R d) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure
      (tensorPow (FGComoduleCat.of (Fin 2 → R)) n) := by
  induction n with
  | zero => exact ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨0⟩, ⟨unitIsoConstantForms R⟩⟩
  | succ n ih =>
    exact hasFiniteFlag_binaryForms_tensor
      (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨1⟩, ⟨standardIsoLinearForms R⟩⟩) ih

variable (R) in
/-- **The tensor powers of the standard representation** of `SL₂` over a commutative Noetherian ring
have finite filtrations whose factors are duals of binary forms. -/
theorem hasFiniteFlag_dual_binaryForms_tensorPow (n : ℕ) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual R (binaryForms R d)) :
        FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))).isoClosure
      (tensorPow (FGComoduleCat.of (Fin 2 → R)) n) := by
  induction n with
  | zero =>
    have : Module.Projective R (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :=
      (FGComoduleCat.isProjective_iff _).mp (ObjectProperty.prop_unit _)
    -- The dual in `instExactPairingDual` is `FGComoduleCat.dual` by definition.
    let t : FGComoduleCat.dual R _ (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) ≅
        𝟙_ _ :=
      rightDualIso (X := 𝟙_ _) (FGComoduleCat.instExactPairingDual R _ _) exactPairingUnit
    exact ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨0⟩,
      ⟨t.symm ≪≫ (FGComoduleCat.dualMapIso (unitIsoConstantForms R)).symm⟩⟩
  | succ n ih =>
    -- The standard representation is self-dual.
    let V : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) := FGComoduleCat.of (Fin 2 → R)
    -- The module underlying `V` is `Fin 2 → R` by definition.
    have : Module.Projective R V := inferInstanceAs (Module.Projective R (Fin 2 → R))
    let t : FGComoduleCat.dual R _ V ≅ V :=
      rightDualIso (X := V) (FGComoduleCat.instExactPairingDual R _ _) (standardPairing R)
    exact hasFiniteFlag_dual_binaryForms_tensor (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨1⟩,
      ⟨t.symm ≪≫ (FGComoduleCat.dualMapIso (standardIsoLinearForms R)).symm⟩⟩) ih

end TauCeti.SpecialLinear
