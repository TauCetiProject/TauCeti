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
import TauCeti.Algebra.Coalgebra.Comodule.Finite.ExactDual
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor products and tensor powers filtered by binary forms and by their duals

Let `k` be a field, let `R_d` be the representation of `SL₂` on the binary forms of degree `d` over
`k`, and let `R_d*` be its dual. These are the costandard objects `∇(d)` and the standard objects
`Δ(d)` of the finite-dimensional representations of `SL₂`. This file proves, in every
characteristic, that the representations with a finite filtration by `R_d`'s are closed under tensor
products, that so are those with a finite filtration by `R_d*`'s, and that the tensor powers of the
standard representation `V` have filtrations of both kinds. So the tensor powers of `V` are tilting
objects.

The filtration of `R_a ⊗ R_b` is `TauCeti.SpecialLinear.exists_finiteFlag_tensor_binaryForms`. The
case of `R_a* ⊗ R_b*` follows from it, because this is the dual of `R_b ⊗ R_a` and duality is
exact. For the tensor powers note that `V ≅ R_1` is self-dual.

## Main results

* `TauCeti.SpecialLinear.hasFiniteFlag_dual_of_hasFiniteFlag_binaryForms`: duality turns
  filtrations by `R_d`'s into filtrations by `R_d*`'s.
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

variable {k : Type u} [Field k]

attribute [local instance] standardComodule polynomialComodule Comodule.dual

/-- The dual of a finite-dimensional representation of `SL₂` with a finite filtration whose factors
are binary forms has a finite filtration whose factors are duals of binary forms. -/
theorem hasFiniteFlag_dual_of_hasFiniteFlag_binaryForms
    {M : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure M) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual k (binaryForms k d)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure
      (FGComoduleCat.dual k _ M) := by
  refine hM.unop_map_abelian (FGComoduleCat.dualFunctor k _) ?_
  rintro X ⟨_, ⟨d⟩, ⟨e⟩⟩
  exact ⟨_, ⟨d⟩, ⟨((FGComoduleCat.dualFunctor k _).mapIso e).unop.symm⟩⟩

/-- **Tensor products of representations filtered by binary forms.** If two finite-dimensional
representations `M` and `N` of `SL₂` over a field have finite filtrations whose factors are binary
forms, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_binaryForms_tensor
    {M N : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure N) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure (M ⊗ N) := by
  refine hM.tensor_abelian ?_ hN
  rintro X Y ⟨_, ⟨a⟩, ⟨e⟩⟩ ⟨_, ⟨b⟩, ⟨f⟩⟩
  obtain ⟨F, -⟩ := exists_finiteFlag_tensor_binaryForms k a b
  exact ObjectProperty.prop_of_iso _ (e ⊗ᵢ f).symm F.hasFiniteFlag

/-- **Tensor products of representations filtered by duals of binary forms.** If two
finite-dimensional representations `M` and `N` of `SL₂` over a field have finite filtrations whose
factors are duals of binary forms, then so does `M ⊗ N`. -/
theorem hasFiniteFlag_dual_binaryForms_tensor
    {M N : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual k (binaryForms k d)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual k (binaryForms k d)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure N) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual k (binaryForms k d)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure (M ⊗ N) := by
  refine hM.tensor_abelian ?_ hN
  rintro X Y ⟨_, ⟨a⟩, ⟨e⟩⟩ ⟨_, ⟨b⟩, ⟨f⟩⟩
  obtain ⟨F, -⟩ := exists_finiteFlag_tensor_binaryForms k b a
  -- `Δ(a) ⊗ Δ(b)` is the dual of `∇(b) ⊗ ∇(a)`.
  let A (d : ℕ) : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2) :=
    FGComoduleCat.of (binaryForms k d)
  let t : FGComoduleCat.dual k _ (A b ⊗ A a) ≅
      FGComoduleCat.dual k _ (A a) ⊗ FGComoduleCat.dual k _ (A b) :=
    letI := FGComoduleCat.instExactPairingDual k _ (A a)
    letI := FGComoduleCat.instExactPairingDual k _ (A b)
    rightDualIso (X := A b ⊗ A a) (FGComoduleCat.instExactPairingDual k _ _) ExactPairing.tensor
  exact ObjectProperty.prop_of_iso _ (t ≪≫ (e ⊗ᵢ f).symm)
    (hasFiniteFlag_dual_of_hasFiniteFlag_binaryForms F.hasFiniteFlag)

variable (k) in
/-- **The tensor powers of the standard representation** of `SL₂` over a field have finite
filtrations whose factors are binary forms. -/
theorem hasFiniteFlag_binaryForms_tensorPow (n : ℕ) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure
      (tensorPow (FGComoduleCat.of (Fin 2 → k)) n) := by
  induction n with
  | zero => exact ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨0⟩, ⟨unitIsoConstantForms k⟩⟩
  | succ n ih =>
    exact hasFiniteFlag_binaryForms_tensor
      (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨1⟩, ⟨standardIsoLinearForms k⟩⟩) ih

variable (k) in
/-- **The tensor powers of the standard representation** of `SL₂` over a field have finite
filtrations whose factors are duals of binary forms. -/
theorem hasFiniteFlag_dual_binaryForms_tensorPow (n : ℕ) :
    (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObj fun d : ℕ ↦
      (FGComoduleCat.of (Dual k (binaryForms k d)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))).isoClosure
      (tensorPow (FGComoduleCat.of (Fin 2 → k)) n) := by
  let V : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2) := FGComoduleCat.of (Fin 2 → k)
  induction n with
  | zero =>
    let t : FGComoduleCat.dual k _ (𝟙_ (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2))) ≅
        𝟙_ _ :=
      rightDualIso (X := 𝟙_ _) (FGComoduleCat.instExactPairingDual k _ _) inferInstance
    exact ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨0⟩,
      ⟨t.symm ≪≫ ((FGComoduleCat.dualFunctor k _).mapIso (unitIsoConstantForms k)).unop.symm⟩⟩
  | succ n ih =>
    -- The standard representation is self-dual.
    let t : FGComoduleCat.dual k _ V ≅ V :=
      rightDualIso (X := V) (FGComoduleCat.instExactPairingDual k _ _) (standardPairing k)
    exact hasFiniteFlag_dual_binaryForms_tensor (ExactStructure.le_hasFiniteFlag _ _ _ ⟨_, ⟨1⟩,
      ⟨t.symm ≪≫ ((FGComoduleCat.dualFunctor k _).mapIso (standardIsoLinearForms k)).unop.symm⟩⟩) ih

end TauCeti.SpecialLinear
