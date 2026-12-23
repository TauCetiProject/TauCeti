/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.BaseChange
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Base change and descent of group-like elements

Being group-like can be checked after faithfully flat extension of scalars. This allows a
character whose coefficients lie in a smaller field to be regarded as a character over that field.

Conversely, an algebra map between two rings of scalars carries group-like elements to group-like
elements (`IsGroupLikeElem.rTensor_algHom`).
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- Extending the scalars of a coalgebra along an algebra map `τ : S →ₐ[R] T` preserves group-like
elements: `τ ⊗ C : S ⊗[R] C → T ⊗[R] C` sends group-like elements over `S` to group-like elements
over `T`. -/
theorem _root_.IsGroupLikeElem.rTensor_algHom {R S T C : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra R T] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {x : S ⊗[R] C} (hx : IsGroupLikeElem S x) (τ : S →ₐ[R] T) :
    IsGroupLikeElem T (τ.toLinearMap.rTensor C x) := by
  let _ : Algebra S T := τ.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' τ.comp_algebraMap.symm
  -- `θ` is `τ ⊗ C` as an `S`-linear map, and `Θ` is the map it induces on tensor squares
  let θ : S ⊗[R] C →ₗ[S] T ⊗[R] C :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap S T) LinearMap.id
  let Θ : (S ⊗[R] C) ⊗[S] (S ⊗[R] C) →ₗ[S] (T ⊗[R] C) ⊗[T] (T ⊗[R] C) :=
    TensorProduct.mapOfCompatibleSMul T S S _ _ ∘ₗ TensorProduct.map θ θ
  have hθ (z : S ⊗[R] C) : τ.toLinearMap.rTensor C z = θ z := by
    induction z with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul s c => simp [θ, RingHom.algebraMap_toAlgebra]
  constructor
  · have hcounit (z : S ⊗[R] C) : Coalgebra.counit (R := T) (τ.toLinearMap.rTensor C z) =
        τ (Coalgebra.counit (R := S) z) := by
      induction z with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s c => simp
    rw [hcounit, hx.counit_eq_one, map_one]
  · have hdistrib (s : S) (z : C ⊗[R] C) :
        TensorProduct.AlgebraTensorModule.distribBaseChange R T C C (algebraMap S T s ⊗ₜ z) =
          Θ (TensorProduct.AlgebraTensorModule.distribBaseChange R S C C (s ⊗ₜ z)) := by
      induction z with
      | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul c d => simp [θ, Θ, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    have hcomul (z : S ⊗[R] C) :
        Coalgebra.comul (R := T) (θ z) = Θ (Coalgebra.comul (R := S) z) := by
      induction z with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul s c =>
        rw [Coalgebra.baseChange_comul_tmul, ← hdistrib, ← Coalgebra.baseChange_comul_tmul]
        simp [θ]
    rw [hθ, hcomul, hx.comul_eq_tmul_self]
    simp [Θ]

variable {R K C : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [Module.FaithfullyFlat R K] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- An element of a coalgebra is group-like if and only if it is group-like after faithfully
flat extension of scalars. -/
@[simp]
theorem isGroupLikeElem_one_tmul_iff (x : C) :
    IsGroupLikeElem K ((1 : K) ⊗ₜ[R] x) ↔ IsGroupLikeElem R x := by
  constructor
  · intro hx
    constructor
    · apply FaithfulSMul.algebraMap_injective R K
      simpa [Algebra.smul_def] using hx.counit_eq_one
    · have hcomul := hx.comul_eq_tmul_self
      rw [Coalgebra.baseChange_comul_tmul] at hcomul
      have h := (TensorProduct.AlgebraTensorModule.distribBaseChange R K C C).injective
        (hcomul.trans
          (TensorProduct.AlgebraTensorModule.distribBaseChange_tmul R K x x 1).symm)
      apply sub_eq_zero.mp
      apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := K) _).mp
      simpa only [TensorProduct.tmul_sub, sub_eq_zero] using h
  · intro hx
    constructor
    · simp [hx.counit_eq_one]
    · rw [Coalgebra.baseChange_comul_tmul, hx.comul_eq_tmul_self,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

end TauCeti
