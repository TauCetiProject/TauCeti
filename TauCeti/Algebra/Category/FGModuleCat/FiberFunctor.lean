/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# Pivotal functors to finite-dimensional vector spaces

Let `F` be a pivotal functor from a pivotal category `C` to finite-dimensional vector spaces over a
field `k` that is injective on the endomorphisms of the tensor unit. Every faithful functor is
injective there.

* If `F` commutes with natural multiples of morphisms, for example if it is additive, then the left
  and the right dimension of an object `X` of `C` both equal the dimension of the vector space
  `F.obj X`.
* If `C` and `F` are `k`-linear, then the left and the right trace of an endomorphism `f` both equal
  the linear trace of `F.map f`.

This applies to the forgetful functors from finite-dimensional representations and from the Drinfeld
center of a category of finite-dimensional representations.

## Main results

* `CategoryTheory.Functor.rightDim_eq_finrank_nsmul` and
  `CategoryTheory.Functor.leftDim_eq_finrank_nsmul`: the two dimensions.
* `CategoryTheory.Functor.rightTrace_eq_trace_smul` and
  `CategoryTheory.Functor.leftTrace_eq_trace_smul`: the two traces.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Module TauCeti

namespace CategoryTheory.Functor

universe u

variable {k : Type u} [Field k] {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C] (F : C ⥤ FGModuleCat.{u} k) [F.Monoidal] [F.IsPivotal]
  (hF : Function.Injective (F.map : (𝟙_ C ⟶ 𝟙_ C) → (F.obj (𝟙_ C) ⟶ F.obj (𝟙_ C))))

include hF

/-- **The right dimension is the dimension of the underlying vector space**, for a pivotal functor
to finite-dimensional vector spaces that commutes with natural multiples of morphisms, for example
an additive one, and that is injective on the endomorphisms of the unit. -/
theorem rightDim_eq_finrank_nsmul [F.Linear ℕ] (X : C) :
    rightDim X = finrank k (F.obj X) • 𝟙 (𝟙_ C) := by
  refine hF ?_
  have h := F.rightDim_map X
  rw [← quantumDim_eq_rightDim, FGModuleCat.quantumDim_eq_smul, Nat.cast_smul_eq_nsmul] at h
  calc F.map (rightDim X) = η F ≫ (ε F ≫ F.map (rightDim X) ≫ η F) ≫ ε F := by simp
    _ = F.map (finrank k (F.obj X) • 𝟙 (𝟙_ C)) := by simp [← h, F.map_smul]

/-- **The left dimension is the dimension of the underlying vector space**, for a pivotal functor
to finite-dimensional vector spaces that commutes with natural multiples of morphisms, for example
an additive one, and that is injective on the endomorphisms of the unit. -/
theorem leftDim_eq_finrank_nsmul [F.Linear ℕ] (X : C) :
    leftDim X = finrank k (F.obj X) • 𝟙 (𝟙_ C) := by
  have := F.sphericalCategory_of_injective hF
  rw [leftDim_eq_rightDim, F.rightDim_eq_finrank_nsmul hF]

variable [CategoryTheory.Linear k C] [F.Linear k]

/-- **The right trace is the trace of the underlying linear map**, for a `k`-linear pivotal functor
to finite-dimensional vector spaces that is injective on the endomorphisms of the unit. -/
theorem rightTrace_eq_trace_smul {X : C} (f : X ⟶ X) :
    rightTrace f = LinearMap.trace k (F.obj X) (F.map f).hom.hom • 𝟙 (𝟙_ C) := by
  refine hF ?_
  have h := F.rightTrace_map f
  rw [← trace_eq_rightTrace, FGModuleCat.trace_eq_smul] at h
  calc F.map (rightTrace f) = η F ≫ (ε F ≫ F.map (rightTrace f) ≫ η F) ≫ ε F := by simp
    _ = F.map (LinearMap.trace k (F.obj X) (F.map f).hom.hom • 𝟙 (𝟙_ C)) := by
      simp [← h, F.map_smul]

/-- **The left trace is the trace of the underlying linear map**, for a `k`-linear pivotal functor
to finite-dimensional vector spaces that is injective on the endomorphisms of the unit. -/
theorem leftTrace_eq_trace_smul {X : C} (f : X ⟶ X) :
    leftTrace f = LinearMap.trace k (F.obj X) (F.map f).hom.hom • 𝟙 (𝟙_ C) := by
  have := F.sphericalCategory_of_injective hF
  rw [SphericalCategory.leftTrace_eq_rightTrace, F.rightTrace_eq_trace_smul hF]

end CategoryTheory.Functor
