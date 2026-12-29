/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Product

/-!
# Weight spaces of finite direct sums

Let `C` be a coalgebra over `R` with a morphism of coalgebras `π : C → R[X]`, for instance the
coordinate ring of an affine group with a homomorphism from the diagonalizable group `D(X)`. A
vector of a finite direct sum of `C`-comodules has weight `x` exactly when all its components do. So
the weights of the direct sum are the weights of the summands.

## Main results

* `TauCeti.DiagonalizableGroup.weightSpace_pi`: the weight spaces of a finite direct sum.
* `TauCeti.DiagonalizableGroup.weightSpace_pi_ne_bot_iff`: the weights of a finite direct sum.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

namespace TauCeti.DiagonalizableGroup

variable {R C X ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Fintype ι] [DecidableEq ι] {B : ι → Type*} [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]
  (c : ∀ i, Comodule R C (B i)) (π : C →ₗc[R] MonoidAlgebra R X) (x : X)

/-- A vector of a finite direct sum of comodules has weight `x` exactly when all its components
have weight `x`. -/
theorem weightSpace_pi :
    letI := Comodule.pi (R := R) (C := C) B c
    weightSpace (∀ i, B i) π x = Submodule.pi Set.univ fun i ↦ weightSpace (B i) π x := by
  let := Comodule.pi (R := R) (C := C) B c
  ext v
  rw [Submodule.mem_pi]
  refine ⟨fun hv i _ ↦ ?_, fun hv ↦ ?_⟩
  · simpa using map_mem_weightSpace π (Comodule.piProj B c i) hv
  · rw [← Finset.univ_sum_single v]
    exact sum_mem fun i _ ↦ by
      simpa using map_mem_weightSpace π (Comodule.piSingle B c i) (hv i trivial)

/-- The weights of a finite direct sum of comodules are the weights of the summands. -/
theorem weightSpace_pi_ne_bot_iff :
    letI := Comodule.pi (R := R) (C := C) B c
    weightSpace (∀ i, B i) π x ≠ ⊥ ↔ ∃ i, weightSpace (B i) π x ≠ ⊥ := by
  let := Comodule.pi (R := R) (C := C) B c
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    rw [weightSpace_pi, Submodule.mem_pi] at hv
    exact ⟨i, (Submodule.ne_bot_iff _).mpr ⟨v i, hv i trivial, hi⟩⟩
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hi
    exact (Submodule.ne_bot_iff _).mpr ⟨_, map_mem_weightSpace π (Comodule.piSingle B c i) hv, by
      simpa using hv0⟩

end TauCeti.DiagonalizableGroup
