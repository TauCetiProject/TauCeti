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
* `TauCeti.DiagonalizableGroup.weightSpace_prod` and
  `TauCeti.DiagonalizableGroup.weightSpace_prod_ne_bot_iff`: the same for the direct sum of two
  comodules.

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
      simpa using map_mem_weightSpace π (Comodule.piSingle B c i) (hv i (Set.mem_univ i))

/-- The weights of a finite direct sum of comodules are the weights of the summands. -/
theorem weightSpace_pi_ne_bot_iff :
    letI := Comodule.pi (R := R) (C := C) B c
    weightSpace (∀ i, B i) π x ≠ ⊥ ↔ ∃ i, weightSpace (B i) π x ≠ ⊥ := by
  let := Comodule.pi (R := R) (C := C) B c
  rw [weightSpace_pi, ← not_forall, not_iff_not]
  simp only [SetLike.ext'_iff, Submodule.coe_pi, Submodule.bot_coe]
  exact Set.univ_pi_eq_singleton_iff

section Prod

attribute [local instance] Comodule.Prod

variable {R C X V W : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid V] [Module R V] [Comodule R C V] [AddCommMonoid W] [Module R W] [Comodule R C W]
  (π : C →ₗc[R] MonoidAlgebra R X) (x : X)

/-- A vector of the direct sum of two comodules has weight `x` exactly when both its components have
weight `x`. -/
theorem weightSpace_prod :
    weightSpace (V × W) π x = (weightSpace V π x).prod (weightSpace W π x) := by
  ext ⟨v, w⟩
  refine ⟨fun hv ↦ ⟨map_mem_weightSpace π Comodule.prodFst hv,
    map_mem_weightSpace π Comodule.prodSnd hv⟩, fun hv ↦ ?_⟩
  rw [← Comodule.prodInl_add_prodInr (R := R) (C := C) v w]
  exact add_mem (map_mem_weightSpace π Comodule.prodInl hv.1)
    (map_mem_weightSpace π Comodule.prodInr hv.2)

/-- The weights of the direct sum of two comodules are the weights of the summands. -/
theorem weightSpace_prod_ne_bot_iff :
    weightSpace (V × W) π x ≠ ⊥ ↔ weightSpace V π x ≠ ⊥ ∨ weightSpace W π x ≠ ⊥ := by
  rw [weightSpace_prod, ne_eq, Submodule.prod_eq_bot_iff, not_and_or]

end Prod

end TauCeti.DiagonalizableGroup
