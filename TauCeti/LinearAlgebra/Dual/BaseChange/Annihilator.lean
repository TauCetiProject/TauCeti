/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Dual annihilators after scalar extension

Let `A` be an `R`-algebra and `L` a submodule of an `R`-module `M`. The scalar-extended evaluation
map `A ⊗[R] M^* → (A ⊗[R] M)^*` (`TauCeti.Module.Dual.baseChangeEvaluation`) carries the scalar
extension `A L^⊥` of the dual annihilator of `L` into the dual annihilator `(A L)^⊥` of the scalar
extension of `L` (`TauCeti.Module.Dual.map_baseChange_dualAnnihilator_le`).

When `M` is finite projective and `L` has a complement `T`, the isomorphism
`A ⊗[R] M^* ≅ (A ⊗[R] M)^*` (`TauCeti.Module.Dual.baseChangeEvaluationEquiv`) carries `A L^⊥`
onto `(A L)^⊥` (`TauCeti.Module.Dual.map_baseChange_dualAnnihilator`).

Both are the case of the quotient map `q : M → M / L` of the comparison of the base change of the
range of `q^*` with the range of the dual of the base change of `q`
(`LinearMap.map_range_baseChange_dualMap_le`, `LinearMap.map_range_baseChange_dualMap_eq`, the
latter applying because `M / L` is finite projective): `L^⊥` is the range of `q^*`, and the kernel
of the base change of the surjection `q` is `A L`.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace TauCeti.Module.Dual

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

/-- The scalar-extended evaluation map carries the scalar extension `A L^⊥` of the dual annihilator
of `L` into the dual annihilator `(A L)^⊥` of the scalar extension of `L`. -/
theorem map_baseChange_dualAnnihilator_le (L : Submodule R M) :
    (L.dualAnnihilator.baseChange A).map (baseChangeEvaluation (R := R) (M := M) (A := A)) ≤
      (L.baseChange A).dualAnnihilator := by
  rw [← L.range_dualMap_mkQ_eq, ← LinearMap.range_baseChange]
  refine L.mkQ.map_range_baseChange_dualMap_le.trans ?_
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _
      (LinearMap.baseChange_surjective A L.mkQ_surjective),
    LinearMap.ker_baseChange_of_surjective A _ L.mkQ_surjective, Submodule.ker_mkQ]

/-- For a finite projective module `M` and complementary submodules `L` and `T`, the isomorphism
`A ⊗[R] M^* ≅ (A ⊗[R] M)^*` carries the scalar extension `A L^⊥` of the dual annihilator of `L`
onto the dual annihilator `(A L)^⊥` of the scalar extension of `L`. -/
theorem map_baseChange_dualAnnihilator [Module.Finite R M] [Module.Projective R M]
    {L T : Submodule R M} (h : IsCompl L T) :
    (L.dualAnnihilator.baseChange A).map
        (baseChangeEvaluationEquiv (R := R) (M := M) (A := A)).toLinearMap =
      (L.baseChange A).dualAnnihilator := by
  have := Module.Projective.quotient_of_isCompl h
  rw [baseChangeEvaluationEquiv_toLinearMap, ← L.range_dualMap_mkQ_eq,
    ← LinearMap.range_baseChange, L.mkQ.map_range_baseChange_dualMap_eq,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _
      (LinearMap.baseChange_surjective A L.mkQ_surjective),
    LinearMap.ker_baseChange_of_surjective A _ L.mkQ_surjective, Submodule.ker_mkQ]

end TauCeti.Module.Dual
