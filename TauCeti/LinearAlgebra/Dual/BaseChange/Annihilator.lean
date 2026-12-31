/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Dual annihilators after scalar extension

Let `A` be an `R`-algebra, `M` an `R`-module and `L` a submodule of `M` such that `M / L` is
finite projective (for instance, `M` finite projective and `L` complemented). The evaluation map
`A ⊗[R] M^* → (A ⊗[R] M)^*` (`TauCeti.Module.Dual.baseChangeEvaluation`) carries the scalar
extension `A L^⊥` of the dual annihilator of `L` onto the dual annihilator `(A L)^⊥` of the scalar
extension of `L` (`Submodule.map_baseChange_dualAnnihilator`).

This is the case of the quotient map `q : M → M / L` of the identification of the base change of
the range of `q^*` with the range of the dual of the base change of `q`
(`LinearMap.map_range_baseChange_dualMap_eq`, which applies because `M / L` is finite projective):
`L^⊥` is the range of `q^*`, and the kernel of the base change of the surjection `q` is `A L`.
-/

public section

open Module Submodule
open scoped TensorProduct

namespace TauCeti.Module.Dual

variable {R M A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]

/-- For a submodule `L` of `M` with `M / L` finite projective, the evaluation map
`A ⊗[R] M^* → (A ⊗[R] M)^*` carries the scalar extension `A L^⊥` of the dual annihilator of `L`
onto the dual annihilator `(A L)^⊥` of the scalar extension of `L`. -/
theorem _root_.Submodule.map_baseChange_dualAnnihilator (L : Submodule R M)
    [Module.Finite R (M ⧸ L)] [Module.Projective R (M ⧸ L)] :
    (L.dualAnnihilator.baseChange A).map (baseChangeEvaluation (R := R) (M := M) (A := A)) =
      (L.baseChange A).dualAnnihilator := by
  rw [← L.range_dualMap_mkQ_eq,
    ← LinearMap.range_baseChange, L.mkQ.map_range_baseChange_dualMap_eq,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective _
      (LinearMap.baseChange_surjective A L.mkQ_surjective),
    LinearMap.ker_baseChange_of_surjective A _ L.mkQ_surjective, Submodule.ker_mkQ]

end TauCeti.Module.Dual
