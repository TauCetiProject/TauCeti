/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Corestriction of relative Hopf modules

Let `A` be an `H`-comodule algebra and let `f : H → K` be a morphism of bialgebras. Corestriction
along `f` makes `A` a `K`-comodule algebra (`TauCeti.ComoduleAlgebra.Corestrict`), and it makes each
relative Hopf module over `A` a relative Hopf module for `K`. If `R`, `H`, `K` and `A` are
commutative rings and `f` is the quotient map to the coordinate ring of a closed subgroup `N` of
`G = Spec H`, this restricts a `G`-equivariant module on `Spec A` to an `N`-equivariant module.

## Main results

* `TauCeti.IsRelativeHopfModule.corestrict`: corestriction preserves relative Hopf modules.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

variable {R H K : Type*} (A N : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring K] [Bialgebra R K] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]

/-- **Corestriction preserves relative Hopf modules.** If `N` is a relative Hopf module over the
`H`-comodule algebra `A`, then it is one over the `K`-comodule algebra `A`, for the coactions
corestricted along a bialgebra morphism `f : H → K`. -/
theorem corestrict (f : H →ₐc[R] K) [IsRelativeHopfModule R H A N] :
    letI := ComoduleAlgebra.Corestrict (A := A) f
    letI : Comodule R K N := Comodule.Corestrict f.toCoalgHom
    IsRelativeHopfModule R K A N := by
  let := ComoduleAlgebra.Corestrict (A := A) f
  let : Comodule R K N := Comodule.Corestrict f.toCoalgHom
  refine ⟨fun a n ↦ ?_⟩
  have h := LinearMap.congr_fun (Comodule.tensorCoact_corestrict (M := A) (N := N) f) (a ⊗ₜ[R] n)
  rw [← ComoduleAlgebra.toComodule_corestrict, LinearMap.comp_apply] at h
  rw [h, Comodule.corestrict_coact_apply, coact_smul, ← LinearMap.lTensor_def,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply]

end TauCeti.IsRelativeHopfModule
