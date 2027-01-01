/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra

/-!
# Points acting on the symmetric algebra of a representation

Let `M` be a comodule over a commutative Hopf algebra `H`. The symmetric algebra of `M`, with its
multiplicative coaction `TauCeti.ComoduleAlgebra.symmetricAlgebra`, is the representation of
`Spec H` on which a base-valued point `g` acts by the algebra endomorphism `Sym(g)` extending its
action on `M`. The differentiated form of this statement is
`TauCeti.ComoduleAlgebra.differential_symmetricAlgebra`.

## Main results

* `TauCeti.ComoduleAlgebra.basePointsRepresentation_symmetricAlgebra`: a base-valued point acts on
  `SymmetricAlgebra R M` by `SymmetricAlgebra.map` of its action on `M`.
-/

public section

namespace TauCeti.ComoduleAlgebra

variable {R H M : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M]

attribute [local instance] symmetricAlgebra

/-- **Points act on a symmetric algebra by algebra endomorphisms**: a base-valued point `g` acts on
the symmetric algebra of a comodule `M` by the algebra endomorphism extending its action on `M`. -/
theorem basePointsRepresentation_symmetricAlgebra (g : WithConv (H →ₐ[R] R)) :
    Comodule.basePointsRepresentation (H := H) (SymmetricAlgebra R M) g =
      (SymmetricAlgebra.map R (Comodule.basePointsRepresentation (H := H) M g)).toLinearMap := by
  refine LinearMap.ext fun p ↦ ?_
  rw [AlgHom.toLinearMap_apply]
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one 1 coact_one]
  | ι x =>
    simp [Comodule.basePointsRepresentation_apply_eq_tensorComponent, symmetricAlgebra_coact,
      LinearMap.rTensor_def, LinearMap.tensorComponent_map]
  | mul p q hp hq =>
    rw [map_mul (SymmetricAlgebra.map R _), ← hp, ← hq]
    simp only [Comodule.basePointsRepresentation_apply_eq_tensorComponent, coact_mul]
    rw [LinearMap.tensorComponent_mul (φ := g.ofConv.toLinearMap) (ψ := g.ofConv.toLinearMap)
      (φ' := 0) (ψ' := 0) (by simp)]
    simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]

end TauCeti.ComoduleAlgebra
