/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.BilinearForm.Squares
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint
import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

/-!
# Exterior squares and skew-adjoint endomorphisms

A perfect symmetric bilinear form on a finite projective module identifies the second exterior
power with its skew-adjoint endomorphisms, provided `2` is regular. The construction factors
through alternating bilinear forms and Mathlib's dual pairing for exterior powers. In particular,
the skew-adjoint endomorphisms of a finite free module of rank `n` have rank `n.choose 2`.

Over a field, a nondegenerate form on a finite-dimensional vector space is perfect, as witnessed
by `LinearMap.BilinForm.toDual`. Over a commutative ring, perfection means that the linear map
from the module to its dual is bijective.

## Main definitions

* `LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint`: the linear equivalence from the second
  exterior power to the skew-adjoint endomorphisms.

## Main results

* `LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint_apply_ιMulti_apply`: the action of a
  decomposable bivector.
* `LinearMap.BilinForm.finrank_skewAdjointSubmodule`: on a module of rank `n`, the skew-adjoint
  endomorphisms have rank `n.choose 2`.
-/

public section

open LinearMap (BilinForm)

universe u v

namespace LinearMap.BilinForm

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

attribute [local instance 100] LieRing.ofAssociativeRing in
private noncomputable def skewAdjointEquivExteriorDual
    (B : BilinForm R V) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h2 : IsLeftRegular (2 : R)) :
    skewAdjointLieSubalgebra B ≃ₗ[R] Module.Dual R (⋀[R]^2 V) where
  toFun f := exteriorPower.alternatingMapLinearEquiv
    (LinearMap.IsAlt.toAlternatingMap
      (hBsymm.isAlt_compLeft_of_skewAdjoint (A := (f : Module.End R V)) h2
        (by
          rw [← mem_skewAdjointSubmodule, ← skewAdjointLieSubalgebra_toSubmodule,
            LieSubalgebra.mem_toSubmodule]
          exact f.property)))
  invFun ψ := ⟨(LinearEquiv.ofBijective B hB).symm.comp
    (TauCeti.BilinForm.ofExteriorSquareDual ψ), by
    rw [← LieSubalgebra.mem_toSubmodule, skewAdjointLieSubalgebra_toSubmodule,
      mem_skewAdjointSubmodule, IsSkewAdjoint, IsAdjointPair]
    intro x y
    have hxy := (TauCeti.BilinForm.isAlt_ofExteriorSquareDual ψ).neg_eq x y
    rw [LinearMap.comp_apply, Pi.neg_apply, map_neg, hBsymm.eq x]
    simpa using congrArg Neg.neg hxy⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    apply hB.injective
    ext y
    simp [TauCeti.BilinForm.ofExteriorSquareDual_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      LinearMap.IsAlt.toAlternatingMap_apply]
  right_inv ψ := by
    apply TauCeti.BilinForm.ofExteriorSquareDual_injective
    ext x y
    simp [TauCeti.BilinForm.ofExteriorSquareDual_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      LinearMap.IsAlt.toAlternatingMap_apply]
  map_add' f g := by
    apply exteriorPower.linearMap_ext
    ext v
    simp [LinearMap.IsAlt.toAlternatingMap_apply]
  map_smul' c f := by
    apply exteriorPower.linearMap_ext
    ext v
    simp [LinearMap.IsAlt.toAlternatingMap_apply]

private theorem skewAdjointEquivExteriorDual_apply_ιMulti
    (B : BilinForm R V) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h2 : IsLeftRegular (2 : R)) (f : skewAdjointLieSubalgebra B) (x y : V) :
    skewAdjointEquivExteriorDual B hB hBsymm h2 f
      (exteriorPower.ιMulti R 2 ![x, y]) = B ((f : Module.End R V) x) y := by
  simp [skewAdjointEquivExteriorDual,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.IsAlt.toAlternatingMap_apply]

section Projective

variable [Module.Projective R V] [Module.Finite R V]

/-- A perfect symmetric bilinear form on a finite projective module identifies the second
exterior power with its skew-adjoint endomorphisms. The sign is chosen to agree with the normalized
Clifford bivector action. -/
noncomputable def exteriorSquareEquivSkewAdjoint
    (B : BilinForm R V) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h2 : IsLeftRegular (2 : R)) : ⋀[R]^2 V ≃ₗ[R] skewAdjointLieSubalgebra B :=
  (LinearEquiv.neg R).trans <|
    (LinearEquiv.ofBijective
      ((exteriorPower.pairingDual R V 2).comp (exteriorPower.map 2 B))
      ((exteriorPower.bijective_pairingDual_of_projective (R := R) (M := V) 2).comp
        ⟨exteriorPower.map_injective (LinearEquiv.ofBijective B hB).symm (by ext; simp),
          exteriorPower.map_surjective hB.surjective⟩)).trans
      (skewAdjointEquivExteriorDual B hB hBsymm h2).symm

/-- The bivector `u ∧ v` sends `x` to `B v x • u - B u x • v`. -/
@[simp]
theorem exteriorSquareEquivSkewAdjoint_apply_ιMulti_apply
    (B : BilinForm R V) (hB : Function.Bijective B) (hBsymm : B.IsSymm)
    (h2 : IsLeftRegular (2 : R)) (u v x : V) :
    ((exteriorSquareEquivSkewAdjoint B hB hBsymm h2
      (exteriorPower.ιMulti R 2 ![u, v]) : skewAdjointLieSubalgebra B) : Module.End R V) x =
      B v x • u - B u x • v := by
  apply hB.injective
  ext y
  rw [← skewAdjointEquivExteriorDual_apply_ιMulti B hB hBsymm h2]
  -- Evaluate the transported exterior form after cancelling the skew-adjoint equivalence.
  have hcomp : skewAdjointEquivExteriorDual B hB hBsymm h2
      (exteriorSquareEquivSkewAdjoint B hB hBsymm h2
        (exteriorPower.ιMulti R 2 ![u, v])) =
      (exteriorPower.pairingDual R V 2)
        (exteriorPower.map 2 B (-exteriorPower.ιMulti R 2 ![u, v])) := by
    simp [exteriorSquareEquivSkewAdjoint]
  rw [hcomp]
  simp [exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_fin_two]

end Projective

variable [Module.Free R V] [Module.Finite R V]

/-- The endomorphisms skew-adjoint for a perfect symmetric bilinear form on a finite free module
of rank `n` form a module of rank `n.choose 2`, the rank of the second exterior power. -/
theorem finrank_skewAdjointSubmodule [Nontrivial R] {B : BilinForm R V}
    (hB : Function.Bijective B) (hBsymm : B.IsSymm) (h2 : IsLeftRegular (2 : R)) :
    Module.finrank R B.skewAdjointSubmodule = (Module.finrank R V).choose 2 := by
  rw [← skewAdjointLieSubalgebra_toSubmodule, ← exteriorPower.finrank_eq]
  -- A Lie subalgebra and its underlying submodule have the same elements and module structure.
  exact (exteriorSquareEquivSkewAdjoint B hB hBsymm h2).finrank_eq.symm

end LinearMap.BilinForm
