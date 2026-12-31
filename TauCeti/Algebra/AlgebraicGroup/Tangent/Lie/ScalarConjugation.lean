/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.Bialgebra.ScalarConjugation

/-!
# Differentials and scalar automorphisms

Let `G` be an affine group over a commutative ring `R` whose cotangent space at the identity is
finite projective, and let `S` be a commutative `R`-algebra. The Lie algebra of `G_S` is the scalar
extension of the Lie algebra of `G` (`Derivation.cotangentDualBaseChangeEquiv`). This file proves
that the tangent vectors `1 ⊗ x` defined over `R` are fixed by the automorphisms `σ` of `S` over
`R`, and that a homomorphism over `S` and its conjugate by `σ` have the same differential at `1 ⊗ x`
whenever one of these differentials is again defined over `R`.

## Main results

* `Derivation.cotangentDualBaseChangeEquiv_one_tmul_apply_cotangentMap_smul`: a tangent vector
  defined over `R`, as a functional, commutes with the scalar automorphisms.
* `Derivation.dualCotangentMap_scalarConj_eq_of_eq`: if a homomorphism sends a tangent vector
  defined over `R` to one defined over `R`, then so do its scalar conjugates, with the same value.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open TauCeti
open scoped TensorProduct

namespace Derivation

variable {R S H H' : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [Bialgebra R H]
  [CommRing H'] [Bialgebra R H'] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- A tangent vector `1 ⊗ x` defined over `R`, as a functional on the cotangent space of
`S ⊗[R] H`, commutes with the automorphisms of `S` over `R`. -/
theorem cotangentDualBaseChangeEquiv_one_tmul_apply_cotangentMap_smul (σ : S ≃ₐ[R] S)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) (z : S ⊗[R] H) :
    cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x) (Bialgebra.cotangentMap S (S ⊗[R] H) (σ • z)) =
      σ (cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x)
        (Bialgebra.cotangentMap S (S ⊗[R] H) z)) := by
  have h (c : S) (a : H) : (c ⊗ₜ[R] a : S ⊗[R] H) = c • (1 ⊗ₜ a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [ScalarAut.smul_add_tensor, map_add, hy, hz]
  | tmul c a =>
    rw [ScalarAut.smul_tmul, h, h c, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, cotangentDualBaseChangeEquiv_tmul_apply_cotangentMap, smul_eq_mul,
      smul_eq_mul, map_mul, one_mul, AlgEquiv.commutes]

variable [Module.Finite R (Bialgebra.CotangentSpace R H')]
  [Module.Projective R (Bialgebra.CotangentSpace R H')]

/-- If the differential of a homomorphism over `S` sends a tangent vector `x` defined over `R` to a
tangent vector `y` defined over `R`, then so does the differential of its conjugate by each
automorphism `σ` of `S` over `R`. -/
theorem dualCotangentMap_scalarConj_eq_of_eq (σ : S ≃ₐ[R] S) {f : S ⊗[R] H' →ₐc[S] S ⊗[R] H}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    {y : Module.Dual R (Bialgebra.CotangentSpace R H')}
    (h : dualCotangentMap f (cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x)) =
      cotangentDualBaseChangeEquiv R S H' (1 ⊗ₜ y)) :
    dualCotangentMap (f.scalarConj σ) (cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ x)) =
      cotangentDualBaseChangeEquiv R S H' (1 ⊗ₜ y) := by
  refine Bialgebra.dual_ext_cotangentMap_one_tmul fun a ↦ ?_
  rw [dualCotangentMap_apply_cotangentMap, BialgHom.scalarConj_one_tmul,
    cotangentDualBaseChangeEquiv_one_tmul_apply_cotangentMap_smul,
    ← dualCotangentMap_apply_cotangentMap, h,
    ← cotangentDualBaseChangeEquiv_one_tmul_apply_cotangentMap_smul, ScalarAut.smul_tmul, map_one]

end Derivation
