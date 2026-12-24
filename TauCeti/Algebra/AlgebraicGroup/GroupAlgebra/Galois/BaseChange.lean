/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Invariants
import TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra

/-!
# Scalar extension of an invariant group algebra

The natural map from `L ⊗[k] (L[M])^Gal(L/k)` to `L[M]` is surjective when the
automorphism group of `L/k` is finite. Here the action twists both the coefficients and the
exponents, with the latter specified by an integral representation on the abelian group `M`.
The scalar-extension map is Mathlib's `AlgHom.liftEquiv` applied to the invariant-subalgebra
inclusion; it sends `a ⊗ x` to `a • x`.

For a finite Galois extension this map is an algebra equivalence. This identifies the scalar
extension of the descended coordinate algebra with the split group algebra, as needed for
groups of multiplicative type and non-split tori. Transporting the Hopf structure additionally
requires the analogous identification on tensor squares.

The results are instances of the descent results for every action of `L ≃ₐ[k] L` on an
`L`-algebra that is semilinear over `L`, in
`TauCeti.RepresentationTheory.GaloisDescent.FixedSubalgebra`; the equivalence is
`MonoidHom.fixedSubalgebraBaseChangeEquiv`. Injectivity needs only `IsGalois k L`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]

/-- Scalar extension of the invariant group-algebra inclusion is surjective. In particular,
this holds over every finite Galois extension, without a characteristic restriction or a
finite-generation hypothesis on the exponent group. -/
theorem liftEquiv_groupAlgebraInvariants_surjective
    [Finite (L ≃ₐ[k] L)] (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    Function.Surjective
      (AlgHom.liftEquiv k L (groupAlgebraInvariants rho)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraInvariants rho).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_surjective _ (groupAlgebraAction_smul rho) _
    fun x ↦ (mem_groupAlgebraInvariants_iff rho x).mpr

variable [IsGalois k L]

/-- Over a Galois extension, possibly infinite, scalar extension of the invariant group-algebra
inclusion is injective. The exponent group need not be finitely generated. -/
theorem liftEquiv_groupAlgebraInvariants_injective
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    Function.Injective
      (AlgHom.liftEquiv k L (groupAlgebraInvariants rho)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraInvariants rho).val) :=
  MonoidHom.liftEquiv_fixedSubalgebra_injective _ (groupAlgebraAction_smul rho) _
    fun x ↦ (mem_groupAlgebraInvariants_iff rho x).mp

variable [FiniteDimensional k L]

/-- The invariant group algebra descends the split coordinate algebra along a finite Galois
extension: extending its scalars recovers the original group algebra. -/
noncomputable def groupAlgebraInvariantsBaseChangeEquiv
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    L ⊗[k] groupAlgebraInvariants rho ≃ₐ[L] MonoidAlgebra L (Multiplicative M) :=
  (groupAlgebraAction rho).fixedSubalgebraBaseChangeEquiv (groupAlgebraAction_smul rho) _
    (mem_groupAlgebraInvariants_iff rho)

/-- The descent equivalence is scalar multiplication on pure tensors. -/
@[simp]
theorem groupAlgebraInvariantsBaseChangeEquiv_tmul
    (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (a : L) (x : groupAlgebraInvariants rho) :
    groupAlgebraInvariantsBaseChangeEquiv rho (a ⊗ₜ[k] x) =
      a • (x : MonoidAlgebra L (Multiplicative M)) :=
  MonoidHom.fixedSubalgebraBaseChangeEquiv_tmul _ (groupAlgebraAction_smul rho) _
    (mem_groupAlgebraInvariants_iff rho) a x

/-- The inverse descent equivalence sends an invariant element to its tensor with one. -/
@[simp]
theorem groupAlgebraInvariantsBaseChangeEquiv_symm_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (x : groupAlgebraInvariants rho) :
    (groupAlgebraInvariantsBaseChangeEquiv rho).symm
      (x : MonoidAlgebra L (Multiplicative M)) = 1 ⊗ₜ[k] x :=
  MonoidHom.fixedSubalgebraBaseChangeEquiv_symm_apply _ (groupAlgebraAction_smul rho) _
    (mem_groupAlgebraInvariants_iff rho) x

end TauCeti.GaloisDescent
