/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Invariants
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.Injective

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

Surjectivity and injectivity hold for every `k`-algebra action on `L[Multiplicative M]` that is
semilinear over `L` (`TauCeti.GaloisDescent.liftEquiv_fixedSubalgebra_surjective` and
`TauCeti.GaloisDescent.liftEquiv_fixedSubalgebra_injective`). The action of this file and the
action twisted by a crossed cocycle in `Galois/Twisted.lean` use them.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.23 and Appendix A.64.
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k L M : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup M]

/-- A `k`-algebra action on `L[Multiplicative M]`, as a `k`-linear representation. -/
private noncomputable def actionRep
    (act : (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M))) :
    Representation k (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) where
  toFun σ := (act σ).toLinearMap
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp]
private theorem actionRep_apply
    (act : (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)))
    (σ : L ≃ₐ[k] L) (x : MonoidAlgebra L (Multiplicative M)) :
    actionRep act σ x = act σ x := by
  simp [actionRep]

/-- Let `act` be an action of `L ≃ₐ[k] L` on `L[Multiplicative M]` by `k`-algebra automorphisms
that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. When the automorphism group
of `L/k` is finite, the scalar extension `L ⊗[k] S → L[Multiplicative M]` of the inclusion is
surjective. -/
theorem liftEquiv_fixedSubalgebra_surjective [Finite (L ≃ₐ[k] L)]
    (act : (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k (MonoidAlgebra L (Multiplicative M)))
    (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    Function.Surjective (AlgHom.liftEquiv k L S (MonoidAlgebra L (Multiplicative M)) S.val) := by
  have hrange : (LinearMap.range S.val.toLinearMap : Set (MonoidAlgebra L (Multiplicative M))) =
      (actionRep act).invariants := by
    ext x
    simp [Representation.mem_invariants, hS]
  refine (LinearMap.range_eq_top (f := (AlgHom.liftEquiv k L S _ S.val).toLinearMap)).mp ?_
  rw [AlgHom.liftEquiv_toLinearMap, LinearMap.range_liftBaseChange, hrange]
  exact span_invariants_eq_top fun σ a x ↦ by
    rw [actionRep_apply, actionRep_apply]
    exact hact σ a x

/-- Let `act` be an action of `L ≃ₐ[k] L` on `L[Multiplicative M]` by `k`-algebra automorphisms
that is semilinear over `L`, and let `S` be its fixed `k`-subalgebra. For a Galois extension
`L/k`, possibly infinite, the scalar extension `L ⊗[k] S → L[Multiplicative M]` of the inclusion
is injective. -/
theorem liftEquiv_fixedSubalgebra_injective [IsGalois k L]
    (act : (L ≃ₐ[k] L) →* (MonoidAlgebra L (Multiplicative M) ≃ₐ[k]
      MonoidAlgebra L (Multiplicative M)))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k (MonoidAlgebra L (Multiplicative M)))
    (hS : ∀ x, x ∈ S ↔ ∀ σ, act σ x = x) :
    Function.Injective (AlgHom.liftEquiv k L S (MonoidAlgebra L (Multiplicative M)) S.val) := by
  have h := liftBaseChange_injective_of_invariant_of_isGalois (ρ := actionRep act)
    (f := S.val.toLinearMap) Subtype.val_injective fun σ a x ↦ by
      rw [actionRep_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hact, (hS x).mp x.2 σ]
  rwa [← AlgHom.liftEquiv_toLinearMap] at h

/-- Scalar extension of the invariant group-algebra inclusion is surjective. In particular,
this holds over every finite Galois extension, without a characteristic restriction or a
finite-generation hypothesis on the exponent group. -/
theorem liftEquiv_groupAlgebraInvariants_surjective
    [Finite (L ≃ₐ[k] L)] (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    Function.Surjective
      (AlgHom.liftEquiv k L (groupAlgebraInvariants rho)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraInvariants rho).val) :=
  liftEquiv_fixedSubalgebra_surjective _ (groupAlgebraAction_smul rho) _
    (mem_groupAlgebraInvariants_iff rho)

variable [FiniteDimensional k L] [IsGalois k L]

/-- Over a finite Galois extension, scalar extension of the invariant group-algebra inclusion
is injective. The exponent group need not be finitely generated. -/
theorem liftEquiv_groupAlgebraInvariants_injective
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    Function.Injective
      (AlgHom.liftEquiv k L (groupAlgebraInvariants rho)
        (MonoidAlgebra L (Multiplicative M)) (groupAlgebraInvariants rho).val) := by
  let ρ : Representation k (L ≃ₐ[k] L) (MonoidAlgebra L (Multiplicative M)) :=
    { toFun := fun σ ↦ (groupAlgebraAction rho σ).toLinearMap
      map_one' := by ext x; simp
      map_mul' := by intros; ext x; simp }
  let f := (groupAlgebraInvariants rho).val
  have h := liftBaseChange_injective_of_invariant (L := L) (ρ := ρ) (f := f.toLinearMap)
    Subtype.val_injective (fun σ a x ↦ by
      -- Expand the local representation and inclusion to apply the action's scalar law.
      change groupAlgebraAction rho σ (a • x.val) = σ a • x.val
      rw [groupAlgebraAction_smul,
        (mem_groupAlgebraInvariants_iff rho x).mp x.property σ])
  rwa [← AlgHom.liftEquiv_toLinearMap] at h

/-- The invariant group algebra descends the split coordinate algebra along a finite Galois
extension: extending its scalars recovers the original group algebra. -/
noncomputable def groupAlgebraInvariantsBaseChangeEquiv
    (rho : Representation ℤ (L ≃ₐ[k] L) M) :
    L ⊗[k] groupAlgebraInvariants rho ≃ₐ[L] MonoidAlgebra L (Multiplicative M) :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv k L (groupAlgebraInvariants rho)
      (MonoidAlgebra L (Multiplicative M)) (groupAlgebraInvariants rho).val)
    ⟨liftEquiv_groupAlgebraInvariants_injective rho,
      liftEquiv_groupAlgebraInvariants_surjective rho⟩

/-- The descent equivalence is scalar multiplication on pure tensors. -/
@[simp]
theorem groupAlgebraInvariantsBaseChangeEquiv_tmul
    (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (a : L) (x : groupAlgebraInvariants rho) :
    groupAlgebraInvariantsBaseChangeEquiv rho (a ⊗ₜ[k] x) =
      a • (x : MonoidAlgebra L (Multiplicative M)) := by
  exact (AlgEquiv.ofBijective_apply _ _ _).trans (AlgHom.liftEquiv_tmul _ a x)

/-- The inverse descent equivalence sends an invariant element to its tensor with one. -/
@[simp]
theorem groupAlgebraInvariantsBaseChangeEquiv_symm_apply
    (rho : Representation ℤ (L ≃ₐ[k] L) M)
    (x : groupAlgebraInvariants rho) :
    (groupAlgebraInvariantsBaseChangeEquiv rho).symm
      (x : MonoidAlgebra L (Multiplicative M)) = 1 ⊗ₜ[k] x := by
  apply (groupAlgebraInvariantsBaseChangeEquiv rho).injective
  simp

end TauCeti.GaloisDescent
