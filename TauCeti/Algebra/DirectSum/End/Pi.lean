/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Endomorphisms of a direct sum of modules with no maps between distinct summands

Let `M i` be a family of modules such that every linear map `M i → M j` with `i ≠ j` is zero. Then
an endomorphism of `⨁ i, M i` maps each summand to itself, so it is the same as a family of
endomorphisms of the summands, and an automorphism of `⨁ i, M i` is the same as a family of
automorphisms of the summands. The index type may be infinite.

The primary components of a torsion module over a principal ideal domain are such a family. The
statement about endomorphisms for a module that is the internal direct sum of fully invariant
submodules is Mathlib's `iSupIndep.ringEquiv`, and the one for a finite biproduct in a preadditive
category is `CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPi`. The blocks of an endomorphism
of an arbitrary direct sum are in `TauCeti.Algebra.DirectSum.End.Basic`.

## Main definitions

* `TauCeti.DirectSum.endRingEquivPi`: the ring isomorphism
  `Module.End R (⨁ i, M i) ≃+* ∀ i, Module.End R (M i)`.
* `TauCeti.DirectSum.autMulEquivPi`: the group isomorphism
  `((⨁ i, M i) ≃ₗ[R] ⨁ i, M i) ≃* ∀ i, M i ≃ₗ[R] M i`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10, where the centralizer of a matrix is factored in this way.
* `TauCeti.DirectSum.autMulEquivPi` generalizes `piLinearEquivAutEquiv`, the bijection for a finite
  product, in the file `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` (C. Defant)
  of [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) at
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open scoped DirectSum

namespace TauCeti.DirectSum

variable {R ι : Type*} [Semiring R] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]

/-- If there are no nonzero maps between distinct summands, an endomorphism of `⨁ i, M i` maps the
summand `M i` to itself. -/
theorem apply_lof_eq_lof (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j))
    (f : Module.End R (⨁ i, M i)) (i : ι) (x : M i) :
    f (DirectSum.lof R ι M i x) =
      DirectSum.lof R ι M i (f (DirectSum.lof R ι M i x) i) := by
  refine DFinsupp.ext fun j ↦ ?_
  obtain rfl | hij := eq_or_ne i j
  · rw [DirectSum.lof_apply]
  · have := h hij
    rw [DirectSum.lof_eq_of R ι M i (f _ i), DirectSum.of_eq_of_ne _ _ _ hij.symm]
    exact LinearMap.congr_fun
      (Subsingleton.elim (DirectSum.component R ι M j ∘ₗ f ∘ₗ DirectSum.lof R ι M i) 0) x

/-- **Endomorphisms of a direct sum without maps between distinct summands.** If every linear map
`M i → M j` with `i ≠ j` is zero, the endomorphism ring of `⨁ i, M i` is the product of the
endomorphism rings of the summands. -/
def endRingEquivPi (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j)) :
    Module.End R (⨁ i, M i) ≃+* ∀ i, Module.End R (M i) where
  toFun f i := DirectSum.component R ι M i ∘ₗ f ∘ₗ DirectSum.lof R ι M i
  invFun g := DirectSum.lmap g
  left_inv f := DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
    simpa [← DirectSum.apply_eq_component] using (apply_lof_eq_lof h f i x).symm
  right_inv g := by
    ext i x
    simp
  map_add' f g := funext fun i ↦ by
    rw [LinearMap.add_comp, LinearMap.comp_add, Pi.add_apply]
  map_mul' f g := funext fun i ↦ LinearMap.ext fun x ↦ by
    simp only [Pi.mul_apply, mul_apply_eq_comp, LinearMap.comp_apply,
      ← DirectSum.apply_eq_component]
    rw [← apply_lof_eq_lof h g i x]

/-- The component at `i` of an endomorphism `f` of `⨁ i, M i` maps `x` to the component at `i` of
`f x`. -/
@[simp]
theorem endRingEquivPi_apply_apply (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j))
    (f : Module.End R (⨁ i, M i)) (i : ι) (x : M i) :
    endRingEquivPi h f i x = f (DirectSum.lof R ι M i x) i :=
  (rfl)

/-- A family of endomorphisms of the summands acts on `⨁ i, M i` componentwise. -/
@[simp]
theorem endRingEquivPi_symm_apply (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j))
    (g : ∀ i, Module.End R (M i)) :
    (endRingEquivPi h).symm g = DirectSum.lmap g :=
  (rfl)

/-- **Automorphisms of a direct sum without maps between distinct summands.** If every linear map
`M i → M j` with `i ≠ j` is zero, the automorphism group of `⨁ i, M i` is the product of the
automorphism groups of the summands. -/
def autMulEquivPi (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j)) :
    ((⨁ i, M i) ≃ₗ[R] ⨁ i, M i) ≃* ∀ i, M i ≃ₗ[R] M i :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (⨁ i, M i)).symm.trans <|
    (Units.mapEquiv (endRingEquivPi h).toMulEquiv).trans <|
      MulEquiv.piUnits.trans <|
        MulEquiv.piCongrRight fun i ↦ LinearMap.GeneralLinearGroup.generalLinearEquiv R (M i)

/-- The component at `i` of an automorphism `f` of `⨁ i, M i` maps `x` to the component at `i` of
`f x`. -/
@[simp]
theorem autMulEquivPi_apply_apply (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j))
    (f : (⨁ i, M i) ≃ₗ[R] ⨁ i, M i) (i : ι) (x : M i) :
    autMulEquivPi h f i x = f (DirectSum.lof R ι M i x) i :=
  (rfl)

/-- A family of automorphisms of the summands acts on `⨁ i, M i` componentwise. -/
@[simp]
theorem autMulEquivPi_symm_apply_apply (h : Pairwise fun i j ↦ Subsingleton (M i →ₗ[R] M j))
    (g : ∀ i, M i ≃ₗ[R] M i) (x : ⨁ i, M i) (i : ι) :
    (autMulEquivPi h).symm g x i = g i (x i) :=
  (rfl)

end TauCeti.DirectSum
