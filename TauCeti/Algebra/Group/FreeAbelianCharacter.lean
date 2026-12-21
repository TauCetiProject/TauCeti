/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.LinearAlgebra.Finsupp.Defs

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Characters of a free abelian group

The free abelian group on an index type `σ` is modelled as `Multiplicative (σ →₀ ℤ)`: its
underlying additive group `σ →₀ ℤ` is the free `ℤ`-module on `σ`. This file records its
universal property in the form most useful for the functor of points of a split torus: a
homomorphism `Multiplicative (σ →₀ ℤ) →* M` to a commutative group `M` is the same data as a
family `σ → M`, naturally and multiplicatively.

The equivalence sends a homomorphism `χ` to its values `i ↦ χ (ofAdd (single i 1))` on the
standard generators, and a family `c : σ → M` to the unique homomorphism extending it. This is
the many-generator version of Mathlib's `zpowersHom : M ≃ (Multiplicative ℤ →* M)` (the case of
one generator).

## Main definitions

* `TauCeti.freeAbelianPiCharEquiv`: the character equivalence for integer tuples on a
  finite index type.
* `TauCeti.freeAbelianCharEquiv`: the multiplicative equivalence
  `(Multiplicative (σ →₀ ℤ) →* M) ≃* (σ → M)`.

## References

The construction reuses Mathlib's group-algebra-free toolkit: the `Finsupp.liftAddHom`
universal property of `σ →₀ ℤ`, the `ℤ`-power homomorphism `zmultiplesHom`, and the type-tag
adjunction `AddMonoidHom.toMultiplicativeLeft` from `Mathlib.Algebra.Group.TypeTags.Hom`.

The additive shadow of this equivalence is the `R = ℤ` case of Mathlib's
`Finsupp.lift : (σ → M) ≃+ ((σ →₀ ℤ) →ₗ[ℤ] M)`, transported across `addMonoidHomLequivInt` and
the `Multiplicative`/`Additive` type-tag adjunctions. We build it directly from the same
underlying pieces (`Finsupp.liftAddHom` and `zmultiplesHom`) rather than transporting that
chain of isomorphisms so that the forward map is *definitionally* generator evaluation
`χ ↦ fun i => χ (ofAdd (single i 1))`. That keeps `freeAbelianCharEquiv_apply`, `map_mul'`, and
`freeAbelianCharEquiv_comp` true by `rfl`; a transported equivalence would route every
evaluation through the composite transport maps and lose that defeq.
-/

public section

namespace MonoidHom

variable {σ : Type*}

/-- A homomorphism from finitely supported integer exponents is determined by its values on the
standard generators. -/
@[ext]
theorem ext_finsupp_mint {N : Type*} [Monoid N] ⦃f g : Multiplicative (σ →₀ ℤ) →* N⦄
    (h : ∀ i, f (Multiplicative.ofAdd (Finsupp.single i 1)) =
      g (Multiplicative.ofAdd (Finsupp.single i 1))) : f = g :=
  Finsupp.mulHom_ext' fun i => MonoidHom.ext_mint (h i)

/-- Replace the value of a free abelian character on the generator indexed by `i` with `m`,
leaving its other generator values unchanged. -/
noncomputable def updateFinsuppGenerator {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) :
    Multiplicative (σ →₀ ℤ) →* M :=
  χ.comp (Finsupp.eraseAddHom i).toMultiplicative *
    (zpowersHom M m).comp (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative

/-- Evaluate the updated character by separating the exponent of the changed generator. -/
@[simp]
theorem updateFinsuppGenerator_apply {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) (a : σ →₀ ℤ) :
    χ.updateFinsuppGenerator i m (Multiplicative.ofAdd a) =
      χ (Multiplicative.ofAdd (a.erase i)) * m ^ a i := by
  simp [updateFinsuppGenerator, zpowersHom_apply, Finsupp.eraseAddHom, FunLike.evalAddMonoidHom]

end MonoidHom

namespace TauCeti

variable {σ : Type*} {M : Type*} [CommGroup M]

/-- The universal property of the free abelian group `Multiplicative (σ →₀ ℤ)`: a homomorphism
to a commutative group `M` is the same data as a family `σ → M`. The forward map reads off the
values on the standard generators `ofAdd (single i 1)`; the inverse extends a family to the
unique homomorphism through `Finsupp.liftAddHom` and the `ℤ`-power homomorphism. -/
noncomputable def freeAbelianCharEquiv : (Multiplicative (σ →₀ ℤ) →* M) ≃* (σ → M) where
  toFun χ i := χ (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun c := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i => (zmultiplesHom (Additive M)) (Additive.ofMul (c i)))
  map_mul' _ _ := rfl
  right_inv c := by ext; simp
  left_inv χ := by ext; simp

/-- The forward direction of `freeAbelianCharEquiv` evaluates a character on the standard
generator indexed by `i`. -/
@[simp]
theorem freeAbelianCharEquiv_apply (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv χ i = χ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
  (rfl)

/-- The inverse of `freeAbelianCharEquiv` sends the standard generator indexed by `i` to the
chosen coordinate `c i`. -/
theorem freeAbelianCharEquiv_symm_apply_ofAdd_single (c : σ → M) (i : σ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd (Finsupp.single i 1)) = c i := by
  rw [← freeAbelianCharEquiv_apply, MulEquiv.apply_symm_apply]

/-- The inverse of `freeAbelianCharEquiv` evaluates an arbitrary finitely supported integer
combination as the corresponding product of powers of the chosen coordinates. -/
@[simp]
theorem freeAbelianCharEquiv_symm_apply_ofAdd (c : σ → M) (m : σ →₀ ℤ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd m) =
      m.prod fun i n => c i ^ n := by
  simp [freeAbelianCharEquiv, Finsupp.prod, Finsupp.sum]

/-- The characters of a finite integer coordinate lattice are determined by their values on
the standard generators. -/
noncomputable def freeAbelianPiCharEquiv [Fintype σ] :
    (Multiplicative (σ → ℤ) →* M) ≃* (σ → M) :=
  let e := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm.toAddEquiv.toMultiplicative
  e.monoidHomCongrLeft.trans freeAbelianCharEquiv

/-- Evaluation on a standard generator of the finite integer lattice. -/
@[simp] theorem freeAbelianPiCharEquiv_apply [Fintype σ] [DecidableEq σ]
    (χ : Multiplicative (σ → ℤ) →* M) (i : σ) :
    freeAbelianPiCharEquiv χ i = χ (Multiplicative.ofAdd (Pi.single i 1)) := by
  simp only [freeAbelianPiCharEquiv, MulEquiv.trans_apply, freeAbelianCharEquiv_apply,
    MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply]
  -- Expose the inverse equivalence used by precomposition.
  change χ ((AddEquiv.toMultiplicative
    (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm.toAddEquiv).symm
      (Multiplicative.ofAdd (Finsupp.single i 1))) = _
  rw [AddEquiv.toMultiplicative_apply_symm_apply]
  -- The inverse additive equivalence evaluates by the original linear equivalence.
  change χ (Multiplicative.ofAdd
    (Finsupp.linearEquivFunOnFinite ℤ ℤ σ (Finsupp.single i 1))) = _
  rw [Finsupp.linearEquivFunOnFinite_single]

/-- A character specified by generator values evaluates a tuple as a product of integer powers. -/
@[simp] theorem freeAbelianPiCharEquiv_symm_apply_ofAdd [Fintype σ]
    (t : σ → M) (x : σ → ℤ) :
    freeAbelianPiCharEquiv.symm t (Multiplicative.ofAdd x) = ∏ i, t i ^ x i := by
  simp only [freeAbelianPiCharEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_monoidHomCongrLeft,
    MulEquiv.monoidHomCongrLeft_apply, MulEquiv.symm_symm, MonoidHom.comp_apply]
  calc
    _ = freeAbelianCharEquiv.symm t
        (Multiplicative.ofAdd ((Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm x)) :=
      congrArg (freeAbelianCharEquiv.symm t) (AddEquiv.toMultiplicative_apply_apply
        (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).symm.toAddEquiv (Multiplicative.ofAdd x))
    _ = ∏ i, t i ^ x i := by
      rw [freeAbelianCharEquiv_symm_apply_ofAdd, Finsupp.prod_fintype]
      · simp only [Finsupp.linearEquivFunOnFinite_symm_apply]
      · intro i
        exact zpow_zero _

/-- Reading off generator values is natural in the target group: post-composing with a
homomorphism `ψ : M →* N` commutes with `freeAbelianCharEquiv`. -/
theorem freeAbelianCharEquiv_comp {N : Type*} [CommGroup N] (ψ : M →* N)
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv (ψ.comp χ) i = ψ (freeAbelianCharEquiv χ i) :=
  (rfl)

end TauCeti
