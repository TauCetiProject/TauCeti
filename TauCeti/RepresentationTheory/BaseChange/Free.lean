/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange

/-!
# Extension of scalars of free representations

Let `A` be a commutative semiring, `L` a commutative `A`-algebra and `G` a monoid. The scalar
extension to `L` of the free representation `A[G]^(X)` is the free representation `L[G]^(X)`.

## Main definitions

* `Representation.baseChangeFreeEquiv`: `L ⊗[A] A[G]^(X) ≃ L[G]^(X)`, with its values on pure
  tensors in `Representation.baseChangeFreeEquiv_tmul_single_single` and those of its inverse in
  `Representation.baseChangeFreeEquiv_symm_single_single`.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {A G : Type*} [CommSemiring A] [Monoid G] (L : Type*) [CommSemiring L] [Algebra A L]

/-- **The scalar extension of a free representation is free**: `L ⊗[A] A[G]^(X) ≃ L[G]^(X)`. Both
sides have a basis indexed by pairs of an element of `X` and an element of `G`, on which `G` acts by
left multiplication. -/
noncomputable def baseChangeFreeEquiv (X : Type*) :
    (baseChange L (free A G X)).Equiv (free L G X) :=
  .mk (((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L).equiv
      (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) (.refl _))
    fun g ↦ ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L).ext fun i ↦ by
      -- On each side `g` sends the basis vector at `⟨x, a⟩` to the one at `⟨x, g * a⟩`.
      have hA : baseChange L (free A G X) g
          ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L i) =
            (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L ⟨i.1, g * i.2⟩ := by
        simp [baseChange_apply]
      have hL : free L G X g ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) i) =
          (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) ⟨i.1, g * i.2⟩ := by
        simp
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [hA, Module.Basis.equiv_apply, Module.Basis.equiv_apply, _root_.Equiv.refl_apply,
        _root_.Equiv.refl_apply, hL]

/-- The equivalence `L ⊗[A] A[G]^(X) ≃ L[G]^(X)` on the pure tensors that span its source. -/
@[simp]
theorem baseChangeFreeEquiv_tmul_single_single {X : Type*} (a : L) (x : X) (g : G) (r : A) :
    baseChangeFreeEquiv L X (a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r)) =
      Finsupp.single x (MonoidAlgebra.single g (r • a)) := by
  let b := (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L
  let c := Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L
  have hb : a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r) = (r • a) • b ⟨x, g⟩ := by
    simp [b, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  -- The underlying linear equivalence of `baseChangeFreeEquiv` is the one between the two bases.
  have he (y : L ⊗[A] (X →₀ A[G])) : baseChangeFreeEquiv L X y = b.equiv c (.refl _) y := rfl
  rw [he]
  calc b.equiv c (.refl _) (a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r))
    _ = (r • a) • c ⟨x, g⟩ := by rw [hb, map_smul, b.equiv_apply, _root_.Equiv.refl_apply]
    _ = _ := by simp [c]

/-- The inverse of `L ⊗[A] A[G]^(X) ≃ L[G]^(X)` moves the coefficient of a basis vector to the
first factor. -/
@[simp]
theorem baseChangeFreeEquiv_symm_single_single {X : Type*} (a : L) (x : X) (g : G) :
    (baseChangeFreeEquiv (A := A) L X).symm (Finsupp.single x (MonoidAlgebra.single g a)) =
      a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g 1) :=
  (baseChangeFreeEquiv L X).toLinearEquiv.symm_apply_eq.mpr <| by
    simp

end Representation
