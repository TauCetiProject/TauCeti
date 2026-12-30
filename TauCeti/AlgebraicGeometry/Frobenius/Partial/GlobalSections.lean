/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Sections.TensorProduct
import TauCeti.AlgebraicGeometry.Frobenius.Affine

/-!
# The partial Frobenius on global functions on `Spec R × X`

Let `X` be a scheme over a finite field `k` with `q` elements and `R` a `k`-algebra. Under the
homomorphism `R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)` of
`AlgebraicGeometry.Scheme.tensorGlobalSections`, an isomorphism for affine `X`, the partial
Frobenius `Frob × id_X` of `Spec R × X` corresponds to the endomorphism `c ⊗ s ↦ c ^ q ⊗ s` of
`R ⊗[k] Γ(X, 𝒪_X)`.

## Main declarations

* `AlgebraicGeometry.Scheme.partialFrobenius_appTop_tensorGlobalSections`: the compatibility of
  `tensorGlobalSections` with the partial Frobenius.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [Algebra k Γ(X, ⊤)] (hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  (R : Type u) [CommRing R] [Algebra k R]
  {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ} (ha : Nat.card k = p ^ a)

/-- On `R ⊗[k] Γ(X, 𝒪_X)` the partial Frobenius `Frob × id_X` of `Spec R × X` is
`c ⊗ s ↦ c ^ q ⊗ s`, for `q` the number of elements of `k`. -/
theorem partialFrobenius_appTop_tensorGlobalSections (x : R ⊗[k] Γ(X, ⊤)) :
    (partialFrobenius (IsPullback.of_hasPullback (Over.mk (Spec.algebraMap k R)).hom f).flip
        ha).appTop (tensorGlobalSections hf R x) =
      tensorGlobalSections hf R
        (Algebra.TensorProduct.rTensor _ (FiniteField.frobeniusAlgHom k R) x) := by
  rw [partialFrobenius_eq_baseChangeMap, qPowerFrobeniusOver_eq_specOverMap,
    baseChangeMap_appTop_tensorGlobalSections]

end AlgebraicGeometry.Scheme
