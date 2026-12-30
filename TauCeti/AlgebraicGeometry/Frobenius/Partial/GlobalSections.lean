/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Sections.TensorProduct
public import TauCeti.RingTheory.Etale.PartialFrobenius.FixedFrame
import TauCeti.AlgebraicGeometry.Frobenius.Affine

/-!
# The partial Frobenius on global functions on `Spec R × X`

Let `X` be a scheme over a finite field `k` with `q` elements and `R` a `k`-algebra. Under the
homomorphism `R ⊗[k] Γ(X, 𝒪_X) → Γ(Spec R × X, 𝒪)` of
`TauCeti.AlgebraicGeometry.tensorGlobalSections`, an isomorphism for affine `X`, the partial
Frobenius `Frob × id_X` of `Spec R × X` corresponds to the endomorphism `c ⊗ s ↦ c ^ q ⊗ s` of
`R ⊗[k] Γ(X, 𝒪_X)`.

## Main declarations

* `AlgebraicGeometry.Scheme.partialFrobeniusAppTop`: the action of the partial Frobenius
  `Frob_S × id_X` on `Γ(S × X, 𝒪)`, for a `k`-scheme `S`;
* `AlgebraicGeometry.Scheme.partialFrobeniusAppTop_tensorGlobalSections`: the compatibility of
  `tensorGlobalSections` with the partial Frobenius;
* `TauCeti.AlgebraicGeometry.frobeniusMul_eq_self_iff_inv_mul_eq`: the matrices `h` with
  `A * φ(h) = h` over `R' ⊗[k] Γ(X, 𝒪_X)`, in terms of functions on `Spec R' × X`.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ}

/-- The endomorphism `φ` of `Γ(S × X, 𝒪)` given by pullback along the partial Frobenius
`Frob_S × id_X`. -/
noncomputable abbrev partialFrobeniusAppTop (f : X ⟶ Spec (.of k)) (S : Over (Spec (.of k)))
    (ha : Nat.card k = p ^ a) : Γ(pullback S.hom f, ⊤) →+* Γ(pullback S.hom f, ⊤) :=
  (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha).appTop.hom

variable [Fintype k] {f : X ⟶ Spec (.of k)} [Algebra k Γ(X, ⊤)]
  (hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  (R : Type u) [CommRing R] [Algebra k R] (ha : Nat.card k = p ^ a)

/-- On `R ⊗[k] Γ(X, 𝒪_X)` the partial Frobenius `Frob × id_X` of `Spec R × X` is
`c ⊗ s ↦ c ^ q ⊗ s`, for `q` the number of elements of `k`. -/
theorem partialFrobeniusAppTop_tensorGlobalSections (x : R ⊗[k] Γ(X, ⊤)) :
    partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R)) ha (tensorGlobalSections hf R x) =
      tensorGlobalSections hf R
        (Algebra.TensorProduct.rTensor _ (FiniteField.frobeniusAlgHom k R) x) := by
  rw [partialFrobeniusAppTop, partialFrobenius_eq_baseChangeMap, qPowerFrobeniusOver_eq_specOverMap,
    baseChangeMap_appTop_tensorGlobalSections]

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme Matrix
open Matrix.GeneralLinearGroup (mapEquiv)

variable {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}} [IsAffine X] {p : ℕ} [Fact p.Prime]
  [CharP k p] {a : ℕ} {f : X ⟶ Spec (.of k)} [Algebra k Γ(X, ⊤)]
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Algebra R R']
  [IsScalarTower k R R'] {ι : Type*} [Fintype ι] [DecidableEq ι] {ha : Nat.card k = p ^ a}

/-- Let `X` be affine, let `A` and `h` be invertible matrices over `R ⊗[k] Γ(X, 𝒪_X)` and
`R' ⊗[k] Γ(X, 𝒪_X)`, and let `A'` and `h'` be the corresponding matrices of functions on
`Spec R × X` and `Spec R' × X`. Then `A * φ(h) = h` if and only if `h'⁻¹ * A' = φ(h'⁻¹)` over
`Spec R' × X`. -/
theorem frobeniusMul_eq_self_iff_inv_mul_eq
    (hf : algebraMap k Γ(X, ⊤) = ((ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
    (A : GL ι (R ⊗[k] Γ(X, ⊤))) (h : GL ι (R' ⊗[k] Γ(X, ⊤))) :
    TauCeti.PartialFrobenius.frobeniusMul A.val h.val = h.val ↔
      (mapEquiv _ (tensorGlobalSectionsEquiv hf R') h)⁻¹ *
          (mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
            (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R R'))).appTop.hom =
        (mapEquiv _ (tensorGlobalSectionsEquiv hf R') h)⁻¹.map
          (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha) := by
  have hinj := Matrix.map_injective (m := ι) (n := ι)
    (tensorGlobalSections_bijective hf R').injective
  have h₀ (Q : Type u) [CommRing Q] [Algebra k Q] (M : GL ι (Q ⊗[k] Γ(X, ⊤))) :
      M.val.map (tensorGlobalSections hf Q) =
        (mapEquiv _ (tensorGlobalSectionsEquiv hf Q) M).val := by
    ext i j
    -- `mapEquiv` acts on entries, by definition.
    exact (tensorGlobalSectionsEquiv_apply hf Q (M.val i j)).symm
  have h₁ : (A.val.map (Algebra.TensorProduct.rTensor Γ(X, ⊤)
      (IsScalarTower.toAlgHom k R R'))).map (tensorGlobalSections hf R') =
        ((mapEquiv _ (tensorGlobalSectionsEquiv hf R) A).map
          (baseChangeMap f (specOverMap (IsScalarTower.toAlgHom k R R'))).appTop.hom).val := by
    ext i j
    rw [GeneralLinearGroup.map_apply, ← h₀, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    exact (baseChangeMap_appTop_tensorGlobalSections hf _ _).symm
  have h₂ : (h.val.map (Algebra.TensorProduct.rTensor Γ(X, ⊤)
      (FiniteField.frobeniusAlgHom k R'))).map (tensorGlobalSections hf R') =
        ((mapEquiv _ (tensorGlobalSectionsEquiv hf R') h).map
          (partialFrobeniusAppTop f (Over.mk (Spec.algebraMap k R')) ha)).val := by
    ext i j
    rw [GeneralLinearGroup.map_apply, ← h₀, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    exact (partialFrobeniusAppTop_tensorGlobalSections hf R' ha _).symm
  rw [← hinj.eq_iff, TauCeti.PartialFrobenius.frobeniusMul_def, Matrix.map_mul, h₁, h₂, h₀,
    ← Units.val_mul, ← Units.ext_iff, map_inv, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]

end TauCeti.AlgebraicGeometry
