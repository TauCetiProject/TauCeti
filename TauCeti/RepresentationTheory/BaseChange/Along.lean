/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Along
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Extension of scalars of a representation along a ring homomorphism

For a ring homomorphism `φ : A →+* B` and a representation `ρ` of `G` on an `A`-module `V`, the
representation `ρ.baseChangeAlong φ` of `G` on `B ⊗[A, φ] V` is `Representation.baseChange` for the
`A`-algebra structure on `B` given by `φ`. Keeping `φ.toAlgebra` local and working over
`TauCeti.TensorAlong` avoids conflicting algebra and module instances for nonidentity
endomorphisms such as the Frobenius of a field `k` of characteristic `p`, where
`ρ.baseChangeAlong (frobenius k p)` is the Frobenius twist `ρ^(p)` with character `g ↦ χ(g) ^ p`.

## Main definitions

* `Representation.baseChangeAlong`: the extension of scalars of `ρ` along `φ : A →+* B`.
* `Representation.baseChangeEquivBaseChangeAlongAlgebraMap`: for the structure homomorphism of an
  algebra this is `Representation.baseChange`.
* `Representation.Equiv.baseChangeAlong`: extension of scalars along `φ` transports an equivalence
  of representations.
* `Representation.baseChangeAlongCompEquiv`: extension of scalars along `φ` and then along `ψ` is
  extension of scalars along `ψ ∘ φ`.

## Main results

* `Representation.baseChangeAlong_def`: `ρ.baseChangeAlong φ` agrees with `ρ.baseChange B` under
  `φ.toAlgebra`.
* `Representation.baseChangeAlong_apply`, `Representation.baseChangeAlong_apply_tmul`: action of
  `g : G` on `ρ.baseChangeAlong φ`.
* `Representation.character_baseChangeAlong`: the character of `ρ.baseChangeAlong φ` is `φ ∘ χ`.
-/

public section

open TauCeti
open scoped TensorProduct

namespace Representation

section Semiring

variable {A B G V : Type*} [CommSemiring A] [CommSemiring B] [Monoid G] [AddCommMonoid V]
  [Module A V] (φ : A →+* B)

/-- The **extension of scalars** of a representation `ρ` along a ring homomorphism `φ : A →+* B`:
the representation on `B ⊗[A, φ] V` with `g` acting by `b ⊗ v ↦ b ⊗ ρ g v`. -/
def baseChangeAlong (ρ : Representation A G V) : Representation B G (TensorAlong φ V) :=
  letI := φ.toAlgebra
  ρ.baseChange B

/-- Unfolding of `Representation.baseChangeAlong` as `Representation.baseChange` under
`φ.toAlgebra`. -/
theorem baseChangeAlong_def (ρ : Representation A G V) :
    ρ.baseChangeAlong φ = (letI := φ.toAlgebra; ρ.baseChange B) :=
  (rfl)

/-- Each group element acts on the extension of scalars by the extension of its action. -/
theorem baseChangeAlong_apply (ρ : Representation A G V) (g : G) :
    ρ.baseChangeAlong φ g = TensorAlong.map φ (ρ g) := by
  let := φ.toAlgebra
  rw [baseChangeAlong, Representation.baseChange_apply, TensorAlong.map_def]

@[simp]
theorem baseChangeAlong_apply_tmul (ρ : Representation A G V) (g : G) (b : B) (v : V) :
    ρ.baseChangeAlong φ g (TensorAlong.tmul b v) = TensorAlong.tmul b (ρ g v) := by
  rw [baseChangeAlong_apply, TensorAlong.map_tmul]

/-- **Extension of scalars along the structure homomorphism of an algebra** is
`Representation.baseChange`, by the identity on pure tensors. -/
def baseChangeEquivBaseChangeAlongAlgebraMap [Algebra A B] (ρ : Representation A G V) :
    (ρ.baseChange B).Equiv (ρ.baseChangeAlong (algebraMap A B)) :=
  .mk (TensorAlong.algebraMapEquiv A B V) fun g ↦ LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The comparison with `Representation.baseChange` is the identity on pure tensors. -/
@[simp]
theorem baseChangeEquivBaseChangeAlongAlgebraMap_tmul [Algebra A B] (ρ : Representation A G V)
    (b : B) (v : V) : ρ.baseChangeEquivBaseChangeAlongAlgebraMap (b ⊗ₜ[A] v) =
      (TensorAlong.tmul b v : TensorAlong _ V) :=
  TensorAlong.algebraMapEquiv_tmul b v

/-- The inverse of the comparison with `Representation.baseChange` is the identity on pure
tensors. -/
@[simp]
theorem baseChangeEquivBaseChangeAlongAlgebraMap_symm_tmul [Algebra A B]
    (ρ : Representation A G V) (b : B) (v : V) :
    ρ.baseChangeEquivBaseChangeAlongAlgebraMap.symm (TensorAlong.tmul b v : TensorAlong _ V) =
      b ⊗ₜ[A] v :=
  TensorAlong.algebraMapEquiv_symm_tmul b v

section Equiv

variable {W : Type*} [AddCommMonoid W] [Module A W] {ρ : Representation A G V}
  {σ : Representation A G W}

/-- **Extension of scalars along a ring homomorphism transports an equivalence of
representations**, by `Representation.Equiv.baseChange`. -/
def Equiv.baseChangeAlong (e : ρ.Equiv σ) :
    (ρ.baseChangeAlong φ).Equiv (σ.baseChangeAlong φ) :=
  letI := φ.toAlgebra
  e.baseChange B

/-- The extension of an equivalence acts on the second factor of a pure tensor. -/
@[simp]
theorem Equiv.baseChangeAlong_tmul (e : ρ.Equiv σ) (b : B) (v : V) :
    e.baseChangeAlong φ (TensorAlong.tmul b v) = TensorAlong.tmul b (e v) := by
  let := φ.toAlgebra
  rw [TensorAlong.tmul_def, TensorAlong.tmul_def]
  exact e.baseChange_tmul B b v

/-- The inverse of the extension of an equivalence acts by the inverse on the second factor of a
pure tensor. -/
@[simp]
theorem Equiv.baseChangeAlong_symm_tmul (e : ρ.Equiv σ) (b : B) (w : W) :
    (e.baseChangeAlong φ).symm (TensorAlong.tmul b w) = TensorAlong.tmul b (e.symm w) := by
  let := φ.toAlgebra
  rw [TensorAlong.tmul_def, TensorAlong.tmul_def]
  exact e.baseChange_symm_tmul B b w

end Equiv

section Comp

variable {C : Type*} [CommSemiring C] (ψ : B →+* C) (ρ : Representation A G V)

/-- **Extension of scalars in stages**: extending along `φ : A →+* B` and then along `ψ : B →+* C`
is extending along `ψ ∘ φ`, by `Representation.baseChangeTowerEquiv`. -/
def baseChangeAlongCompEquiv :
    ((ρ.baseChangeAlong φ).baseChangeAlong ψ).Equiv (ρ.baseChangeAlong (ψ.comp φ)) :=
  letI := φ.toAlgebra
  letI := ψ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower A B C := .of_algebraMap_eq fun _ ↦ rfl
  ρ.baseChangeTowerEquiv (A := B) (B := C)

/-- The comparison `C ⊗ (B ⊗ V) ≃ C ⊗ V` moves the scalar `b` into the first factor. -/
@[simp]
theorem baseChangeAlongCompEquiv_tmul (c : C) (b : B) (v : V) :
    ρ.baseChangeAlongCompEquiv φ ψ (TensorAlong.tmul c (TensorAlong.tmul b v)) =
      TensorAlong.tmul (ψ b * c) v := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq fun _ ↦ rfl
  rw [TensorAlong.tmul_def, TensorAlong.tmul_def, TensorAlong.tmul_def]
  exact ρ.baseChangeTowerEquiv_tmul c b v

/-- The inverse of the comparison `C ⊗ (B ⊗ V) ≃ C ⊗ V` sends `c ⊗ v` to `c ⊗ (1 ⊗ v)`. -/
@[simp]
theorem baseChangeAlongCompEquiv_symm_tmul (c : C) (v : V) :
    (ρ.baseChangeAlongCompEquiv φ ψ).symm (TensorAlong.tmul c v) =
      TensorAlong.tmul c (TensorAlong.tmul 1 v) := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq fun _ ↦ rfl
  rw [TensorAlong.tmul_def, TensorAlong.tmul_def, TensorAlong.tmul_def]
  exact ρ.baseChangeTowerEquiv_symm_tmul c v

end Comp

end Semiring

/-- The character of the extension of scalars along a homomorphism of fields `φ` is the character
followed by `φ`. -/
@[simp]
theorem character_baseChangeAlong {k K G V : Type*} [Field k] [Field K] [Monoid G]
    [AddCommGroup V] [Module k V] (φ : k →+* K) (ρ : Representation k G V) (g : G) :
    (ρ.baseChangeAlong φ).character g = φ (ρ.character g) := by
  let := φ.toAlgebra
  exact ρ.character_baseChange (L := K) g

end Representation
