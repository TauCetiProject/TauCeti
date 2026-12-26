/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Along
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

/-!
# Extension of scalars of a representation along a ring homomorphism

For a ring homomorphism `φ : A →+* B` and a representation `ρ` of `G` on an `A`-module `V`, the
representation `ρ.baseChangeAlong φ` of `G` on `B ⊗[A, φ] V` is `Representation.baseChange` for the
`A`-algebra structure on `B` given by `φ`. Unlike `Representation.baseChange` it applies to
endomorphisms of `A`. For the Frobenius of a field `k` of characteristic `p` it is the
Frobenius twist `ρ^(p)`, with character `g ↦ χ(g) ^ p`.

An additive map which is semilinear along `φ` and commutes with `G` commutes with the action of the
group algebras along `A[G] → B[G]`. Applied to the primitive central idempotent `e_ρ` of a
representation `ρ` over a field, this says that such a map `f` satisfies `f ∘ e_ρ = e_ρ' ∘ f`, where
`ρ'` is the extension of scalars of `ρ` along `φ`.

## Main definitions

* `Representation.baseChangeAlong φ ρ`: the extension of scalars of `ρ` along `φ`.

## Main results

* `Representation.character_baseChangeAlong`: its character is `φ ∘ χ`.
* `Representation.map_asAlgebraHom_apply`: equivariant semilinear maps are compatible with the
  action of the group algebras.
* `Representation.mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong`: `φ` maps the primitive
  central idempotent of `ρ` to that of `ρ.baseChangeAlong φ`.
* `Representation.map_asAlgebraHom_primitiveCentralIdempotent`: `f ∘ e_ρ = e_ρ' ∘ f`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (p-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.3.1).
-/

public section

open TauCeti TauCeti.Representation

namespace Representation

section Semiring

variable {A B G V W : Type*} [CommSemiring A] [CommSemiring B] [Monoid G] [AddCommMonoid V]
  [Module A V] [AddCommMonoid W] [Module B W] (φ : A →+* B)

/-- The **extension of scalars** of a representation `ρ` along a ring homomorphism `φ : A →+* B`:
the representation on `B ⊗[A, φ] V` with `g` acting by `b ⊗ v ↦ b ⊗ ρ g v`. -/
def baseChangeAlong (ρ : Representation A G V) : Representation B G (TensorAlong φ V) where
  toFun g := TensorAlong.map φ (ρ g)
  map_one' := by rw [map_one]; exact TensorAlong.map_id
  map_mul' g h := by rw [map_mul]; exact TensorAlong.map_comp (ρ h) (ρ g)

/-- Each group element acts on the extension of scalars by the extension of its action. -/
theorem baseChangeAlong_apply (ρ : Representation A G V) (g : G) :
    ρ.baseChangeAlong φ g = TensorAlong.map φ (ρ g) :=
  (rfl)

@[simp]
theorem baseChangeAlong_apply_tmul (ρ : Representation A G V) (g : G) (b : B) (v : V) :
    ρ.baseChangeAlong φ g (TensorAlong.tmul b v) = TensorAlong.tmul b (ρ g v) := by
  rw [baseChangeAlong_apply, TensorAlong.map_tmul]

variable {φ}

/-- **Equivariant semilinear maps are compatible with the monoid algebras.** If `f` is semilinear
along `φ` and commutes with `G`, then `f (a • v) = φ(a) • f v` for `a` in the monoid algebra of `G`,
where `φ` acts on coefficients. -/
theorem map_asAlgebraHom_apply {σ : Representation A G V} {τ : Representation B G W}
    (f : V →ₛₗ[φ] W) (hf : ∀ g v, f (σ g v) = τ g (f v)) (a : MonoidAlgebra A G) (v : V) :
    f (σ.asAlgebraHom a v) = τ.asAlgebraHom (MonoidAlgebra.mapRingHom G φ a) (f v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r => simp [asAlgebraHom_single, hf]

end Semiring

/-- The character of the extension of scalars along a homomorphism of fields `φ` is the character
followed by `φ`. -/
@[simp]
theorem character_baseChangeAlong {k K G V : Type*} [Field k] [Field K] [Monoid G]
    [AddCommGroup V] [Module k V] (φ : k →+* K) (ρ : Representation k G V) (g : G) :
    (ρ.baseChangeAlong φ).character g = φ (ρ.character g) := by
  let := φ.toAlgebra
  have h := ρ.character_baseChange (L := K) g
  rw [character, baseChange_apply] at h
  rw [character, baseChangeAlong_apply, TensorAlong.map_def]
  -- `TensorAlong φ V` is by definition `K ⊗[k] V` for the algebra structure `φ.toAlgebra`.
  exact h

section Field

variable {k K G V : Type*} [Field k] [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  (φ : k →+* K) (ρ : Representation k G V)

/-- A homomorphism of fields `φ` maps the primitive central idempotent of `ρ` to that of the
extension of scalars of `ρ` along `φ`. -/
theorem mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong :
    MonoidAlgebra.mapRingHom G φ (primitiveCentralIdempotent ρ) =
      primitiveCentralIdempotent (ρ.baseChangeAlong φ) := by
  ext g
  simp

variable {φ}

/-- **Semilinear maps and primitive central idempotents.** If `f` is semilinear along `φ` and
commutes with `G`, then `f ∘ e_ρ = e_ρ' ∘ f`, where `ρ'` is the extension of scalars of `ρ` along
`φ`. For the Frobenius of `k` this is Katz's formula (3.3.1). -/
theorem map_asAlgebraHom_primitiveCentralIdempotent {M N : Type*} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module K N] {σ : Representation k G M} {τ : Representation K G N}
    (f : M →ₛₗ[φ] N) (hf : ∀ g m, f (σ g m) = τ g (f m)) (m : M) :
    f (σ.asAlgebraHom (primitiveCentralIdempotent ρ) m) =
      τ.asAlgebraHom (primitiveCentralIdempotent (ρ.baseChangeAlong φ)) (f m) := by
  rw [map_asAlgebraHom_apply f hf, mapRingHom_primitiveCentralIdempotent_eq_baseChangeAlong]

end Field

end Representation
