/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv

/-!
# Actions on algebra maps by postcomposition and precomposition

For algebras `L` and `M` over a commutative semiring `K`, the group `M ≃ₐ[K] M` acts on the set
of algebra maps `L →ₐ[K] M` by postcomposition, `σ • φ = σ ∘ φ`.

Only semiring structure is involved, so the action is defined here rather than alongside the
field-theoretic facts about it. The orbits and the kernel of this action are what turn a set of
embeddings into a group-theoretic object; those statements need fields and live in
`TauCeti/FieldTheory/Normal/Embeddings.lean`.

Dually, a monoid `G` acting on `L` by `K`-algebra endomorphisms (by automorphisms when `G` is a
group) acts on `L →ₐ[K] M` on the right by precomposition, `φ • g = φ ∘ (g • ·)`; as a left
action this is an action of the opposite monoid `Gᵐᵒᵖ`. For `M = K` this is the right action of
`G` on the `K`-points of `L`: for a finite-dimensional commutative algebra `L` over a field `K`
with an action of a Galois group `G`, the finite set `L →ₐ[K] K` is a right `G`-set, and the
stabilizer `G_ψ` of a point `ψ` is the subgroup of `G` that acts on the fibre `K ⊗_{L,ψ} V` of an
`L`-module `V` with a compatible semilinear `G`-action.

## Main results

* `AlgEquiv.smul_algHom_def`: the action is postcomposition, `σ • φ = σ.toAlgHom.comp φ`.
* `AlgEquiv.smul_algHom_apply`: it evaluates as `σ` after `φ`.
* `AlgEquiv.smul_algHom_eq_self_iff`: an equivalence fixes an algebra map exactly when it fixes
  its values.
* `AlgHom.mulActionMulOpposite`: the right action of `G` on `L →ₐ[K] M` by precomposition.
* `AlgHom.op_smul_def`: the right action is precomposition, `op g • φ = φ.comp (g • ·)`.
* `AlgHom.op_smul_apply`: it evaluates as `φ` after `g`.
* `AlgHom.op_smul_eq_self_iff`: `g` fixes `φ` exactly when `φ (g • x) = φ x` for every `x`.
-/

public section

namespace AlgEquiv

variable {K L M : Type*} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M]

/-- Postcomposition makes `L →ₐ[K] M` an `M ≃ₐ[K] M`-set: `σ • φ = σ ∘ φ`. -/
instance mulActionAlgHom : MulAction (M ≃ₐ[K] M) (L →ₐ[K] M) where
  smul σ φ := σ.toAlgHom.comp φ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is postcomposition. -/
theorem smul_algHom_def (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M) : σ • φ = σ.toAlgHom.comp φ :=
  rfl

/-- **The action is evaluation of `σ` after `φ`.** -/
@[simp]
theorem smul_algHom_apply (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M) (x : L) : (σ • φ) x = σ (φ x) :=
  rfl

/-- Changing the source of an algebra map commutes with postcomposition. -/
theorem arrowCongr_refl_smul {L' : Type*} [Semiring L'] [Algebra K L'] (e : L ≃ₐ[K] L')
    (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M) :
    e.arrowCongr AlgEquiv.refl (σ • φ) = σ • e.arrowCongr AlgEquiv.refl φ := by
  ext
  simp

/-- **An algebra equivalence fixes an algebra map exactly when it fixes its values.** -/
theorem smul_algHom_eq_self_iff {σ : M ≃ₐ[K] M} {φ : L →ₐ[K] M} :
    σ • φ = φ ↔ ∀ x, σ (φ x) = φ x := by
  simp only [AlgHom.ext_iff, smul_algHom_apply]

end AlgEquiv

namespace AlgHom

variable {K L M G : Type*} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- Precomposition with the action of a monoid `G` on `L` by `K`-algebra endomorphisms is a right
action of `G` on `L →ₐ[K] M`, that is, an action of `Gᵐᵒᵖ`: `op g • φ = φ ∘ (g • ·)`. -/
instance mulActionMulOpposite : MulAction Gᵐᵒᵖ (L →ₐ[K] M) where
  smul g φ := φ.comp (MulSemiringAction.toAlgHom K L g.unop)
  one_smul φ := AlgHom.ext fun x ↦ congrArg φ (one_smul G x)
  mul_smul g h φ := AlgHom.ext fun x ↦ congrArg φ (mul_smul h.unop g.unop x)

/-- The right action is precomposition with the action of `g`. -/
theorem op_smul_def (g : G) (φ : L →ₐ[K] M) :
    MulOpposite.op g • φ = φ.comp (MulSemiringAction.toAlgHom K L g) :=
  rfl

/-- **The right action is evaluation of `φ` after `g`.** -/
@[simp]
theorem op_smul_apply (g : G) (φ : L →ₐ[K] M) (x : L) : (MulOpposite.op g • φ) x = φ (g • x) :=
  (rfl)

/-- An element of `G` fixes an algebra map `φ` under precomposition exactly when `φ` is invariant
under it. -/
theorem op_smul_eq_self_iff {g : G} {φ : L →ₐ[K] M} :
    MulOpposite.op g • φ = φ ↔ ∀ x, φ (g • x) = φ x := by
  simp only [AlgHom.ext_iff, op_smul_apply]

end AlgHom

end
