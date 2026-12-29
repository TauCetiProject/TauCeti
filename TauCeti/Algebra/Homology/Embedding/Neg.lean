/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Tactic.Abel

/-!
# Negation of the indices of a complex shape

For an additive commutative group `α` with a chosen `1`, negation of the indices is an embedding
of the chain shape `ComplexShape.down α` into the cochain shape `ComplexShape.up α`
(`ComplexShape.embeddingDownUpNeg`): `j + 1 = i` exactly when `-i + 1 = -j`. It reflects the
relations and is surjective, so restricting a cochain complex `K` along it gives the chain
complex with `K⁻ⁿ` in degree `n`, with the same homology in the corresponding degrees
(`HomologicalComplex.restrictionHomologyIsoOfSurjective`). Its opposite embeds
`(ComplexShape.down α).symm`, which is `ComplexShape.up α`, into `(ComplexShape.up α).symm`,
which is `ComplexShape.down α`.

More generally, reflection of the indices in any `n`, `i ↦ n - i`, is such a relation-reflecting
and surjective embedding (`ComplexShape.embeddingDownUpSub`,
`ComplexShape.embeddingDownUpSub_f_surjective`), along which a cochain complex restricts to the
chain complex with `Kⁿ⁻ⁱ` in degree `i`. Its case `α = ℤ` gives the inverse of the regrading of
`ℤ`-indexed chain complexes, `ChainComplex.regradeEquivalence`.

Mathlib's `ComplexShape.embeddingUpIntDownInt` is the case `α = ℤ` of the opposite embedding.
The general index group covers cyclic gradings such as `ZMod 8`.
-/

public section

namespace ComplexShape

variable (α : Type*) [AddCommGroup α] [One α]

/-- Negation of the indices, as an embedding of `ComplexShape.down α` into `ComplexShape.up α`:
`j + 1 = i` exactly when `-i + 1 = -j`. Its body is exposed, and reducible when checking implicit
arguments, so that the restriction of a cochain complex `K` along it has `K⁻ⁿ` in degree `n`
definitionally, also for rewriting. -/
@[expose, simps, implicit_reducible]
def embeddingDownUpNeg : (down α).Embedding (up α) where
  f i := -i
  injective_f _ _ h := neg_injective h
  rel {i j} h := by
    simp only [down_Rel, up_Rel] at h ⊢
    rw [← h]
    abel

instance : (embeddingDownUpNeg α).IsRelIff where
  rel' i j h := by
    simp only [down_Rel, up_Rel, embeddingDownUpNeg_f] at h ⊢
    rw [← neg_neg i, ← neg_neg j, ← h]
    abel

lemma embeddingDownUpNeg_f_surjective : Function.Surjective (embeddingDownUpNeg α).f :=
  fun i ↦ ⟨-i, neg_neg i⟩

/-- Reflection of the indices in `n`, as an embedding of `ComplexShape.down α` into
`ComplexShape.up α`: `j + 1 = i` exactly when `(n - i) + 1 = n - j`. Its body is exposed, and
reducible when checking implicit arguments, so that the restriction of a cochain complex `K` along
it has `Kⁿ⁻ⁱ` in degree `i` definitionally. -/
@[expose, simps, implicit_reducible]
def embeddingDownUpSub (n : α) : (down α).Embedding (up α) where
  f i := n - i
  injective_f _ _ h := sub_right_injective h
  rel {i j} h := by
    simp only [down_Rel, up_Rel] at h ⊢
    rw [← h]
    abel

instance (n : α) : (embeddingDownUpSub α n).IsRelIff where
  rel' i j h := by
    simp only [down_Rel, up_Rel, embeddingDownUpSub_f] at h ⊢
    rw [← sub_sub_cancel n i, ← sub_sub_cancel n j, ← h]
    abel

lemma embeddingDownUpSub_f_surjective (n : α) : Function.Surjective (embeddingDownUpSub α n).f :=
  fun i ↦ ⟨n - i, sub_sub_cancel n i⟩

end ComplexShape
