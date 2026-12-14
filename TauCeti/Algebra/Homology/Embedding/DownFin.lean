/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Boundary

/-!
# Chain complexes concentrated in degrees `0, …, n`

`ComplexShape.downFin n` is the complex shape on `Fin (n + 1)` whose differentials go from
`j + 1` to `j`, and `ComplexShape.embeddingDownFin n` embeds it in `ComplexShape.down ℕ` by
`Fin.val`. The image `{0, …, n}` is stable under the differential, so the embedding satisfies
`ComplexShape.Embedding.IsTruncGE`, and its only lower boundary degree is `n`
(`ComplexShape.boundaryGE_embeddingDownFin_iff`). Consequently, Mathlib's canonical truncation
`K.truncGE (ComplexShape.embeddingDownFin n)` of a chain complex `K` indexed by `ℕ` keeps `K.X i`
for `i < n`, replaces `K.X n` by the opcycles `K.opcycles n`, vanishes in degrees `> n`, and the
projection `K.πTruncGE (ComplexShape.embeddingDownFin n)` is a quasi-isomorphism in degrees
`≤ n`. Truncating a resolution in this way produces a resolution of length at most `n`.
-/

public section

namespace ComplexShape

/-- The complex shape on `Fin (n + 1)` of chain complexes concentrated in degrees `0, …, n`: the
differentials go from `j + 1` to `j`. -/
@[expose, simps]
def downFin (n : ℕ) : ComplexShape (Fin (n + 1)) where
  Rel i j := (j : ℕ) + 1 = i
  next_eq hij hij' := Fin.ext (by omega)
  prev_eq hij hij' := Fin.ext (by omega)

/-- The embedding of the degrees `0, …, n` in the chain complex shape `ComplexShape.down ℕ`. -/
@[expose, simps!]
def embeddingDownFin (n : ℕ) : (downFin n).Embedding (down ℕ) :=
  Embedding.mk' _ _ Fin.val (fun _ _ ↦ Fin.ext) fun _ _ ↦ by simp

instance (n : ℕ) : (embeddingDownFin n).IsRelIff := .mk' ..

instance (n : ℕ) : (embeddingDownFin n).IsTruncGE where
  mem_next {j k} h := ⟨⟨k, by simp at h; omega⟩, rfl⟩

/-- The only lower boundary degree of the embedding of `0, …, n` in `ComplexShape.down ℕ` is
the top degree `n`. -/
lemma boundaryGE_embeddingDownFin_iff (n : ℕ) (j : Fin (n + 1)) :
    (embeddingDownFin n).BoundaryGE j ↔ j = Fin.last n := by
  constructor
  · intro h
    by_contra hj
    have := Fin.val_lt_last hj
    exact h.2 ⟨(j : ℕ) + 1, by omega⟩ (by simp)
  · rintro rfl
    refine Embedding.boundaryGE _ (i' := n + 1) (by simp) fun i hi ↦ ?_
    have := i.isLt
    simp only [embeddingDownFin_f] at hi
    omega

end ComplexShape
