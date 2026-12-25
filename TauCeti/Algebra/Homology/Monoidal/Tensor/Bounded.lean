/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Basic

/-!
# Total tensor products of bounded complexes

If `K` and `L` are cochain complexes concentrated in degrees `[a, b]` and `[c, d]`, then their total
tensor product is concentrated in degrees `[a + c, b + d]`: a homogeneous summand `Kᵖ ⊗ L^q` of
degree `p + q` outside this interval has `p` outside `[a, b]` or `q` outside `[c, d]`.

## Main results

* `CochainComplex.isZero_tensorObj_X`: the vanishing of `(K ⊗ L)ⁿ` for `n` outside
  `[a + c, b + d]`.
-/

public section

open CategoryTheory Limits HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The total tensor product of complexes concentrated in degrees `[a, b]` and `[c, d]` vanishes
outside the degrees `[a + c, b + d]`. -/
lemma CochainComplex.isZero_tensorObj_X (K L : CochainComplex C ℤ) {a b c d : ℤ}
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyGE c] [L.IsStrictlyLE d] [HasTensor K L]
    {n : ℤ} (hn : n < a + c ∨ b + d < n) : IsZero ((tensorObj K L).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine mapBifunctor.hom_ext fun p q h ↦ IsZero.eq_of_src ?_ _ _
  have h : p + q = n := h
  obtain hp | hp | hq | hq : p < a ∨ b < p ∨ q < c ∨ d < q := by lia
  · exact (MonoidalCategory.tensorRight _).map_isZero (K.isZero_of_isStrictlyGE a p hp)
  · exact (MonoidalCategory.tensorRight _).map_isZero (K.isZero_of_isStrictlyLE b p hp)
  · exact (MonoidalCategory.tensorLeft _).map_isZero (L.isZero_of_isStrictlyGE c q hq)
  · exact (MonoidalCategory.tensorLeft _).map_isZero (L.isZero_of_isStrictlyLE d q hq)
