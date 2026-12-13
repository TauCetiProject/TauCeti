/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Sets of pairwise orthogonal vectors

For a bilinear form `B` on a vector space `V`, a set of vectors that are pairwise orthogonal and
none of which is isotropic is linearly independent
(`LinearMap.BilinForm.linearIndependent_of_iIsOrtho`), so it has at most `dim V` elements. This
file records that bound for sets, and its variant up to sign: a set of non-isotropic vectors in
which any two distinct vectors are opposite or orthogonal has at most `2 · dim V` elements, because
choosing one vector from each pair `{x, -x}` gives a set of pairwise orthogonal non-isotropic
vectors.

Sets of the second kind are the frames of lattice theory: the vectors of a fixed norm in one class
of a lattice modulo twice the lattice are of this shape when the norm is twice the minimum.

## Main results

* `LinearMap.BilinForm.encard_le_toENat_rank_of_pairwise_eq_zero`: a set of pairwise orthogonal
  non-isotropic vectors has at most `dim V` elements.
* `LinearMap.BilinForm.encard_le_two_mul_toENat_rank_of_pairwise_eq_neg_or_eq_zero`: a set of
  non-isotropic vectors, any two of which are opposite or orthogonal, has at most `2 · dim V`
  elements.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V} {S : Set V}

/-- A set of pairwise orthogonal vectors, none of them isotropic, has at most as many elements as
the dimension of the space. In particular it is finite when the space is finite-dimensional. -/
theorem encard_le_toENat_rank_of_pairwise_eq_zero (hS : S.Pairwise fun x y ↦ B x y = 0)
    (h0 : ∀ x ∈ S, B x x ≠ 0) : S.encard ≤ (Module.rank K V).toENat := by
  have hli : LinearIndepOn K _root_.id S :=
    linearIndependent_of_iIsOrtho (B := B) (v := fun x : S ↦ (x : V))
      (iIsOrtho_def.mpr fun x y hxy ↦ hS x.property y.property (Subtype.coe_injective.ne hxy))
      fun x ↦ h0 x x.property
  exact hli.encard_le_toENat_rank

/-- A set of vectors, none of them isotropic, in which any two distinct vectors are opposite or
orthogonal has at most twice as many elements as the dimension of the space. In particular it is
finite when the space is finite-dimensional. -/
theorem encard_le_two_mul_toENat_rank_of_pairwise_eq_neg_or_eq_zero
    (hS : S.Pairwise fun x y ↦ x = -y ∨ B x y = 0) (h0 : ∀ x ∈ S, B x x ≠ 0) :
    S.encard ≤ 2 * (Module.rank K V).toENat := by
  -- Choose one vector `r x` from each pair `{x, -x}`.
  let r : V → V := fun x ↦ (Quot.out s(x, -x)).1
  have hr (x : V) : r x = x ∨ r x = -x := Sym2.mem_iff.mp (Sym2.out_fst_mem s(x, -x))
  have hr_neg (x : V) : r (-x) = r x := by
    simp only [r, neg_neg, Sym2.eq_swap]
  -- The chosen vectors are pairwise orthogonal.
  have hT : (r '' S).encard ≤ (Module.rank K V).toENat := by
    refine encard_le_toENat_rank_of_pairwise_eq_zero (B := B) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have hB : B x y = 0 :=
        (hS hx hy fun h ↦ hxy (congrArg r h)).resolve_left fun h ↦ hxy (by rw [h, hr_neg])
      rcases hr x with h | h <;> rcases hr y with h' | h' <;> simp [h, h', hB]
    · rintro _ ⟨x, hx, rfl⟩
      rcases hr x with h | h <;> simpa [h] using h0 x hx
  have hsub : S ⊆ r '' S ∪ Neg.neg '' (r '' S) := fun x hx ↦ by
    rcases hr x with h | h
    · exact .inl ⟨x, hx, h⟩
    · exact .inr ⟨r x, ⟨x, hx, rfl⟩, by rw [h, neg_neg]⟩
  calc S.encard ≤ (r '' S ∪ Neg.neg '' (r '' S)).encard := Set.encard_le_encard hsub
    _ ≤ (r '' S).encard + (Neg.neg '' (r '' S)).encard := Set.encard_union_le _ _
    _ = 2 * (r '' S).encard := by rw [neg_injective.encard_image, two_mul]
    _ ≤ 2 * (Module.rank K V).toENat := by gcongr

end LinearMap.BilinForm
