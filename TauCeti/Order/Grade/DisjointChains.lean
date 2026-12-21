/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade.Operator
import TauCeti.LinearAlgebra.Matrix.Determinant.Paths
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Order.Grade

/-!
# Disjoint saturated chains from raising operators

As in `TauCeti.Order.Grade.Operator`, the vectors in `TauCeti.piDegreePiece` at grade `i`
are the functions supported on that level.
For a raising operator on a finite graded preorder over a nontrivial commutative ring,
a power injective on a grade span supplies a saturated chain starting at each element of that
grade. A power surjective onto the target grade span supplies one ending at each element of
that grade. In both cases the chains are pairwise disjoint, since each time slice is an
embedding and different times have different grades. The length-one case is the order
matching of R. P. Stanley,
*Algebraic Combinatorics*, Lemma 4.5.
-/

public section

open Matrix TauCeti

namespace Module.End.IsOrderRaising

variable {α K : Type*} [Preorder α] [GradeOrder ℕ α] [DecidableEq α]
variable [CommRing K] {U : Module.End K (α → K)} {i n : ℕ}

private theorem exists_chains_of_minor [Fintype α] (hU : U.IsOrderRaising)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r c : ι → α}
    (hc : ∀ x, grade ℕ (c x) = i)
    (hd : ((LinearMap.toMatrix' (U ^ n)).submatrix r c).det ≠ 0) :
    ∃ (p : ℕ → ι ↪ α) (σ : Equiv.Perm ι), (∀ x, p 0 x = c (σ x)) ∧ (∀ x, p n x = r x) ∧
      (∀ t ≤ n, ∀ x, grade ℕ (p t x) = i + t) ∧ ∀ t < n, ∀ x, p t x ⋖ p (t + 1) x := by
  -- The algebra equivalence has underlying map `LinearMap.toMatrix'`.
  have hpow : LinearMap.toMatrix' (U ^ n) = LinearMap.toMatrix' U ^ n :=
    map_pow LinearMap.toMatrixAlgEquiv' U n
  rw [hpow] at hd
  obtain ⟨p, σ, h₀, hn, hs⟩ := exists_embedding_of_det_submatrix_pow_ne_zero hd
  have hstep (t) (ht : t < n) (x) : p t x ⋖ p (t + 1) x :=
    hU.covBy (by simpa using hs t ht x)
  refine ⟨p, σ, h₀, hn, ?_, hstep⟩
  intro t ht x
  rw [grade_eq_add_of_forall_covBy (p := fun j ↦ p j x) (n := t)
    (fun j hj ↦ hstep j (hj.trans_le ht) x), h₀, hc]

/-- Let `U` be an order-raising operator on a finite graded preorder over a nontrivial
commutative ring. If `U ^ n` is injective on the span of grade `i`, there are disjoint
saturated chains of length `n` starting at every element of that grade. -/
theorem exists_disjoint_chains_of_injOn [Finite α] [Nontrivial K] (hU : U.IsOrderRaising)
    (h : Set.InjOn (U ^ n) (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i)) :
    ∃ p : ℕ → {x : α // grade ℕ x = i} ↪ α, (∀ x, p 0 x = x.val) ∧
      (∀ t ≤ n, ∀ x, grade ℕ (p t x) = i + t) ∧ ∀ t < n, ∀ x, p t x ⋖ p (t + 1) x := by
  let := Fintype.ofFinite α
  let c := (Subtype.val : {x : α // grade ℕ x = i} → α)
  let A := (LinearMap.toMatrix' (U ^ n))ᵀ.submatrix c _root_.id
  have hli : LinearIndependent K A.row := by
    have hrow : A.row = (U ^ n) ∘ ((fun x : α ↦ Pi.single x (1 : K)) ∘ c) := by
      funext x y
      simp [A]
    rw [hrow]
    apply ((Pi.linearIndependent_single_one α K).comp c Subtype.val_injective).map_injOn
    refine h.mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    simpa only [SetLike.mem_coe, Function.comp_apply, c, x.property] using
      single_mem_piDegreePiece (R := K) (V := fun _ : α ↦ K) (grade ℕ) x.val 1
  obtain ⟨r, hr⟩ := hli.exists_det_submatrix_ne_zero
  rw [← det_transpose] at hr
  simp only [A, submatrix_submatrix, Function.comp_id, Function.id_comp, transpose_submatrix,
    transpose_transpose] at hr
  obtain ⟨p, σ, hp, -, hg, hs⟩ := hU.exists_chains_of_minor (fun x ↦ x.property) hr
  exact ⟨fun t ↦ σ.symm.toEmbedding.trans (p t), fun x ↦ by simp [hp, c],
    fun t ht x ↦ hg t ht _, fun t ht x ↦ hs t ht _⟩

/-- Let `U` be an order-raising operator on a finite graded preorder over a nontrivial
commutative ring. If `U ^ n` maps the span of grade `i` onto that of grade `i + n`, there
are disjoint saturated chains from grade `i` ending at every element of grade `i + n`. -/
theorem exists_disjoint_chains_of_surjOn [Finite α] [Nontrivial K] (hU : U.IsOrderRaising)
    (h : Set.SurjOn (U ^ n) (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) i)
      (piDegreePiece K (fun _ : α ↦ K) (grade ℕ) (i + n))) :
    ∃ p : ℕ → {y : α // grade ℕ y = i + n} ↪ α, (∀ y, p n y = y.val) ∧
      (∀ t ≤ n, ∀ y, grade ℕ (p t y) = i + t) ∧ ∀ t < n, ∀ y, p t y ⋖ p (t + 1) y := by
  let := Fintype.ofFinite α
  let r := (Subtype.val : {x : α // grade ℕ x = i + n} → α)
  -- The preimages give a right inverse on the selected rows. Expand its transpose.
  choose v hv he using fun y ↦ h (a := Pi.single (r y) 1)
    (y.property ▸ single_mem_piDegreePiece (grade ℕ) y.val 1)
  let A := (LinearMap.toMatrix' (U ^ n)).submatrix r _root_.id
  have hmul (w : α → K) : A *ᵥ w = (LinearMap.toMatrix' (U ^ n) *ᵥ w) ∘ r := by
    ext y
    simp only [A, mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  have hid : Matrix.of v * Aᵀ = 1 := by
    ext x y
    have hvx : Matrix.of v x = v x := funext (Matrix.of_apply v x)
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose, hvx, hmul, Matrix.one_apply]
    simp [LinearMap.toMatrix'_mulVec, he, Pi.single_apply, r, Subtype.val_inj, eq_comm]
  have hd : (Matrix.of v * Aᵀ).det ≠ 0 := by simp [hid]
  obtain ⟨c, hc, hm⟩ := exists_det_submatrix_ne_zero_of_det_mul_ne_zero hd
  have hg (x) : grade ℕ (c x) = i := by
    by_contra hne
    exact hc x (mem_piDegreePiece_iff.mp (hv x) (c x) hne)
  rw [← det_transpose, transpose_submatrix, transpose_transpose] at hm
  simp only [A, submatrix_submatrix, Function.comp_id, Function.id_comp] at hm
  obtain ⟨p, -, -, hp, hgrade, hs⟩ := hU.exists_chains_of_minor hg hm
  exact ⟨p, hp, hgrade, hs⟩

end Module.End.IsOrderRaising
