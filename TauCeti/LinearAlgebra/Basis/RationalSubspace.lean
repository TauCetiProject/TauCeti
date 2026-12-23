/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.Submodule.FieldOfDefinition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.LinearAlgebra.Basis.Flag
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# A complete flag in general position to all rational subspaces

Let `F` be a subfield of `L` and let `N` be an `L`-vector space with a basis `e₀, …, eₙ₋₁`. A
subspace `W` of `N` is defined over `F` if it is spanned by vectors whose coordinates lie in `F`,
that is, if its image in `Lⁿ` satisfies `Submodule.IsDefinedOver`. If `L` contains an element `x` of
large degree over `F`, or a transcendental one, a single complete flag of `N` is in general position
to all these subspaces at once: its `k`-dimensional member meets `W` only in zero as soon as
`k + dim W ≤ n`. So it meets every subspace defined over `F` in the smallest possible dimension.

The flag is explicit. Its `b`-th vector is `∑ₗ x^(l n^b) eₗ`. A subspace of dimension at most
`n - k` defined over `F` lies in the common kernel of `k` linear forms with coefficients in `F`
whose matrix has an invertible `k × k` minor. The determinant of the values of these forms on the
first `k` vectors is a polynomial in `x`: the exponents `∑_b f(b) n^b`, for `f : Fin k → Fin n`,
are all distinct, and the coefficients are the `k × k` minors of the matrix of the forms.
Spreading the exponents by powers of `n` is Kronecker's substitution, which replaces independent
variables by powers of one element.

This is how one flag can be made transverse to all subobjects of a linear-algebra structure that is
defined over a small field, for instance to all Frobenius-stable subspaces of an isocrystal.

## Main results

* `Module.Basis.exists_basis_forall_disjoint_flag`: the flag in general position to all subspaces
  defined over `F`.
-/

public section

open Module Submodule
open scoped Matrix

namespace Module.Basis

variable {L N : Type*} [Field L] {F : Subfield L} [AddCommGroup N] [Module L N] {n : ℕ}

/-- **Linear forms cutting out a rational subspace.** Let the coordinate space of `W` with respect
to a basis `e` be defined over `F`. If `k + dim W ≤ n`, then `W` is killed by `k` linear forms with
coefficients `B l i ∈ F`, and some `k × k` minor of `B` is `1`. -/
private theorem exists_matrix_forall_sum_mul_repr_eq_zero (e : Basis (Fin n) L N)
    {W : Submodule L N} (hW : (W.map e.equivFun.toLinearMap).IsDefinedOver F) {k : ℕ}
    (hk : k + finrank L W ≤ n) :
    ∃ (B : Matrix (Fin n) (Fin k) F) (g : Fin k → Fin n), B.submatrix g id = 1 ∧
      ∀ y ∈ W, ∀ i, ∑ l, e.repr y l * algebraMap F L (B l i) = 0 := by
  classical
  -- The basis `w` of `W` dual to an information set `s` has coordinates in `F`.
  obtain ⟨s, hsf, hs⟩ := TauCeti.exists_isInformationSet (W.map e.equivFun.toLinearMap)
  have := hsf.to_subtype
  have hw := (isDefinedOver_iff_of_isInformationSet hs).1 hW
  have hcard : Fintype.card s = finrank L W := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank, LinearEquiv.finrank_map_eq]
  obtain ⟨g⟩ : Nonempty (Fin k ↪ (sᶜ : Set (Fin n))) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_compl_set,
      Fintype.card_fin]
    omega
  -- On `W` the coordinate at `g i ∉ s` is a combination of the coordinates in `s`.
  let B : Matrix (Fin n) (Fin k) F := .of fun l i ↦
    if h : l ∈ s then -⟨_, hw ⟨l, h⟩ (g i)⟩ else if l = g i then 1 else 0
  have hB₁ (j : s) (i : Fin k) : algebraMap F L (B j i) = -(hs.basis j : Fin n → L) (g i) := by
    rw [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]
    simp [B, hs.basis_apply]
  have hB₂ (j : {l // l ∉ s}) (i : Fin k) : B j i = if j = g i then 1 else 0 := by
    simp [B, j.property, Subtype.ext_iff]
  refine ⟨B, fun i ↦ g i, ?_, fun y hy i ↦ ?_⟩
  · ext i j
    simpa [Matrix.one_apply] using congrArg Subtype.val (hB₂ (g i) j)
  let x : W.map e.equivFun.toLinearMap := ⟨e.equivFun y, mem_map_of_mem hy⟩
  have key : e.repr y (g i) = ∑ j : s, e.repr y j * (hs.basis j : Fin n → L) (g i) := by
    have := congrFun (congrArg Subtype.val (hs.basis.sum_repr x)) (g i)
    simpa [x] using this.symm
  simp_rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ s), hB₁, hB₂]
  simp [key]

/-- **One complete flag in general position to all rational subspaces.** Let `e` be a basis of `N`
over `L`, and let `x ∈ L` have powers `1, x, …, x ^ (n ^ n - 1)` linearly independent over `F`.
Then some basis `f` of `N` over `L` has the following property: for every subspace `W` whose
coordinate space with respect to `e` is defined over `F`, the `k`-dimensional member of the flag of
`f` meets `W` only in zero whenever `k + dim W ≤ n`. -/
theorem exists_basis_forall_disjoint_flag (e : Basis (Fin n) L N) {x : L}
    (hx : LinearIndependent F fun i : Fin (n ^ n) ↦ x ^ (i : ℕ)) :
    ∃ f : Basis (Fin n) L N, ∀ W : Submodule L N, (W.map e.equivFun.toLinearMap).IsDefinedOver F →
      ∀ k : Fin (n + 1), k + finrank L W ≤ n → Disjoint (f.flag k) W := by
  have hli {k : ℕ} (hk : k ≤ n) : LinearIndependent F fun i : Fin (n ^ k) ↦ x ^ (i : ℕ) := by
    have h : n ^ k ≤ n ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [Nat.le_zero.1 hk]
      · exact Nat.pow_le_pow_right hn hk
    exact hx.comp (Fin.castLE h) (Fin.castLE_injective h)
  let A : Matrix (Fin n) (Fin n) L := .of fun b l ↦ x ^ ((l : ℕ) * n ^ (b : ℕ))
  have hA : IsUnit Aᵀ.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    simpa [A] using Matrix.det_of_pow_mul_map_ne_zero hx
      (B := (1 : Matrix (Fin n) (Fin n) F)) (g := id) (by simp)
  let f := e.map (Matrix.toLinearEquiv e Aᵀ hA)
  have hf (b l : Fin n) : e.repr (f b) l = x ^ ((l : ℕ) * n ^ (b : ℕ)) := by
    simp [f, A, Matrix.toLinearEquiv_apply, Matrix.toLin_self, Finsupp.single_apply]
  refine ⟨f, fun W hW k hk ↦ ?_⟩
  obtain ⟨B, g, hB, hBW⟩ := e.exists_matrix_forall_sum_mul_repr_eq_zero hW hk
  have hdet := Matrix.det_of_pow_mul_map_ne_zero (hli k.is_le) (B := B) (g := g) (by simp [hB])
  rw [Submodule.disjoint_def]
  intro y hy hyW
  rw [flag_eq_span_range_castLE _ k.is_le, mem_span_range_iff_exists_fun] at hy
  obtain ⟨d, rfl⟩ := hy
  -- The forms cutting out `W` give a linear system for the coefficients `d`, which is regular.
  have hd : d = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun i ↦ ?_)
    have hrepr (l : Fin n) : e.repr (∑ b, d b • f (Fin.castLE k.is_le b)) l =
        ∑ b, d b * x ^ ((l : ℕ) * n ^ (b : ℕ)) := by
      simp [hf]
    rw [Pi.zero_apply, ← hBW _ hyW i]
    simp_rw [hrepr, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  simp [hd]

end Module.Basis
