/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Few linear forms vanish modulo `d` on a sublattice

Let `O` be a commutative ring, `U ∈ GL_κ(O)` and `e : Fin r ⊕ Fin l ≃ κ`, so that the columns `m`
of `U` indexed by `e ∘ Sum.inl` span a direct summand of `O^κ`, with complement spanned by the
columns indexed by `e ∘ Sum.inr`. Let `A` be an `r × r` matrix over `O` whose determinant is a
non-zero-divisor, so that `m A` is a basis of a sublattice of the span of `m`. A linear form `y` (a
row vector over `O`) *vanishes modulo `d`* on that sublattice if `y (m A) ∈ d O^r`. This file
shows that the forms that vanish modulo `d` on it fall into at most `[O^r : O^r A] · [O : d O]^l`
classes modulo `d O^κ`.

## Main declarations

* `Matrix.eq_smul_vecMul_inv_of_vecMul_eq`: a row vector whose values on `m A` are `d` times a
  combination of the rows of `A`, and whose values on the columns of `U` indexed by `e ∘ Sum.inr`
  are divisible by `d`, is divisible by `d`.
* `Matrix.encard_le_of_vecMul_eq_smul`: **few forms vanish on a sublattice**; a family of forms
  vanishing modulo `d` on the span of `m A` and pairwise incongruent modulo `d` has at most
  `[O^r : O^r A] · [O : d O]^l` members (as elements of `ℕ∞`).

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/RemainingTerms/LatticesOfCorank.lean`
(`New.Filling.sub_mem_smul_intVectors_of_values`, `New.Filling.encard_le_of_vecMul_mem_smul`).
There the forms are integral row vectors over the finite adeles of a CM field and `d` is an
integral idele; here everything is over an arbitrary commutative ring `O`, which removes the
division by `d` (and so `New.Filling.mem_smul_intVectors_iff`) and the colouring argument, replaced
by an injection into a product of two quotient modules.
-/

public section

namespace Matrix

variable {O κ : Type*} [CommRing O] [Fintype κ] [DecidableEq κ] {r l : ℕ}

/-- Let `U ∈ GL_κ(O)`, let `e : Fin r ⊕ Fin l ≃ κ` split its columns, and let `A` be an `r × r`
matrix with `det A` a non-zero-divisor. If the values of the row vector `z` on the columns of
`(columns of U indexed by e ∘ Sum.inl) * A` are `d • (s ᵥ* A)`, and its values on the columns of
`U` indexed by `e ∘ Sum.inr` are `d * t i`, then `z = d • ((s, t) ᵥ* U⁻¹)`. -/
theorem eq_smul_vecMul_inv_of_vecMul_eq (e : Fin r ⊕ Fin l ≃ κ) (U : GL κ O)
    {A : Matrix (Fin r) (Fin r) O} (hA : A.det ∈ nonZeroDivisors O) {d : O} {z : κ → O}
    {s : Fin r → O} {t : Fin l → O}
    (h_first : z ᵥ* (U.val.submatrix id (e ∘ Sum.inl) * A) = d • (s ᵥ* A))
    (h_rest : ∀ i, (z ᵥ* U.val) (e (.inr i)) = d * t i) :
    z = d • ((Sum.elim s t ∘ e.symm) ᵥ* (U⁻¹ : GL κ O).val) := by
  have h_s : z ᵥ* U.val.submatrix id (e ∘ Sum.inl) = d • s := by
    refine sub_eq_zero.1 (eq_zero_of_det_mem_nonZeroDivisors_of_vecMul_eq_zero hA ?_)
    rw [sub_vecMul, vecMul_vecMul, h_first, smul_vecMul, sub_self]
  have h_values : z ᵥ* U.val = d • (Sum.elim s t ∘ e.symm) := by
    ext p
    obtain ⟨i | i, rfl⟩ := e.surjective p
    · rw [Pi.smul_apply, Function.comp_apply, e.symm_apply_apply, Sum.elim_inl]
      simpa only [vecMul, submatrix_apply, id_eq, Function.comp_apply, Pi.smul_apply] using
        congrFun h_s i
    · rw [Pi.smul_apply, Function.comp_apply, e.symm_apply_apply, Sum.elim_inr]
      exact h_rest i
  rw [← smul_vecMul, ← h_values, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    vecMul_one]

/-- **Few forms vanish on a sublattice.** Let `U ∈ GL_κ(O)`, let `e : Fin r ⊕ Fin l ≃ κ` split its
columns, and let `A` be an `r × r` matrix over `O` with `det A` a non-zero-divisor. Let `Y a`, for
`a ∈ B`, be row vectors whose values on the columns of `(columns of U indexed by e ∘ Sum.inl) * A`
are divisible by `d`, and which are pairwise incongruent modulo `d`. Then `B` has at most
`[O^r : O^r A] · [O : d O]^l` elements, counted in `ℕ∞`. -/
theorem encard_le_of_vecMul_eq_smul {α : Type*} (e : Fin r ⊕ Fin l ≃ κ) (U : GL κ O)
    {A : Matrix (Fin r) (Fin r) O} (hA : A.det ∈ nonZeroDivisors O) (d : O) {B : Set α}
    (Y : α → κ → O)
    (h_kills : ∀ a ∈ B, ∃ w, Y a ᵥ* (U.val.submatrix id (e ∘ Sum.inl) * A) = d • w)
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, (∃ z, Y a - Y b = d • z) → a = b) :
    B.encard ≤ ENat.card ((Fin r → O) ⧸ LinearMap.range A.vecMulLinear) *
      ENat.card (O ⧸ Ideal.span {d}) ^ l := by
  choose! W hW using h_kills
  -- The class of `W a` modulo the rows of `A` and the class of the values of `Y a` on the last
  -- `l` columns of `U` modulo `d` determine `a`.
  let f (a : α) := ((LinearMap.range A.vecMulLinear).mkQ (W a),
    (Submodule.pi Set.univ fun _ : Fin l ↦ Ideal.span {d}).mkQ fun i ↦ (Y a ᵥ* U.val) (e (.inr i)))
  have hf : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨h_W, h_rest⟩ := Prod.mk.inj hab
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h_W h_rest
    obtain ⟨s, hs⟩ := (Submodule.Quotient.eq _).1 h_W
    have h_rest := Submodule.mem_pi.mp ((Submodule.Quotient.eq _).1 h_rest)
    choose t ht using fun i ↦ Ideal.mem_span_singleton'.1 (h_rest i (Set.mem_univ i))
    refine h_incongruent a ha b hb ⟨_, eq_smul_vecMul_inv_of_vecMul_eq e U hA (s := s) (t := t) ?_
      fun i ↦ ?_⟩
    · rw [sub_vecMul, hW a ha, hW b hb, ← smul_sub, ← hs, vecMulLinear_apply]
    · simpa [sub_vecMul, mul_comm] using (ht i).symm
  calc B.encard = (f '' B).encard := hf.encard_image.symm
    _ ≤ _ := Set.encard_le_card
    _ = _ := by
      rw [ENat.card_prod, ENat.card_congr (Submodule.quotientPi _).toEquiv, ENat.card_fun]
      simp

end Matrix
