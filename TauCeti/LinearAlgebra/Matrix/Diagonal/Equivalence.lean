/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Stream.Defs
import TauCeti.Algebra.Group.Units.UnitOrOne
import TauCeti.Combinatorics.SimpleGraph.Cohomology.Holonomy
import TauCeti.Data.Matrix.SupportGraph

/-!
# Diagonal equivalence of matrices and closed walks

Two matrices `A` and `B` of the same shape are *diagonally equivalent* if `B = G * A * H⁻¹` for
invertible diagonal matrices `G` and `H`, that is, `B i j = g i * A i j * (h j)⁻¹` for units `g i`
and `h j`. Over a commutative group with zero, this file shows that `A` and `B` are diagonally
equivalent if and only if they have the same zero entries and, for every closed walk
`i₀, j₀, i₁, j₁, …, iₙ = i₀` between rows and columns along nonzero entries, equal products
`∏ k, A iₖ jₖ * (A iₖ₊₁ jₖ)⁻¹` and `∏ k, B iₖ jₖ * (B iₖ₊₁ jₖ)⁻¹`. There may be infinitely many rows
and columns.

The quotients of the entries of `B` and `A` are the values of a `1`-cochain of the bipartite graph
of the nonzero entries, `Matrix.supportGraph`. A diagonal equivalence is a function on the vertices
with this coboundary, and such a function exists if and only if the holonomy of the cochain along
every closed walk is trivial.

Closed walks are given by sequences `i : ℕ → ι` and `j : ℕ → κ` of which only the terms `i k` with
`k ≤ n` and `j k` with `k < n` matter.

## Main results

* `Matrix.prod_range_mul_eq_of_forall_eq_units_mul`: the products along closed walks do not change
  under a diagonal equivalence. Here the second factor is an entry of another matrix, which is
  transformed inversely, instead of an inverse entry.
* `Matrix.exists_forall_ne_zero_eq_div_iff`: a function with values in a commutative group, on the
  nonzero entries of a matrix, is of the form `g i / h j` if and only if its alternating products
  along closed walks are trivial.
* `Matrix.exists_units_mul_mul_inv_iff`: the criterion for diagonal equivalence.
* `Matrix.exists_eq_diagonal_mul_mul_diagonal_iff`: the same with products of matrices.
-/

public section

open Finset

namespace Matrix

variable {ι κ : Type*}

/-- **Products along closed walks are invariant under diagonal equivalence.** Let `A'` be
`G * A * H⁻¹` and `C'` be `H * C * G⁻¹` for invertible diagonal matrices `G` and `H`. Then the
products `∏ k, A (i k) (j k) * C (j k) (i (k + 1))` with `i n = i 0` are the same for `A'` and
`C'`. -/
theorem prod_range_mul_eq_of_forall_eq_units_mul {M : Type*} [CommMonoid M] {A A' : Matrix ι κ M}
    {C C' : Matrix κ ι M} (g : ι → Mˣ) (h : κ → Mˣ)
    (hA : ∀ i j, A' i j = g i * A i j * ↑(h j)⁻¹) (hC : ∀ j i, C' j i = h j * C j i * ↑(g i)⁻¹)
    {n : ℕ} {i : ℕ → ι} (hi : i n = i 0) (j : ℕ → κ) :
    ∏ k ∈ range n, A' (i k) (j k) * C' (j k) (i (k + 1)) =
      ∏ k ∈ range n, A (i k) (j k) * C (j k) (i (k + 1)) := by
  have key (k : ℕ) : A' (i k) (j k) * C' (j k) (i (k + 1)) =
      A (i k) (j k) * C (j k) (i (k + 1)) * ↑(g (i k) / g (i (k + 1))) := by
    rw [hA, hC, div_eq_mul_inv, Units.val_mul]
    calc _ = A (i k) (j k) * C (j k) (i (k + 1)) * (↑(g (i k)) * ↑(g (i (k + 1)))⁻¹) *
          (↑(h (j k))⁻¹ * ↑(h (j k))) := by ac_rfl
      _ = _ := by rw [Units.inv_mul, mul_one]
  rw [prod_congr rfl fun k _ ↦ key k, prod_mul_distrib, ← Units.coe_prod,
    prod_range_div' (fun k ↦ g (i k)), hi, div_self', Units.val_one, mul_one]

section Cochain

variable {R U : Type*} [Zero R] [CommGroup U]

/-- The `1`-cochain of the support graph of `A` given by a function `f` on the entries: its value is
`f i j` from the row `i` to the column `j`, and `(f i j)⁻¹` in the opposite direction. -/
private def supportCochain (A : Matrix ι κ R) (f : ι → κ → U) : A.supportGraph.oneCochains U where
  val d := match d.fst, d.snd with
    | .inl i, .inr j => f i j
    | .inr j, .inl i => (f i j)⁻¹
    | _, _ => 1
  property := SimpleGraph.mem_oneCochains_iff.mpr <| by
    rintro ⟨⟨_ | _, _ | _⟩, h⟩ <;> simp [SimpleGraph.Dart.symm]

/-- A walk ending in the row `r` of the support graph visits rows `i 0, …, i n = r` and columns
`j 0, …, j (n - 1)` alternately, after a first step to the row `i 0` if it starts in a column. Its
holonomy is the alternating product of the values of `f`. -/
private theorem exists_holonomy_supportCochain_eq [Nonempty κ] (A : Matrix ι κ R) (f : ι → κ → U)
    {v w : ι ⊕ κ} (p : A.supportGraph.Walk v w) {r : ι} (hw : w = .inl r) :
    ∃ (n : ℕ) (i : ℕ → ι) (j : ℕ → κ), i n = r ∧
      (∀ k < n, A (i k) (j k) ≠ 0 ∧ A (i (k + 1)) (j k) ≠ 0) ∧
      Sum.elim (fun i₀ ↦ i 0 = i₀) (fun j₀ ↦ A (i 0) j₀ ≠ 0) v ∧
      p.holonomy (supportCochain A f) = Sum.elim (fun _ ↦ 1) (fun j₀ ↦ (f (i 0) j₀)⁻¹) v *
        ∏ k ∈ range n, f (i k) (j k) / f (i (k + 1)) (j k) := by
  induction p with
  | nil =>
    subst hw
    exact ⟨0, fun _ ↦ r, fun _ ↦ Classical.arbitrary κ, rfl, by simp, rfl, by simp⟩
  | @cons v v' w h p ih =>
    obtain ⟨n, i, j, hr, hne, h₀, hp⟩ := ih hw
    rw [SimpleGraph.Walk.holonomy_cons, hp]
    obtain i₀ | j₀ := v <;> obtain i₁ | j₁ := v'
    · exact (supportGraph_not_adj_inl_inl _ _ _ h).elim
    -- The walk starts in the row `i₀`, passes the column `j₁` and continues in the row `i 0`.
    · obtain ⟨i', hi₀, hi'⟩ : ∃ i' : ℕ → ι, i' 0 = i₀ ∧ ∀ k, i' (k + 1) = i k :=
        ⟨Stream'.cons i₀ i, rfl, fun _ ↦ rfl⟩
      obtain ⟨j', hj₀, hj'⟩ : ∃ j' : ℕ → κ, j' 0 = j₁ ∧ ∀ k, j' (k + 1) = j k :=
        ⟨Stream'.cons j₁ j, rfl, fun _ ↦ rfl⟩
      refine ⟨n + 1, i', j', (hi' n).trans hr, ?_, hi₀, ?_⟩
      · rintro (_ | k) hk
        · rw [hi₀, hj₀, hi']
          exact ⟨(supportGraph_adj_inl_inr _ _ _).mp h, h₀⟩
        · simp only [hi', hj']
          exact hne k (Nat.lt_of_succ_lt_succ hk)
      · rw [prod_range_succ', hi₀, hj₀, hi' 0]
        simp [hi', hj', supportCochain, div_eq_mul_inv, mul_comm, mul_assoc]
    · obtain rfl : i 0 = i₁ := h₀
      exact ⟨n, i, j, hr, hne, (supportGraph_adj_inl_inr _ _ _).mp h.symm, by simp [supportCochain]⟩
    · exact (supportGraph_not_adj_inr_inr _ _ _ h).elim

/-- **Quotients along closed walks.** Let `f` be a function of a row and a column with values in a
commutative group. On the nonzero entries of `A` it is of the form `g i / h j` if and only if the
product of the quotients `f iₖ jₖ / f iₖ₊₁ jₖ` is trivial for every closed walk
`i₀, j₀, i₁, …, iₙ = i₀` along nonzero entries of `A`. -/
theorem exists_forall_ne_zero_eq_div_iff (A : Matrix ι κ R) (f : ι → κ → U) :
    (∃ (g : ι → U) (h : κ → U), ∀ i j, A i j ≠ 0 → f i j = g i / h j) ↔
      ∀ (n : ℕ) (i : ℕ → ι) (j : ℕ → κ), i n = i 0 →
        (∀ k < n, A (i k) (j k) ≠ 0 ∧ A (i (k + 1)) (j k) ≠ 0) →
          ∏ k ∈ range n, f (i k) (j k) / f (i (k + 1)) (j k) = 1 := by
  constructor
  · rintro ⟨g, h, hf⟩ n i j hi hne
    have key : ∀ k ∈ range n, f (i k) (j k) / f (i (k + 1)) (j k) = g (i k) / g (i (k + 1)) :=
      fun k hk ↦ by
        obtain ⟨h₁, h₂⟩ := hne k (mem_range.mp hk)
        rw [hf _ _ h₁, hf _ _ h₂, div_div_div_cancel_right]
    rw [prod_congr rfl key, prod_range_div' (fun k ↦ g (i k)), hi, div_self']
  · intro H
    cases isEmpty_or_nonempty κ
    · exact ⟨1, 1, fun _ j ↦ isEmptyElim j⟩
    -- The holonomy along a closed walk from a row to itself is one of the products in `H`.
    have hrow (r : ι) (p : A.supportGraph.Walk (.inl r) (.inl r)) :
        p.holonomy (supportCochain A f) = 1 := by
      obtain ⟨n, i, j, hr, hne, h₀, hp⟩ := exists_holonomy_supportCochain_eq A f p rfl
      rw [hp, H n i j (hr.trans h₀.symm) hne, Sum.elim_inl, mul_one]
    obtain ⟨φ, hφ⟩ := SimpleGraph.FirstCohomology.mk_eq_one_iff.mp <|
      SimpleGraph.FirstCohomology.mk_eq_one_iff_forall_holonomy (σ := supportCochain A f).mpr <| by
        rintro (r | c) p
        · exact hrow r p
        -- Move the first step of a closed walk from a column to the end.
        · cases p with
          | nil => exact SimpleGraph.Walk.holonomy_nil _
          | @cons _ v _ h p =>
            obtain r | c' := v
            · have := hrow r (p.concat h)
              rwa [SimpleGraph.Walk.holonomy_concat, mul_comm,
                ← SimpleGraph.Walk.holonomy_cons] at this
            · exact (supportGraph_not_adj_inr_inr _ _ _ h).elim
    refine ⟨fun i ↦ (φ (.inl i))⁻¹, fun j ↦ (φ (.inr j))⁻¹, fun i j hij ↦ ?_⟩
    have := congrArg (fun σ : A.supportGraph.oneCochains U ↦
      (σ : A.supportGraph.Dart → U) ⟨(.inl i, .inr j), (supportGraph_adj_inl_inr _ _ _).mpr hij⟩) hφ
    rw [SimpleGraph.coboundary_apply] at this
    rw [inv_div_inv, this]
    simp [supportCochain]

end Cochain

/-- **Diagonal equivalence of matrices.** Let `A` and `B` be matrices of the same shape, possibly
infinite, over a commutative group with zero, for example a field. There are units `g i` and `h j`
with `B i j = g i * A i j * (h j)⁻¹` if and only if `A` and `B` have the same zero entries and equal
products `∏ k, A iₖ jₖ * (A iₖ₊₁ jₖ)⁻¹` for every closed walk `i₀, j₀, i₁, …, iₙ = i₀` along nonzero
entries. -/
theorem exists_units_mul_mul_inv_iff {K : Type*} [CommGroupWithZero K] {A B : Matrix ι κ K} :
    (∃ (g : ι → Kˣ) (h : κ → Kˣ), ∀ i j, B i j = g i * A i j * ↑(h j)⁻¹) ↔
      (∀ i j, B i j = 0 ↔ A i j = 0) ∧
        ∀ (n : ℕ) (i : ℕ → ι) (j : ℕ → κ), i n = i 0 →
          (∀ k < n, A (i k) (j k) ≠ 0 ∧ A (i (k + 1)) (j k) ≠ 0) →
            ∏ k ∈ range n, B (i k) (j k) * (B (i (k + 1)) (j k))⁻¹ =
              ∏ k ∈ range n, A (i k) (j k) * (A (i (k + 1)) (j k))⁻¹ := by
  constructor
  · rintro ⟨g, h, hB⟩
    refine ⟨fun i j ↦ by simp [hB], fun n i j hi _ ↦ ?_⟩
    exact prod_range_mul_eq_of_forall_eq_units_mul (C := of fun j i ↦ (A i j)⁻¹)
      (C' := of fun j i ↦ (B i j)⁻¹) g h hB
      (fun j i ↦ by simp [hB, mul_assoc]) hi j
  · rintro ⟨h0, H⟩
    -- The quotients of the nonzero entries, as units.
    let f (i : ι) (j : κ) : Kˣ := Units.unitOrOne (B i j / A i j)
    have hf {i : ι} {j : κ} (h : A i j ≠ 0) : (f i j : K) = B i j / A i j :=
      Units.val_unitOrOne_of_isUnit (div_ne_zero (mt (h0 i j).mp h) h).isUnit
    obtain ⟨g, h, hgh⟩ := (exists_forall_ne_zero_eq_div_iff A f).mpr fun n i j hi hne ↦ by
      have hA : ∏ k ∈ range n, A (i k) (j k) * (A (i (k + 1)) (j k))⁻¹ ≠ 0 :=
        prod_ne_zero_iff.mpr fun k hk ↦
          mul_ne_zero (hne k (mem_range.mp hk)).1 (inv_ne_zero (hne k (mem_range.mp hk)).2)
      ext
      rw [Units.coe_prod, Units.val_one, ← div_self hA]
      nth_rw 1 [← H n i j hi hne]
      rw [← prod_div_distrib]
      refine prod_congr rfl fun k hk ↦ ?_
      obtain ⟨h₁, h₂⟩ := hne k (mem_range.mp hk)
      rw [Units.val_div_eq_div_val, hf h₁, hf h₂, div_div_div_comm, div_eq_mul_inv (B _ _),
        div_eq_mul_inv (A _ _)]
    refine ⟨g, h, fun i j ↦ ?_⟩
    by_cases hij : A i j = 0
    · rw [hij, (h0 i j).mpr hij, mul_zero, zero_mul]
    · rw [mul_right_comm, ← Units.val_mul, ← div_eq_mul_inv, ← hgh i j hij, hf hij,
        div_mul_cancel₀ _ hij]

/-- **Diagonal equivalence as a product of matrices.** For finitely many rows and columns, `B` is
the product of `A` with invertible diagonal matrices on both sides if and only if `A` and `B` have
the same zero entries and equal products along closed walks of nonzero entries. -/
theorem exists_eq_diagonal_mul_mul_diagonal_iff {K : Type*} [Semifield K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι κ K} :
    (∃ (g : ι → Kˣ) (h : κ → Kˣ),
      B = diagonal (fun i ↦ (g i : K)) * A * diagonal (fun j ↦ ((h j)⁻¹ : Kˣ).val)) ↔
      (∀ i j, B i j = 0 ↔ A i j = 0) ∧
        ∀ (n : ℕ) (i : ℕ → ι) (j : ℕ → κ), i n = i 0 →
          (∀ k < n, A (i k) (j k) ≠ 0 ∧ A (i (k + 1)) (j k) ≠ 0) →
            ∏ k ∈ range n, B (i k) (j k) * (B (i (k + 1)) (j k))⁻¹ =
              ∏ k ∈ range n, A (i k) (j k) * (A (i (k + 1)) (j k))⁻¹ := by
  rw [← exists_units_mul_mul_inv_iff]
  simp only [← Matrix.ext_iff, mul_diagonal, diagonal_mul]

end Matrix
