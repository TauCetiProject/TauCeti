/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Cometric
public import TauCeti.Combinatorics.AssociationScheme.Design
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The Fisher-type bound for designs in cometric schemes

Let a symmetric association scheme on `X` be cometric for the order of its primitive idempotents
`E_0, …, E_d`, with multiplicities `m_j = tr E_j`, and write `V_t` for the column space of the sum
of the `E_j` with `j ≤ t`. Delsarte's Fisher-type bound says that a nonempty Delsarte
`2e`-design `Y` has at least `m_0 + m_1 + ⋯ + m_e` points.

The argument restricts functions to `Y`. If `f ∈ V_e` vanishes on `Y`, then `f * f` lies in
`V_(2e)` (`TauCeti.IsCometric.range_mul_range_le`), so the design averages it correctly: its sum
over `Y`, which is `0`, is `|Y| / |X|` times `∑_x f(x)²`. Hence `f = 0`, the restriction to `Y` is
injective on `V_e`, and the dimension `m_0 + ⋯ + m_e` of `V_e` is at most `|Y|`.

For the Johnson scheme `J(n, k)` with `2k ≤ n`, its idempotents in their standard order and
`e ≤ k`, the bound is the Ray-Chaudhuri–Wilson bound `C(n, e)` on the number of blocks of a
`2e`-design, which is Fisher's inequality for `e = 1`. For the Hamming scheme it is Rao's bound
`∑_(j ≤ e) C(n, j) (q - 1)^j`, proved in
`TauCeti.Combinatorics.AssociationScheme.Hamming.FisherBound`.

## Main results

* `TauCeti.IsDesign.eq_zero_of_forall_mem_eq_zero`: in a cometric scheme, a function in `V_e`
  that vanishes on a nonempty Delsarte `2e`-design vanishes everywhere.
* `TauCeti.sum_trace_le_card_of_isDesign`: **the Fisher-type bound**, `m_0 + ⋯ + m_e ≤ |Y|` for a
  nonempty Delsarte `2e`-design `Y` of a cometric scheme.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), Chapter 5.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, Theorem 5.4.
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
  {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- In a cometric scheme, a function in the column space of the sum of the `E_j` with `j ≤ e` that
vanishes on a nonempty Delsarte `2e`-design `Y` is zero: restriction to `Y` is injective on that
space. -/
theorem IsDesign.eq_zero_of_forall_mem_eq_zero {e : ℕ} {Y : Finset X}
    (hdes : IsDesign rel E (2 * e) Y) (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (hc : IsCometric rel E) (hY : Y.Nonempty) {f : X → ℝ}
    (hf : f ∈ LinearMap.range
      (∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ e), E j).mulVecLin)
    (hfY : ∀ y ∈ Y, f y = 0) : f = 0 := by
  -- `f * f` lies in `V_(2e)`, which is the column space of `∑_(j ≤ min (2e) d) E_j`
  have hff := hc.range_mul_range_le h hE e e (Submodule.mul_mem_mul hf hf)
  have hIic : univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ e + e) =
      Iic (⟨min (2 * e) d, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (d + 1)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    omega
  rw [hIic] at hff
  -- the design averages `f * f` correctly, and its sum over `Y` vanishes
  have hsum := (isDesign_iff_forall_sum_eq h hE (min_le_right _ _) Y).1
    (hdes.mono (min_le_left _ _)) _ hff
  rw [sum_eq_zero fun y hy ↦ by rw [Pi.mul_apply, hfY y hy, mul_zero]] at hsum
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 h.nonempty).ne'
  have hYX : (#Y : ℝ) / Fintype.card X ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hY.card_ne_zero) hX
  have hsq := (mul_eq_zero.1 hsum.symm).resolve_left hYX
  funext x
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (f x)).1 hsq x
    (mem_univ x))

/-- **The Fisher-type bound** (Delsarte). In a scheme that is cometric for the order of its
primitive idempotents `E_j`, a nonempty Delsarte `2e`-design `Y` has at least
`m_0 + m_1 + ⋯ + m_e` points, where `m_j = tr E_j` and the sum runs over the `j ≤ min e d`. -/
theorem sum_trace_le_card_of_isDesign (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (hc : IsCometric rel E) {e : ℕ} {Y : Finset X} (hY : Y.Nonempty)
    (hdes : IsDesign rel E (2 * e) Y) :
    ∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ e), (E j).trace ≤ #Y := by
  set V := LinearMap.range
    (∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ e), E j).mulVecLin
  -- the sum of the `E_j` is idempotent, so its trace is the dimension of `V`
  rw [← trace_sum, hE.complete.toOrthogonalIdempotents.isIdempotentElem_sum.trace_eq_finrank_range]
  -- restricting the functions in `V` to `Y` is injective
  have hinj : Function.Injective
      (LinearMap.funLeft ℝ ℝ (Subtype.val : Y → X) ∘ₗ V.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Subtype.ext ?_
    refine hdes.eq_zero_of_forall_mem_eq_zero h hE hc hY f.property fun y hy ↦ ?_
    simpa using congrFun hf ⟨y, hy⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  exact_mod_cast hle

end TauCeti
