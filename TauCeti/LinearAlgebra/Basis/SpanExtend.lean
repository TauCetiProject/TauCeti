/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extending an independent family to a basis from a spanning set

In a finite-dimensional vector space `V` over a division ring `K`, any finite linearly independent
family `y : ι → V` can be completed to a basis `b : Module.Basis (ι ⊕ Fin n') K V` by appending
`n'` vectors `z : Fin n' → V` chosen from any given spanning set `S` (`Submodule.span K S = ⊤`),
with `Module.finrank K V = Fintype.card ι + n'`
(`LinearIndependent.exists_basis_sumElim_of_span_eq_top`).

More generally, in any (possibly infinite-dimensional) space `V`, a finite-dimensional submodule
`W = Submodule.span K S` admits the corresponding completion of any finite independent family
`y : ι → V` taking values in `W` to a basis of `W` using vectors from `S`
(`LinearIndependent.exists_basis_sumElim_of_span_eq` and
`LinearIndependent.exists_sumElim_mem_of_span_eq`).

## Main results

* `LinearIndependent.exists_basis_sumElim_of_span_eq_top`: completes a finite linearly independent
  family `y : ι → V` to a `Module.Basis (ι ⊕ Fin n') K V` using vectors from a spanning set `S`.
* `LinearIndependent.exists_sumElim_mem_of_span_eq_top`: unpacks the extended family
  `Sum.elim y z` with linear independence, spanning property, and `finrank` identity.
* `LinearIndependent.exists_castLE_eq_of_span_eq_top`: extends a `Fin r` family to a basis over
  `Fin n` keeping the first `r` vectors in order.
* `LinearIndependent.exists_basis_sumElim_of_span_eq`: submodule version completing an independent
  family in a finite-dimensional `W = Submodule.span K S` to a `Module.Basis (ι ⊕ Fin n') K W`.
* `LinearIndependent.exists_sumElim_mem_of_span_eq`: unpacked submodule version for `Sum.elim y z`.

## Provenance

Adapted and generalized (from `ℂ` and `Fin n` to arbitrary `[DivisionRing K]` and `[Fintype ι]`,
constructing the `Module.Basis (ι ⊕ Fin n') K V` directly and adding the submodule versions for
finite-dimensional `W` in an arbitrary ambient space `V`) from
`New.exists_extend_basis_of_span_eq_top` in `grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean`
of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LinearIndependent

variable {ι K V : Type*} [Fintype ι] [DivisionRing K] [AddCommGroup V] [Module K V]

section Top

variable [Module.Finite K V]

/-- In a finite-dimensional space over a division ring, a finite linearly independent family
`y : ι → V` can be completed to a basis `b : Module.Basis (ι ⊕ Fin n') K V` by `n'` vectors
`z : Fin n' → V` chosen from a spanning set `S`, with `Module.finrank K V = Fintype.card ι + n'`. -/
theorem exists_basis_sumElim_of_span_eq_top {S : Set V} {y : ι → V} (hy : LinearIndependent K y)
    (hS : Submodule.span K S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V) (b : Module.Basis (ι ⊕ Fin n') K V),
      (∀ i, z i ∈ S) ∧
      (∀ i, b (.inl i) = y i) ∧
      (∀ j, b (.inr j) = z j) ∧
      Module.finrank K V = Fintype.card ι + n' := by
  let Y : Submodule K V := Submodule.span K (Set.range y)
  obtain ⟨w, hw, -, w_indep⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have z_indep : LinearIndependent K (Y.mkQ ∘ z) := by
    rwa [← funext hzw] at w_indep
  have h_indep : LinearIndependent K (Sum.elim y z) :=
    (linearIndependent_span hy).sumElim_of_quotient z z_indep
  have h_img : Submodule.span K (Y.mkQ '' S) = ⊤ := by
    rw [← Submodule.map_span, hS, Submodule.map_top, Submodule.range_mkQ]
  have h_rank :
      Module.finrank K V = Fintype.card ι + Module.finrank K (Submodule.span K (Y.mkQ '' S)) := by
    rw [h_img, finrank_top, ← Y.finrank_quotient_add_finrank, finrank_span_eq_card hy, add_comm]
  have h_card : Fintype.card (ι ⊕ Fin (Module.finrank K (Submodule.span K (Y.mkQ '' S)))) =
      Module.finrank K V := by
    rw [Fintype.card_sum, Fintype.card_fin, h_rank]
  let b : Module.Basis (ι ⊕ Fin (Module.finrank K (Submodule.span K (Y.mkQ '' S)))) K V :=
    basisOfLinearIndependentOfCardEqFinrank' (Sum.elim y z) h_indep h_card
  exact ⟨_, z, b, hz, fun i ↦ by simp [b], fun j ↦ by simp [b], h_rank⟩

/-- In a finite-dimensional space over a division ring, a finite linearly independent family
`y : ι → V` can be extended by `n'` vectors `z : Fin n' → V` in a spanning set `S` so that
`Sum.elim y z` is a spanning linearly independent family with
`Module.finrank K V = Fintype.card ι + n'`. -/
theorem exists_sumElim_mem_of_span_eq_top {S : Set V} {y : ι → V} (hy : LinearIndependent K y)
    (hS : Submodule.span K S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i, z i ∈ S) ∧
      LinearIndependent K (Sum.elim y z) ∧
      Submodule.span K (Set.range (Sum.elim y z)) = ⊤ ∧
      Module.finrank K V = Fintype.card ι + n' := by
  obtain ⟨n', z, b, hz, hbl, hbr, hrank⟩ := hy.exists_basis_sumElim_of_span_eq_top hS
  have hb : (b : ι ⊕ Fin n' → V) = Sum.elim y z := funext fun x ↦ by
    cases x with
    | inl i => exact hbl i
    | inr j => exact hbr j
  exact ⟨n', z, hz, hb ▸ b.linearIndependent, hb ▸ b.span_eq, hrank⟩

/-- A linearly independent family `v` of `r` vectors in a finite-dimensional space extends to a
basis `w` indexed by `Fin n`, for some `n ≥ r`, whose first `r` vectors are those of `v` and whose
other vectors lie in a given spanning set `s`. -/
theorem exists_castLE_eq_of_span_eq_top {s : Set V} (hs : Submodule.span K s = ⊤)
    {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v) :
    ∃ (n : ℕ) (h : r ≤ n) (w : Fin n → V), (∀ i, w (Fin.castLE h i) = v i) ∧
      (∀ j : Fin n, r ≤ (j : ℕ) → w j ∈ s) ∧ LinearIndependent K w ∧
        Submodule.span K (Set.range w) = ⊤ := by
  obtain ⟨n', z, b, hz, hbl, hbr, -⟩ := hv.exists_basis_sumElim_of_span_eq_top hs
  let w := b.reindex finSumFinEquiv
  refine ⟨r + n', Nat.le_add_right _ _, w, fun i ↦ ?_, fun j ↦ ?_,
    w.linearIndependent, w.span_eq⟩
  · have hi : Fin.castLE (Nat.le_add_right r n') i = Fin.castAdd n' i := rfl
    simpa [w, hi, Module.Basis.reindex_apply] using hbl i
  · refine Fin.addCases (fun i hi ↦ (i.isLt.not_ge hi).elim) (fun i _ ↦ ?_) j
    simpa [w, Module.Basis.reindex_apply, hbr] using hz i

end Top

section Submodule

/-- Submodule version of `LinearIndependent.exists_basis_sumElim_of_span_eq_top`: if `y : ι → V`
is a finite linearly independent family in a finite-dimensional submodule `W = Submodule.span K S`,
then `y` can be completed to a basis `b : Module.Basis (ι ⊕ Fin n') K W` by `n'` vectors
`z : Fin n' → V` chosen from `S`, with `Module.finrank K W = Fintype.card ι + n'`. -/
theorem exists_basis_sumElim_of_span_eq {W : Submodule K V} [Module.Finite K W] {S : Set V}
    {y : ι → V} (hy : LinearIndependent K y) (hyW : ∀ i, y i ∈ W) (hS : Submodule.span K S = W) :
    ∃ (n' : ℕ) (z : Fin n' → V) (b : Module.Basis (ι ⊕ Fin n') K W),
      (∀ i, z i ∈ S) ∧
      (∀ i, (b (.inl i) : V) = y i) ∧
      (∀ j, (b (.inr j) : V) = z j) ∧
      Module.finrank K W = Fintype.card ι + n' := by
  let y' : ι → W := fun i ↦ ⟨y i, hyW i⟩
  have hy' : LinearIndependent K y' := hy.of_comp W.subtype
  have hS' : Submodule.span K (W.subtype ⁻¹' S) = ⊤ := by
    subst W
    exact Submodule.span_span_coe_preimage
  obtain ⟨n', z', b, hz', hbl, hbr, h_rank⟩ := hy'.exists_basis_sumElim_of_span_eq_top hS'
  exact ⟨n', fun j ↦ (z' j : V), b, hz', fun i ↦ congrArg Subtype.val (hbl i),
    fun j ↦ congrArg Subtype.val (hbr j), h_rank⟩

/-- Unpacked submodule version of `LinearIndependent.exists_basis_sumElim_of_span_eq`: if
`y : ι → V` is a finite linearly independent family in a finite-dimensional submodule
`W = Submodule.span K S`, then `y` can be completed by `n'` vectors `z : Fin n' → V` chosen from
`S` so that `Sum.elim y z` is linearly independent and spans `W`, with
`Module.finrank K W = Fintype.card ι + n'`. -/
theorem exists_sumElim_mem_of_span_eq {W : Submodule K V} [Module.Finite K W] {S : Set V}
    {y : ι → V} (hy : LinearIndependent K y) (hyW : ∀ i, y i ∈ W) (hS : Submodule.span K S = W) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i, z i ∈ S) ∧
      LinearIndependent K (Sum.elim y z) ∧
      Submodule.span K (Set.range (Sum.elim y z)) = W ∧
      Module.finrank K W = Fintype.card ι + n' := by
  obtain ⟨n', z, b, hz, hbl, hbr, h_rank⟩ := hy.exists_basis_sumElim_of_span_eq hyW hS
  have h_comp : W.subtype ∘ (b : ι ⊕ Fin n' → W) = Sum.elim y z := funext fun x ↦ by
    cases x with
    | inl i => exact hbl i
    | inr j => exact hbr j
  refine ⟨n', z, hz, ?_, ?_, h_rank⟩
  · simpa only [h_comp] using b.linearIndependent.map' W.subtype W.ker_subtype
  · have h_map := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, h_comp, Submodule.map_top,
      Submodule.range_subtype] at h_map
    exact h_map

end Submodule

end LinearIndependent
