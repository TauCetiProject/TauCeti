/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Frozen
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Plane tilings without lozenges of type 2

`TauCeti.typeTwoFreeTilings` is the set `Φ₂` of plane tilings with no lozenge of type 2, as
configurations `ω : TriEdge → Bool` with no edge of direction `e₂` (Lean direction `1`). The row
code `TauCeti.rowCode ω = (x ↦ ω ⟨(x, 0), 0⟩)` reads the edges of direction `e₁` along the row
`y = 0`; it is defined on all configurations.

* Every member of `Φ₂` is the row tiling of its row code
  (`TauCeti.rowTiling_rowCode_of_mem_typeTwoFreeTilings`): on the faces `W(v)` and `B(v)` the only
  edges left are `(v, 1)`, `(v, 3)` and `(v + e₂, 1)`, `(v, 3)`, so the edge `(v, 1)` is in `ω`
  exactly when `(v + e₂, 1)` is, and each column is constant
  (`TauCeti.apply_mk_zero_of_mem_typeTwoFreeTilings`). Hence `Φ₂` is the range of `rowTiling`
  (`TauCeti.typeTwoFreeTilings_eq_range_rowTiling`) and `rowCode` restricts to a homeomorphism
  `Φ₂ ≃ₜ (ℤ → Bool)` with inverse `ε ↦ M_ε` (`TauCeti.typeTwoFreeTilingsHomeomorph`). In
  particular `Φ₂` is closed (`TauCeti.isClosed_typeTwoFreeTilings`), hence measurable
  (`TauCeti.measurableSet_typeTwoFreeTilings`).
* `Φ₂` is preserved by the translations (`TauCeti.vadd_mem_typeTwoFreeTilings`).
  `rowCode (a e₁ +ᵥ ω) = (x ↦ rowCode ω (x − a))` for every configuration
  (`TauCeti.rowCode_vadd_mk_zero`); for `a = 1` this is the shift `σ ε = (x ↦ ε (x − 1))`. And
  `rowCode (b e₂ +ᵥ ω) = rowCode ω` on `Φ₂`
  (`TauCeti.rowCode_vadd_zero_mk_of_mem_typeTwoFreeTilings`). In terms of Mathlib's shift
  `SymbolicDynamics.FullShift.shift`, on `Φ₂` the row code turns the translation by `w` into the
  shift by `-w.1` (`TauCeti.rowCode_vadd_of_mem_typeTwoFreeTilings`), and a row tiling has its
  translate by `w` in `A` exactly when its code shifted by `-w.1` has its row tiling in `A`
  (`TauCeti.preimage_rowTiling_preimage_vadd`).
* The members of `Φ₂` are frozen tilings (`TauCeti.isFrozenTiling_of_mem_typeTwoFreeTilings`): a
  finite change keeps the direction `e₂` absent
  (`TauCeti.IsTiling.eq_false_of_finite_of_forall_eq_false`), so a plane tiling at finite distance
  from a member of `Φ₂` is a row tiling, and two row tilings with different codes differ along a
  whole column.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1.
-/

public section

open Set

namespace TauCeti

/-- The set `Φ₂` of plane tilings with no lozenge of type 2: plane tilings with no edge of
direction `e₂`. -/
def typeTwoFreeTilings : Set (TriEdge → Bool) :=
  {ω | IsTiling univ {e | ω e = true} ∧ ∀ v, ω ⟨v, 1⟩ = false}

theorem mem_typeTwoFreeTilings {ω : TriEdge → Bool} :
    ω ∈ typeTwoFreeTilings ↔ IsTiling univ {e | ω e = true} ∧ ∀ v, ω ⟨v, 1⟩ = false :=
  Iff.rfl

/-- The row code of a configuration: `x ↦ ω ⟨(x, 0), 0⟩`, the edges of direction `e₁` along the
row `y = 0`. -/
def rowCode (ω : TriEdge → Bool) (x : ℤ) : Bool :=
  ω ⟨(x, 0), 0⟩

@[simp] theorem rowCode_apply (ω : TriEdge → Bool) (x : ℤ) : rowCode ω x = ω ⟨(x, 0), 0⟩ :=
  (rfl)

/-- The row code of the row tiling `M_ε` is `ε`. -/
@[simp] theorem rowCode_rowTiling (ε : ℤ → Bool) : rowCode (rowTiling ε) = ε :=
  funext fun x => rowTiling_mk_zero ε (x, 0)

/-- The row code is continuous for the product topologies: each value is one coordinate. -/
theorem continuous_rowCode : Continuous rowCode :=
  continuous_pi fun _ => continuous_apply _

/-- The row code is measurable for the product σ-algebras: each value is one coordinate. -/
theorem measurable_rowCode : Measurable rowCode :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem rowTiling_mem_typeTwoFreeTilings (ε : ℤ → Bool) : rowTiling ε ∈ typeTwoFreeTilings :=
  ⟨isTiling_rowTiling ε, rowTiling_mk_one ε⟩

/-- A face of a plane tiling with no edge of direction `e₂` in `ω` has exactly one of its other two
edges in `ω`. -/
private theorem apply_edge_two_of_apply_edge_one_eq_false {ω : TriEdge → Bool}
    (ht : IsTiling univ {e | ω e = true}) (f : TriFace) (hf1 : ω (f.edge 1) = false) :
    ω (f.edge 2) = !ω (f.edge 0) := by
  obtain ⟨j, hj, hu⟩ := (TriFace.existsUnique_mem_edges_iff f _).1 (isTiling_univ_iff.1 ht f)
  simp only [mem_ofPred_eq] at hj hu
  cases h0' : ω (f.edge 0) <;> cases h2' : ω (f.edge 2)
  · exfalso
    fin_cases j <;> simp_all
  · rfl
  · rfl
  · exact absurd ((hu 0 h0').trans (hu 2 h2').symm) (by decide)

/-- On `W(v)`, a member of `Φ₂` contains exactly one of the edges `(v, 1)` and `(v, 3)`. -/
theorem apply_mk_two_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) (v : ℤ × ℤ) : ω ⟨v, 2⟩ = !ω ⟨v, 0⟩ := by
  simpa using apply_edge_two_of_apply_edge_one_eq_false hω.1 ⟨v, true⟩
    (by simpa using hω.2 (v + (1, 0)))

/-- **The columns of a member of `Φ₂` are constant**: the edge `((x, y), 1)` is in `ω` exactly when
the row code of `ω` holds at `x`. -/
theorem apply_mk_zero_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) (x y : ℤ) : ω ⟨(x, y), 0⟩ = rowCode ω x := by
  -- On `B(v)`, `ω` contains exactly one of the edges `(v, 3)` and `(v + e₂, 1)`.
  have hB : ∀ v, ω ⟨v, 2⟩ = !ω ⟨v + (0, 1), 0⟩ := fun v => by
    simpa using apply_edge_two_of_apply_edge_one_eq_false hω.1 ⟨v, false⟩ (by simpa using hω.2 v)
  have hstep : ∀ y, ω ⟨(x, y + 1), 0⟩ = ω ⟨(x, y), 0⟩ := fun y => by
    have h := (apply_mk_two_of_mem_typeTwoFreeTilings hω (x, y)).symm.trans (hB (x, y))
    simp only [Prod.mk_add_mk, add_zero, Bool.not_inj_iff] at h
    exact h.symm
  rw [rowCode_apply]
  induction y using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [hstep, ih]
  | pred i ih => rw [← ih, ← hstep (-(i : ℤ) - 1), sub_add_cancel]

/-- **Members of `Φ₂` are row tilings.** A plane tiling with no edge of direction `e₂` is the row
tiling of its row code. -/
theorem rowTiling_rowCode_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowTiling (rowCode ω) = ω := by
  funext ⟨⟨x, y⟩, k⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [rowTiling_mk_zero, apply_mk_zero_of_mem_typeTwoFreeTilings hω]
  · rw [rowTiling_mk_one, hω.2]
  · rw [rowTiling_mk_two, apply_mk_two_of_mem_typeTwoFreeTilings hω,
      apply_mk_zero_of_mem_typeTwoFreeTilings hω]

/-- `Φ₂` is the set of row tilings. -/
theorem typeTwoFreeTilings_eq_range_rowTiling : typeTwoFreeTilings = range rowTiling := by
  ext ω
  exact ⟨fun hω => ⟨rowCode ω, rowTiling_rowCode_of_mem_typeTwoFreeTilings hω⟩,
    fun ⟨ε, hε⟩ => hε ▸ rowTiling_mem_typeTwoFreeTilings ε⟩

/-- `Φ₂` is closed: it is the range of the continuous map `rowTiling` on a compact space. -/
theorem isClosed_typeTwoFreeTilings : IsClosed typeTwoFreeTilings := by
  rw [typeTwoFreeTilings_eq_range_rowTiling]
  exact (isCompact_range continuous_rowTiling).isClosed

/-- `Φ₂` is measurable, being closed. -/
theorem measurableSet_typeTwoFreeTilings : MeasurableSet typeTwoFreeTilings :=
  isClosed_typeTwoFreeTilings.measurableSet

/-- **The row code is a homeomorphism** from `Φ₂` onto `ℤ → Bool`, with inverse `ε ↦ M_ε`. -/
def typeTwoFreeTilingsHomeomorph : typeTwoFreeTilings ≃ₜ (ℤ → Bool) where
  toFun ω := rowCode ω
  invFun ε := ⟨rowTiling ε, rowTiling_mem_typeTwoFreeTilings ε⟩
  left_inv ω := Subtype.ext (rowTiling_rowCode_of_mem_typeTwoFreeTilings ω.property)
  right_inv ε := rowCode_rowTiling ε
  continuous_toFun := continuous_rowCode.comp continuous_subtypeVal
  continuous_invFun := continuous_rowTiling.subtype_mk _

@[simp] theorem typeTwoFreeTilingsHomeomorph_apply (ω : typeTwoFreeTilings) :
    typeTwoFreeTilingsHomeomorph ω = rowCode ω :=
  (rfl)

@[simp] theorem coe_typeTwoFreeTilingsHomeomorph_symm_apply (ε : ℤ → Bool) :
    (typeTwoFreeTilingsHomeomorph.symm ε : TriEdge → Bool) = rowTiling ε :=
  (rfl)

/-- `Φ₂` is preserved by the translations. -/
theorem vadd_mem_typeTwoFreeTilings (w : ℤ × ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : w +ᵥ ω ∈ typeTwoFreeTilings := by
  rw [typeTwoFreeTilings_eq_range_rowTiling] at hω ⊢
  obtain ⟨ε, rfl⟩ := hω
  exact ⟨_, (rowTiling_vadd w ε).symm⟩

/-- **The translation by `a e₁` shifts row codes** to `x ↦ ε (x − a)`, for every configuration;
for `a = 1` this is the shift `σ ε = (x ↦ ε (x − 1))`. -/
theorem rowCode_vadd_mk_zero (a : ℤ) (ω : TriEdge → Bool) :
    rowCode (((a, 0) : ℤ × ℤ) +ᵥ ω) = fun x => rowCode ω (x - a) := by
  funext x
  simp [sub_eq_neg_add]

/-- On `Φ₂` the translations by multiples of `e₂` do not change the row code. -/
theorem rowCode_vadd_zero_mk_of_mem_typeTwoFreeTilings (b : ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowCode (((0, b) : ℤ × ℤ) +ᵥ ω) = rowCode ω := by
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω, rowTiling_vadd_zero_mk]

section Shift

open SymbolicDynamics.FullShift

/-- On `Φ₂`, the row code turns the translation by `w` into the shift by `-w.1`. -/
theorem rowCode_vadd_of_mem_typeTwoFreeTilings (w : ℤ × ℤ) {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowCode (w +ᵥ ω) = shift (-w.1) (rowCode ω) := by
  conv_lhs => rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω]
  rw [rowTiling_vadd, rowCode_rowTiling, shift_neg_eq]

/-- The row tilings whose translate by `w` lies in `A` are those whose code, shifted by `-w.1`,
has its row tiling in `A`. -/
theorem preimage_rowTiling_preimage_vadd (w : ℤ × ℤ) (A : Set (TriEdge → Bool)) :
    rowTiling ⁻¹' ((w +ᵥ ·) ⁻¹' A) = shift (-w.1) ⁻¹' (rowTiling ⁻¹' A) := by
  ext ε
  simp only [mem_preimage, rowTiling_vadd, shift_neg_eq]

end Shift

/-! ### Frozen tilings -/

/-- **Members of `Φ₂` are frozen.** A plane tiling differing on finitely many edges from a plane
tiling with no lozenge of type 2 is equal to it. -/
theorem isFrozenTiling_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : IsFrozenTiling ω := by
  refine ⟨hω.1, fun ω' hω' hfin => ?_⟩
  have hω'mem : ω' ∈ typeTwoFreeTilings :=
    ⟨hω', hω.1.eq_false_of_finite_of_forall_eq_false hω' hfin hω.2⟩
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω,
    ← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω'mem]
  congr 1
  -- Two row tilings with different codes at `x` differ along the whole column `x`.
  funext x
  by_contra hx
  have hinf : (range fun y : ℤ => (⟨(x, y), 0⟩ : TriEdge)) ⊆ {e | ω e ≠ ω' e} := by
    rintro _ ⟨y, rfl⟩
    simp only [mem_ofPred_eq, apply_mk_zero_of_mem_typeTwoFreeTilings hω,
      apply_mk_zero_of_mem_typeTwoFreeTilings hω'mem]
    exact Ne.symm hx
  exact infinite_range_of_injective (fun y y' h => by simpa using h) (hfin.subset hinf)

end TauCeti
