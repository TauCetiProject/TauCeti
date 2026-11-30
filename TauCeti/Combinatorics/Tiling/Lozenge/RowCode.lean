/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.FiniteChange
public import TauCeti.Combinatorics.Tiling.Lozenge.RowTiling
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Plane tilings without lozenges of type 2

`TauCeti.typeTwoFreeTilings` is the set `Φ₂` of plane tilings with no lozenge of type 2, as
configurations `ω : TriEdge → Bool` with no edge of direction `e₂` (Lean direction `1`). The row
code `TauCeti.rowCode ω = (x ↦ ω ((x, 0), 1))` reads the edges of direction `e₁` along the row
`y = 0`; it is defined on all configurations.

* Every member of `Φ₂` is the row tiling of its row code
  (`TauCeti.rowTiling_rowCode_of_mem_typeTwoFreeTilings`): on the faces `W(v)` and `B(v)` the only
  edges left are `(v, 1)`, `(v, 3)` and `(v + e₂, 1)`, `(v, 3)`, so the edge `(v, 1)` is in `ω`
  exactly when `(v + e₂, 1)` is, and each column is constant. Hence `Φ₂` is the range of
  `rowTiling` (`TauCeti.typeTwoFreeTilings_eq_range_rowTiling`) and `rowCode` restricts to a
  homeomorphism `Φ₂ ≃ₜ (ℤ → Bool)` with inverse `ε ↦ M_ε` (`TauCeti.typeTwoFreeTilingsHomeomorph`).
* `rowCode (e₁ +ᵥ ω) = σ (rowCode ω)` with `σ ε = (x ↦ ε (x − 1))` for every configuration
  (`TauCeti.rowCode_vadd_one_zero`), and `rowCode (e₂ +ᵥ ω) = rowCode ω` on `Φ₂`
  (`TauCeti.rowCode_vadd_zero_one_of_mem`).
* A frozen tiling (`TauCeti.IsFrozenTiling`) is a plane tiling equal to every plane tiling
  differing from it on finitely many edges. A finite change preserves the number of lozenges of
  each type (`TauCeti.IsTiling.ncard_sdiff_inter_eq`), so it preserves the absence of edges of a
  direction (`TauCeti.eq_false_of_finite_of_forall_eq_false`). Hence the tilings by a single type
  of lozenge are frozen (`TauCeti.isFrozenTiling_decide_k_eq`), and so are the members of `Φ₂`
  (`TauCeti.isFrozenTiling_of_mem_typeTwoFreeTilings`): a plane tiling at finite distance from a
  member of `Φ₂` is a row tiling, and two row tilings with different codes differ along a whole
  column.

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

/-- The row code of a configuration: `x ↦ ω ((x, 0), 1)`, the edges of direction `e₁` along the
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

/-- **Members of `Φ₂` are row tilings.** A plane tiling with no edge of direction `e₂` is the row
tiling of its row code. -/
theorem rowTiling_rowCode_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : rowTiling (rowCode ω) = ω := by
  obtain ⟨ht, h1⟩ := hω
  have hface := isTiling_univ_iff.1 ht
  -- A face with no edge of direction `e₂` in `ω` has exactly one of its other two edges in `ω`.
  have key : ∀ f : TriFace, ω (f.edge 1) = false → ω (f.edge 2) = !ω (f.edge 0) := by
    intro f hf1
    obtain ⟨j, hj, hu⟩ := (TriFace.existsUnique_mem_edges_iff f _).1 (hface f)
    simp only [mem_ofPred_eq] at hj hu
    cases h0' : ω (f.edge 0) <;> cases h2' : ω (f.edge 2)
    · exfalso
      fin_cases j <;> simp_all
    · rfl
    · rfl
    · exact absurd ((hu 0 h0').trans (hu 2 h2').symm) (by decide)
  have hW : ∀ v, ω ⟨v, 2⟩ = !ω ⟨v, 0⟩ := fun v => by
    simpa using key ⟨v, true⟩ (by simpa using h1 (v + (1, 0)))
  have hB : ∀ v, ω ⟨v, 2⟩ = !ω ⟨v + (0, 1), 0⟩ := fun v => by
    simpa using key ⟨v, false⟩ (by simpa using h1 v)
  -- Each column is constant.
  have hcol : ∀ x y, ω ⟨(x, y), 0⟩ = ω ⟨(x, 0), 0⟩ := by
    have hstep : ∀ x y, ω ⟨(x, y + 1), 0⟩ = ω ⟨(x, y), 0⟩ := fun x y => by
      have h := (hW (x, y)).symm.trans (hB (x, y))
      simp only [Prod.mk_add_mk, add_zero, Bool.not_inj_iff] at h
      exact h.symm
    intro x y
    induction y using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih => rw [← ih, ← hstep x (-(i : ℤ) - 1), sub_add_cancel]
  funext ⟨⟨x, y⟩, k⟩
  fin_cases k
  · change rowTiling _ ⟨(x, y), 0⟩ = ω ⟨(x, y), 0⟩
    rw [rowTiling_mk_zero, rowCode_apply]
    exact (hcol x y).symm
  · change rowTiling _ ⟨(x, y), 1⟩ = ω ⟨(x, y), 1⟩
    rw [rowTiling_mk_one, h1]
  · change rowTiling _ ⟨(x, y), 2⟩ = ω ⟨(x, y), 2⟩
    rw [rowTiling_mk_two, rowCode_apply, hW]
    exact congrArg (!·) (hcol x y).symm

/-- `Φ₂` is the set of row tilings. -/
theorem typeTwoFreeTilings_eq_range_rowTiling : typeTwoFreeTilings = range rowTiling := by
  ext ω
  exact ⟨fun hω => ⟨rowCode ω, rowTiling_rowCode_of_mem_typeTwoFreeTilings hω⟩,
    fun ⟨ε, hε⟩ => hε ▸ rowTiling_mem_typeTwoFreeTilings ε⟩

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

/-- **The translation by `e₁` is the shift** `σ ε = (x ↦ ε (x − 1))` on row codes, for every
configuration. -/
theorem rowCode_vadd_one_zero (ω : TriEdge → Bool) :
    rowCode (((1, 0) : ℤ × ℤ) +ᵥ ω) = fun x => rowCode ω (x - 1) := by
  funext x
  simp [sub_eq_neg_add]

/-- On `Φ₂` the translation by `e₂` does not change the row code. -/
theorem rowCode_vadd_zero_one_of_mem {ω : TriEdge → Bool} (hω : ω ∈ typeTwoFreeTilings) :
    rowCode (((0, 1) : ℤ × ℤ) +ᵥ ω) = rowCode ω := by
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω, rowTiling_vadd_zero_mk]

/-! ### Frozen tilings -/

/-- A configuration is a **frozen tiling** when it is a plane tiling and every plane tiling
differing from it on finitely many edges is equal to it. -/
def IsFrozenTiling (ω : TriEdge → Bool) : Prop :=
  IsTiling univ {e | ω e = true} ∧
    ∀ ω' : TriEdge → Bool, IsTiling univ {e | ω' e = true} → {e | ω e ≠ ω' e}.Finite → ω' = ω

theorem isFrozenTiling_iff {ω : TriEdge → Bool} :
    IsFrozenTiling ω ↔ IsTiling univ {e | ω e = true} ∧
      ∀ ω' : TriEdge → Bool, IsTiling univ {e | ω' e = true} → {e | ω e ≠ ω' e}.Finite →
        ω' = ω :=
  Iff.rfl

/-- If a plane tiling has no edge of direction `j`, neither has a plane tiling differing from it
on finitely many edges: a finite change preserves the number of lozenges of each type. -/
theorem eq_false_of_finite_of_forall_eq_false {ω ω' : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (hω' : IsTiling univ {e | ω' e = true})
    (hfin : {e | ω e ≠ ω' e}.Finite) {j : Fin 3} (hj : ∀ v, ω ⟨v, j⟩ = false) (v : ℤ × ℤ) :
    ω' ⟨v, j⟩ = false := by
  have hS : (symmDiff {e | ω e = true} {e | ω' e = true}).Finite := by
    refine hfin.subset fun e he => ?_
    rcases he with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
  have hcount := hω.ncard_sdiff_inter_eq hω' hS j
  have hempty : {e | ω e = true} \ {e | ω' e = true} ∩ edgesOfDir j = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨u, k⟩ he => ?_
    obtain ⟨⟨h, -⟩, hk⟩ := he
    rw [mem_edgesOfDir] at hk
    subst hk
    simp [hj u] at h
  rw [hempty, ncard_empty, eq_comm,
    ncard_eq_zero (hS.subset fun e he => mem_symmDiff.2 (Or.inr (mem_of_mem_inter_left he)))]
    at hcount
  by_contra h
  have hv : (⟨v, j⟩ : TriEdge) ∈ {e | ω' e = true} \ {e | ω e = true} ∩ edgesOfDir j :=
    ⟨⟨by simpa using h, by simp [hj v]⟩, by simp⟩
  rw [hcount] at hv
  exact hv

/-- **The tilings by a single type of lozenge are frozen**: the edges of a single direction `k`.
-/
theorem isFrozenTiling_decide_k_eq (k : Fin 3) : IsFrozenTiling fun e => decide (e.k = k) := by
  have ht : IsTiling univ {e : TriEdge | decide (e.k = k) = true} := by
    have : {e : TriEdge | decide (e.k = k) = true} = edgesOfDir k := by
      ext e
      simp
    rw [this]
    exact isTiling_edgesOfDir k
  refine ⟨ht, fun ω' hω' hfin => ?_⟩
  have hoff : ∀ e : TriEdge, e.k ≠ k → ω' e = false := fun ⟨v, j⟩ hj =>
    eq_false_of_finite_of_forall_eq_false ht hω' hfin (fun u => by simpa using hj) v
  funext e
  by_cases he : e.k = k
  · -- The edge of `ω'` in the white face of `e` has direction `k`, so it is `e`.
    obtain ⟨e', ⟨he'ω, he'f⟩, -⟩ := isTiling_univ_iff.1 hω' e.whiteFace
    have hk : e'.k = k := by
      by_contra hk
      simp [hoff e' hk] at he'ω
    have : e' = e := by
      have h1 := TriFace.mem_edges_iff_edge_eq.1 he'f
      have h2 := TriFace.mem_edges_iff_edge_eq.1 e.mem_whiteFace_edges
      rw [hk] at h1
      rw [he] at h2
      exact h1.symm.trans h2
    subst this
    simpa [he] using he'ω
  · simp [he, hoff e he]

/-- **Members of `Φ₂` are frozen.** A plane tiling differing on finitely many edges from a plane
tiling with no lozenge of type 2 is equal to it. -/
theorem isFrozenTiling_of_mem_typeTwoFreeTilings {ω : TriEdge → Bool}
    (hω : ω ∈ typeTwoFreeTilings) : IsFrozenTiling ω := by
  refine ⟨hω.1, fun ω' hω' hfin => ?_⟩
  have hω'mem : ω' ∈ typeTwoFreeTilings :=
    ⟨hω', eq_false_of_finite_of_forall_eq_false hω.1 hω' hfin hω.2⟩
  rw [← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω,
    ← rowTiling_rowCode_of_mem_typeTwoFreeTilings hω'mem]
  congr 1
  -- Two row tilings with different codes at `x` differ along the whole column `x`.
  funext x
  by_contra hx
  have hinf : (range fun y : ℤ => (⟨(x, y), 0⟩ : TriEdge)) ⊆ {e | ω e ≠ ω' e} := by
    rintro _ ⟨y, rfl⟩
    have hy := congrFun (rowTiling_rowCode_of_mem_typeTwoFreeTilings hω) ⟨(x, y), 0⟩
    have hy' := congrFun (rowTiling_rowCode_of_mem_typeTwoFreeTilings hω'mem) ⟨(x, y), 0⟩
    simp only [rowTiling_mk_zero] at hy hy'
    simp only [mem_ofPred_eq, ← hy, ← hy']
    exact Ne.symm hx
  exact infinite_range_of_injective (fun y y' h => by simpa using h) (hfin.subset hinf)

end TauCeti
