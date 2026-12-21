/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.StableRange

/-!
# The affine action on unimodular frames

The subgroup fixing the last row acts on the affine hyperplane of vectors with last
coordinate one. Its translations move the first vertex to the origin, leaving a linear
frame of differences. Thus the stable range bound for transitivity costs one fewer
free coordinate than for linear frames of the same length.

* `TauCeti.rowFixingAffineFrameSystem` equips the carriers of `TauCeti.affineFrameSystem`
  with this larger action, including translations.
* `TauCeti.HasStableRangeLE.exists_smul_eq_rowFixingAffineFrameSystem` gives transitivity
  by elements of the elementary subgroup.
* `TauCeti.stabilizer_standardAffineFrame` identifies the stabilizer needed to compute
  the homology of the resulting permutation modules.

See W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980),
§3.4 and Example 3.5.2. We put the distinguished coordinate last.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {p : ℕ}

section Ring

variable {R : Type*} [Ring R]

variable (R : Type*) [Ring R] (m : Type*) [Fintype m] [DecidableEq m] in
/-- The complex of affine frames with the action of the subgroup fixing the last row. -/
def rowFixingAffineFrameSystem :
    ColumnSystem (columnRowFixingSubgroup R ∅ {(Sum.inr () : m ⊕ Unit)}).subtype where
  carrier := (affineFrameSystem R m).carrier
  submatrix_succAbove_mem := (affineFrameSystem R m).submatrix_succAbove_mem
  mul_mem g A hA := by
    obtain ⟨h, hlast⟩ := mem_affineFrameSystem_carrier_iff.mp hA
    refine mem_affineFrameSystem_carrier_iff.mpr ⟨mul_mem_unimodularFrames _ h, fun j ↦ ?_⟩
    have hr := (mem_columnRowFixingSubgroup_iff.mp g.property).2 (.inr ()) (by simp)
    rw [Subgroup.subtype_apply, Matrix.mul_apply]
    simp [hr, Matrix.one_apply, hlast]

@[simp]
theorem rowFixingAffineFrameSystem_carrier (R : Type*) [Ring R] (m : Type*) [Fintype m]
    [DecidableEq m] (p : ℕ) :
    (rowFixingAffineFrameSystem R m).carrier p = (affineFrameSystem R m).carrier p :=
  (rfl)

/-- Subtracting the first vertex from the remaining vertices of an affine frame
gives a linear frame on the free coordinates. -/
theorem sub_first_mem_unimodularFrames {A : Matrix (m ⊕ Unit) (Fin (p + 1)) R}
    (hA : A ∈ (affineFrameSystem R m).carrier (p + 1)) :
    (of fun i j ↦ A (.inl i) (Fin.succ j) - A (.inl i) 0) ∈
      unimodularFrames R m (Fin p) := by
  obtain ⟨⟨B, hB⟩, hlast⟩ := mem_affineFrameSystem_carrier_iff.mp hA
  refine ⟨B.submatrix Fin.succ Sum.inl, Matrix.ext fun i j ↦ ?_⟩
  have h (c : Fin (p + 1)) := congrFun₂ hB i.succ c
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hlast, mul_one] at h
  simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply] using
    congrArg₂ (· - ·) (h j.succ) (h 0)

variable (R) in
/-- The standard affine frame with vertices the origin and the basis vectors indexed by
`f`, written in homogeneous coordinates. -/
def standardAffineFrame (f : Fin p ↪ m) :
    (rowFixingAffineFrameSystem R m).carrier (p + 1) := by
  refine ⟨of (Sum.elim (fun i ↦ vecCons 0 fun j ↦ (1 : Matrix m m R) i (f j))
    (fun _ _ ↦ 1)), ?_⟩
  rw [rowFixingAffineFrameSystem_carrier, mem_affineFrameSystem_carrier_iff]
  refine ⟨⟨of (Fin.cons (Sum.elim (fun i ↦ -∑ j, (1 : Matrix m m R) (f j) i)
    (fun _ ↦ 1)) (fun j ↦ Sum.elim ((1 : Matrix m m R) (f j)) (fun _ ↦ 0))), ?_⟩,
    fun _ ↦ rfl⟩
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Fin.succ_inj,
      Finset.filter_eq', eq_comm (a := (0 : Fin _))]

@[simp]
theorem coe_standardAffineFrame (R : Type*) [Ring R] (f : Fin p ↪ m) :
    (standardAffineFrame R f : Matrix (m ⊕ Unit) (Fin (p + 1)) R) =
      of (Sum.elim (fun i ↦ vecCons 0 fun j ↦ (1 : Matrix m m R) i (f j))
        (fun _ _ ↦ 1)) :=
  (rfl)

end Ring

/-- Fixing the origin kills the translation part, and fixing each remaining vertex
then fixes the corresponding basis column. -/
theorem stabilizer_standardAffineFrame (R : Type*) [Ring R] (f : Fin p ↪ m) :
    MulAction.stabilizer (columnRowFixingSubgroup R ∅ {(Sum.inr () : m ⊕ Unit)})
      (standardAffineFrame R f) =
    (columnRowFixingSubgroup R (insert (.inr ()) (Set.range (Sum.inl ∘ f))) {Sum.inr ()}).comap
      (columnRowFixingSubgroup R ∅ {(Sum.inr () : m ⊕ Unit)}).subtype := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, ColumnSystem.coe_smul,
    Subgroup.mem_comap, Subgroup.subtype_apply, mem_columnRowFixingSubgroup_iff,
    and_iff_left (mem_columnRowFixingSubgroup_iff.mp g.property).2]
  simp only [coe_standardAffineFrame, ← Matrix.ext_iff, Set.forall_mem_insert,
    Set.forall_mem_range, Function.comp_apply]
  constructor
  · intro h
    have h₀ (i) := h i 0
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h₀
    refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
    · cases i <;> simp [h₀]
    · have h' := h i j.succ
      cases i <;> simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h₀] using h'
  · rintro ⟨h₀, h⟩ i j
    cases i <;> cases j using Fin.cases <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h₀, h]

variable {R : Type*} [CommRing R] {s : ℕ}

/-- In stable range an elementary matrix fixing the last row moves an affine
frame to any prescribed standard affine frame. -/
theorem HasStableRangeLE.exists_smul_eq_standardAffineFrame (hR : HasStableRangeLE R s)
    (hp : p + s ≤ Fintype.card m) (f : Fin p ↪ m)
    (A : (rowFixingAffineFrameSystem R m).carrier (p + 1)) :
    ∃ g : columnRowFixingSubgroup R ∅ {(Sum.inr () : m ⊕ Unit)},
      (g : GL (m ⊕ Unit) R) ∈ elementarySubgroup (m ⊕ Unit) R ∧
      g • A = standardAffineFrame R f := by
  have hA := A.property
  simp only [rowFixingAffineFrameSystem_carrier] at hA
  have hlast := (mem_affineFrameSystem_carrier_iff.mp hA).2
  obtain ⟨u, hu, he⟩ := hR.exists_mem_elementarySubgroup_smul_eq_submatrix_one
    f.injective (by simpa using hp) (sub_first_mem_unimodularFrames hA)
  let X : Matrix m Unit R := of fun i _ ↦ -A.val (.inl i) 0
  let d : GL (m ⊕ Unit) R := fromBlocksGL (u, 1)
  have hd : d ∈ elementarySubgroup (m ⊕ Unit) R :=
    map_elementarySubgroup_le_elementarySubgroup ⟨u, hu, rfl⟩
  refine ⟨⟨d * upperBlockGL X, ?_⟩, mul_mem hd (upperBlockGL_mem_elementarySubgroup X), ?_⟩
  · rw [mem_columnRowFixingSubgroup_iff]
    simp [d, fromBlocks_multiply, Matrix.one_apply, Sum.forall]
  · apply Subtype.ext
    rw [ColumnSystem.coe_smul, Subgroup.subtype_apply, Subgroup.coe_mk, Units.val_mul,
      Matrix.mul_assoc, coe_standardAffineFrame]
    rw [GeneralLinearGroup.smul_def] at he
    have huA (i : m) (j : Fin p) :
        ∑ k, (u : Matrix m m R) i k * (A.val (.inl k) j.succ - A.val (.inl k) 0) =
          (1 : Matrix m m R) i (f j) := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ he i j
    ext i j
    cases i <;> cases j using Fin.cases <;>
      simp [d, X, Matrix.mul_apply, Fintype.sum_sum_type, hlast, ← sub_eq_add_neg, huA,
        Matrix.one_apply]

/-- Transitivity of the affine action in the stable range, with an elementary transporter. -/
theorem HasStableRangeLE.exists_smul_eq_rowFixingAffineFrameSystem (hR : HasStableRangeLE R s)
    (hp : p + s ≤ Fintype.card m)
    (A B : (rowFixingAffineFrameSystem R m).carrier (p + 1)) :
    ∃ g : columnRowFixingSubgroup R ∅ {(Sum.inr () : m ⊕ Unit)},
      (g : GL (m ⊕ Unit) R) ∈ elementarySubgroup (m ⊕ Unit) R ∧ g • A = B := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin p) ≤ Fintype.card m by simpa using (Nat.le_add_right p s).trans hp)
  obtain ⟨g, hg, h⟩ := hR.exists_smul_eq_standardAffineFrame hp f A
  obtain ⟨g', hg', h'⟩ := hR.exists_smul_eq_standardAffineFrame hp f B
  exact ⟨g'⁻¹ * g, mul_mem (inv_mem hg') hg, by rw [mul_smul, h, ← h', inv_smul_smul]⟩

end TauCeti
