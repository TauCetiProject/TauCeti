/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.TotalPath

/-!
# Paths in the opposite quiver

A path in the opposite quiver gives a path in the original quiver by reading its arrows in
reverse order. Taking the opposite or unopposite of a path preserves its length and reverses the
order of concatenation. The two operations induce a bijection on indexed paths, exchanging their
source and target. On arrows, passing to the opposite quiver exchanges the arrows leaving a vertex
with those entering it.
-/

public section

universe u v

namespace Quiver.Path

variable {Q : Type u} [Quiver.{v} Q]

/-- Reverse a path, moving its arrows to the opposite quiver. -/
@[simp]
def op {a b : Q} : Path a b → Path (Opposite.op b) (Opposite.op a)
  | .nil => .nil
  | .cons p e => e.op.toPath.comp p.op

/-- Reverse a path of opposite arrows back to the original quiver. -/
@[simp]
def unop {a b : Qᵒᵖ} : Path a b → Path b.unop a.unop
  | .nil => .nil
  | .cons p e => e.unop.toPath.comp p.unop

/-- Taking the opposite of a single-arrow path gives the path of the opposite arrow. -/
@[simp]
theorem op_toPath {a b : Q} (e : a ⟶ b) : e.toPath.op = e.op.toPath := by
  simp [Hom.toPath]

/-- Taking the unopposite of a single-arrow path gives the path of the original arrow. -/
@[simp]
theorem unop_toPath {a b : Qᵒᵖ} (e : a ⟶ b) : e.toPath.unop = e.unop.toPath := by
  simp [Hom.toPath]

/-- Moving a concatenated path to the opposite quiver reverses the order of its factors. -/
@[simp]
theorem op_comp {a b c : Q} (p : Path a b) (q : Path b c) :
    (p.comp q).op = q.op.comp p.op := by
  induction q <;> simp [*]

/-- Moving a concatenated path back to the original quiver reverses the order of its factors. -/
@[simp]
theorem unop_comp {a b c : Qᵒᵖ} (p : Path a b) (q : Path b c) :
    (p.comp q).unop = q.unop.comp p.unop := by
  induction q <;> simp [*]

/-- Moving a path to the opposite quiver and back recovers the original path. -/
@[simp]
theorem unop_op {a b : Q} (p : Path a b) : p.op.unop = p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp [ih]
    -- On arrows, taking the opposite and then the unopposite is definitionally the identity.
    rfl

/-- Moving an opposite path to the original quiver and back recovers the opposite path. -/
@[simp]
theorem op_unop {a b : Qᵒᵖ} (p : Path a b) : p.unop.op = p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp [ih]
    -- On arrows, taking the unopposite and then the opposite is definitionally the identity.
    rfl

/-- Moving a path to the opposite quiver preserves its length. -/
@[simp]
theorem length_op {a b : Q} (p : Path a b) : p.op.length = p.length := by
  induction p <;> simp [*, Nat.add_comm]

/-- Moving a path from the opposite quiver preserves its length. -/
@[simp]
theorem length_unop {a b : Qᵒᵖ} (p : Path a b) : p.unop.length = p.length := by
  induction p <;> simp [*, Nat.add_comm]

end Quiver.Path

namespace TauCeti.Quiver

variable {Q : Type u} [_root_.Quiver.{v} Q]

/-- The bijection between opposite and original indexed paths, with source and target exchanged. -/
def oppositePaths : TotalPath Qᵒᵖ ≃ TotalPath Q where
  toFun p := ⟨p.2.1.unop, p.1.unop, p.2.2.unop⟩
  invFun p := ⟨Opposite.op p.2.1, Opposite.op p.1, p.2.2.op⟩
  left_inv := fun ⟨a, b, p⟩ =>
    congrArg (fun q => (⟨a, b, q⟩ : TotalPath Qᵒᵖ)) p.op_unop
  right_inv := fun ⟨a, b, p⟩ =>
    congrArg (fun q => (⟨a, b, q⟩ : TotalPath Q)) p.unop_op

/-- The indexed path in the original quiver has the reversed path and exchanged endpoints. -/
@[simp]
theorem oppositePaths_apply (p : TotalPath Qᵒᵖ) :
    oppositePaths p = ⟨p.2.1.unop, p.1.unop, p.2.2.unop⟩ :=
  (rfl)

/-- The indexed path in the opposite quiver has the reversed path and exchanged endpoints. -/
@[simp]
theorem oppositePaths_symm_apply (p : TotalPath Q) :
    oppositePaths.symm p = ⟨Opposite.op p.2.1, Opposite.op p.1, p.2.2.op⟩ :=
  (rfl)

/-- The target of the reversed indexed path is the original source. -/
@[simp]
theorem oppositePaths_apply_snd_fst (p : TotalPath Qᵒᵖ) :
    (oppositePaths p).2.1 = p.1.unop :=
  (rfl)

/-- The indexed-path bijection preserves path length. -/
@[simp]
theorem oppositePaths_length (p : TotalPath Qᵒᵖ) :
    (oppositePaths p).2.2.length = p.2.2.length :=
  (congrArg (fun q : TotalPath Q => q.2.2.length) (oppositePaths_apply p)).trans p.2.2.length_unop

/-- The inverse indexed-path bijection preserves path length. -/
@[simp]
theorem oppositePaths_symm_length (p : TotalPath Q) :
    (oppositePaths.symm p).2.2.length = p.2.2.length :=
  (congrArg (fun q : TotalPath Qᵒᵖ => q.2.2.length) (oppositePaths_symm_apply p)).trans
    p.2.2.length_op

/-- Arrows leaving a vertex of the opposite quiver are the original arrows entering it. -/
def outgoingOpEquiv (i : Qᵒᵖ) : (Σ j : Qᵒᵖ, i ⟶ j) ≃ Σ j : Q, j ⟶ i.unop :=
  Opposite.equivToOpposite.symm.sigmaCongr fun _ ↦ _root_.Quiver.Hom.opEquiv.symm

/-- Arrows entering a vertex of the opposite quiver are the original arrows leaving it. -/
def incomingOpEquiv (i : Qᵒᵖ) : (Σ j : Qᵒᵖ, j ⟶ i) ≃ Σ j : Q, i.unop ⟶ j :=
  Opposite.equivToOpposite.symm.sigmaCongr fun _ ↦ _root_.Quiver.Hom.opEquiv.symm

@[simp]
theorem outgoingOpEquiv_apply {i : Qᵒᵖ} (a : Σ j : Qᵒᵖ, i ⟶ j) :
    outgoingOpEquiv i a = ⟨a.1.unop, a.2.unop⟩ :=
  (rfl)

@[simp]
theorem incomingOpEquiv_apply {i : Qᵒᵖ} (a : Σ j : Qᵒᵖ, j ⟶ i) :
    incomingOpEquiv i a = ⟨a.1.unop, a.2.unop⟩ :=
  (rfl)

@[simp]
theorem outgoingOpEquiv_symm_apply {i : Qᵒᵖ} (a : Σ j : Q, j ⟶ i.unop) :
    (outgoingOpEquiv i).symm a = ⟨Opposite.op a.1, a.2.op⟩ :=
  (rfl)

@[simp]
theorem incomingOpEquiv_symm_apply {i : Qᵒᵖ} (a : Σ j : Q, i.unop ⟶ j) :
    (incomingOpEquiv i).symm a = ⟨Opposite.op a.1, a.2.op⟩ :=
  (rfl)

end TauCeti.Quiver
