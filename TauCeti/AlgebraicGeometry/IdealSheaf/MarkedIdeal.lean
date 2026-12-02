/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Stalk-order threshold loci of ideal sheaves for marked ideals

`IdealSheafData.cosupport` extends the positive-mark threshold condition of the
ring-level `TauCeti.MarkedIdeal.cosupport` to arbitrary schemes and also allows mark zero.
On an affine chart, `IdealSheafData.stalkOrder_eq_orderAt` identifies the stalk order
with the order of the ideal of sections at the corresponding prime
(cf. Bierstone–Milman, *Canonical desingularization in characteristic zero*, §§4.1–4.2).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- The set of points of `X` where the stalk order of `I` is at least the mark `d`.
The zero mark imposes no order condition. -/
def cosupport (I : X.IdealSheafData) (d : ℕ) : Set X :=
  {x | (d : ℕ∞) ≤ I.stalkOrder x}

/-- Membership in `I.cosupport d` is the stalk order inequality with threshold `d`. -/
@[simp]
theorem mem_cosupport_iff (I : X.IdealSheafData) (d : ℕ) (x : X) :
    x ∈ I.cosupport d ↔ (d : ℕ∞) ≤ I.stalkOrder x :=
  Iff.rfl

/-- Increasing the mark can only shrink the cosupport of an ideal sheaf. -/
theorem cosupport_antitone (I : X.IdealSheafData) : Antitone I.cosupport := by
  intro d e hde x hx
  have hdeENat : (d : ℕ∞) ≤ e := by exact_mod_cast hde
  exact (I.mem_cosupport_iff d x).2 (hdeENat.trans ((I.mem_cosupport_iff e x).1 hx))

/-- Enlarging the ideal sheaf can only shrink its cosupport at a fixed mark. -/
theorem cosupport_anti {I J : X.IdealSheafData} (h : I ≤ J) (d : ℕ) :
    J.cosupport d ⊆ I.cosupport d := by
  intro x hx
  exact (I.mem_cosupport_iff d x).2 (((J.mem_cosupport_iff d x).1 hx).trans (stalkOrder_anti h x))

/-- The cosupport of the sum of two ideal sheaves at a fixed mark is the intersection
of their cosupports at that mark. -/
@[simp]
theorem cosupport_sup (I J : X.IdealSheafData) (d : ℕ) :
    (I ⊔ J).cosupport d = I.cosupport d ∩ J.cosupport d := by
  ext x
  simp only [Set.mem_inter_iff, mem_cosupport_iff, stalkOrder_sup, le_min_iff]

/-- The zero ideal sheaf has full `cosupport` at every mark. -/
@[simp]
theorem cosupport_bot (d : ℕ) : (⊥ : X.IdealSheafData).cosupport d = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, stalkOrder_bot, le_top, Set.mem_univ]

/-- Every ideal sheaf has full `cosupport` at mark zero. -/
@[simp]
theorem cosupport_zero (I : X.IdealSheafData) : I.cosupport 0 = Set.univ := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_zero, zero_le, Set.mem_univ]

/-- At mark one, the cosupport of an ideal sheaf is its support. -/
@[simp]
theorem cosupport_one (I : X.IdealSheafData) : I.cosupport 1 = I.support := by
  ext x
  simp only [mem_cosupport_iff, ENat.natCast_one, one_le_stalkOrder_iff, SetLike.mem_coe]

/-- The unit ideal sheaf has empty `cosupport` at any positive mark `d`. -/
@[simp]
theorem cosupport_top {d : ℕ} (hd : 0 < d) : (⊤ : X.IdealSheafData).cosupport d = ∅ := by
  have hdENat : (0 : ℕ∞) < d := by exact_mod_cast hd
  ext x
  simp only [mem_cosupport_iff, stalkOrder_top, not_le.mpr hdENat, Set.mem_empty_iff_false]

end AlgebraicGeometry.Scheme.IdealSheafData
