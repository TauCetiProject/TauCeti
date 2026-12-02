/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Marked ideals: affine cosupport of an ideal sheaf

`IdealSheafData.affineCosupport` cuts out a subset of a scheme by imposing a natural
threshold on `IdealSheafData.stalkOrder`. This is the order condition for the cosupport
of a marked ideal (Bierstone–Milman, *Canonical desingularization in characteristic zero*,
§§4.1–4.2).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- The points where the stalk order of `I` is at least the mark `d`.
The definition also allows the zero mark, which imposes no order condition. -/
def affineCosupport (I : X.IdealSheafData) (d : ℕ) : Set X :=
  {x | (d : ℕ∞) ≤ I.stalkOrder x}

/-- Membership in `I.affineCosupport d` is the stalk order inequality with threshold `d`. -/
@[simp]
theorem mem_affineCosupport_iff (I : X.IdealSheafData) (d : ℕ) (x : X) :
    x ∈ I.affineCosupport d ↔ (d : ℕ∞) ≤ I.stalkOrder x :=
  Iff.rfl

/-- The zero ideal sheaf has full `affineCosupport` at every mark. -/
@[simp]
theorem affineCosupport_bot (d : ℕ) : (⊥ : X.IdealSheafData).affineCosupport d = Set.univ := by
  ext x
  simp only [mem_affineCosupport_iff, stalkOrder_bot, le_top, Set.mem_univ]

/-- Every ideal sheaf has full `affineCosupport` at mark zero. -/
@[simp]
theorem affineCosupport_zero (I : X.IdealSheafData) : I.affineCosupport 0 = Set.univ := by
  ext x
  simp only [mem_affineCosupport_iff, ENat.natCast_zero, zero_le, Set.mem_univ]

/-- The unit ideal sheaf has empty `affineCosupport` at any positive mark `d`. -/
@[simp]
theorem affineCosupport_top {d : ℕ} (hd : 0 < d) :
    (⊤ : X.IdealSheafData).affineCosupport d = ∅ := by
  have hdENat : (0 : ℕ∞) < d := by exact_mod_cast hd
  ext x
  simp only [mem_affineCosupport_iff, stalkOrder_top, not_le.mpr hdENat, Set.mem_empty_iff_false]

end AlgebraicGeometry.Scheme.IdealSheafData
