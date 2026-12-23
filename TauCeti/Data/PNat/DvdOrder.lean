/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Directed

/-!
# The divisibility order on the positive integers

The type `TauCeti.PNatDvd` is a copy of the positive integers `ℕ+` ordered by divisibility:
`m ≤ n` exactly when `m ∣ n`. It is a directed partial order, since `m` and `n` both divide
`m * n`, so it can index direct limits; for instance the colimit of a ring along an action of
`ℕ+` by ring endomorphisms (`MonoidHom.PNatColimit`) is indexed by it.

## Main definitions

* `TauCeti.PNatDvd`: the positive integers ordered by divisibility.
-/

public section

namespace TauCeti

/-- The positive integers ordered by divisibility: `m ≤ n` exactly when `m ∣ n`. -/
@[ext]
structure PNatDvd where
  /-- The positive integer `n`, as an element of `PNatDvd`. -/
  ofPNat ::
  /-- The underlying positive integer. -/
  toPNat : ℕ+

namespace PNatDvd

instance : PartialOrder PNatDvd where
  le m n := m.toPNat ∣ n.toPNat
  le_refl m := dvd_refl m.toPNat
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := PNatDvd.ext (PNat.dvd_antisymm h h')

theorem le_def {m n : PNatDvd} : m ≤ n ↔ m.toPNat ∣ n.toPNat :=
  Iff.rfl

@[simp]
theorem ofPNat_le_ofPNat {m n : ℕ+} : ofPNat m ≤ ofPNat n ↔ m ∣ n :=
  Iff.rfl

instance : IsDirectedOrder PNatDvd :=
  ⟨fun m n ↦ ⟨ofPNat (m.toPNat * n.toPNat), dvd_mul_right _ _, dvd_mul_left _ _⟩⟩

instance : Inhabited PNatDvd :=
  ⟨ofPNat 1⟩

end PNatDvd

end TauCeti
