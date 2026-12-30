/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Rational
public import TauCeti.LinearAlgebra.RootSystem.Component.HighestRoot

/-!
# The highest root of `GL_n`

For the base `e_i - e_(i+1)` of the diagonal root datum of `GL_(n+1)`, the highest root is
`e_0 - e_n`. The root system of `GL_(n+1)` is empty for `n = 0` and irreducible otherwise. The
result is stated for the highest root of an irreducible component, so it needs no hypothesis on `n`.

## Main results

* `TauCeti.GeneralLinear.coe_componentHighestRoot_diagonalRootBase`: the highest root is
  `e_0 - e_n`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, Plate I.
-/

public section

namespace TauCeti.GeneralLinear

universe u

variable {n : ℕ}

/-- **The highest root of `GL_(n+1)`**: the highest root of every irreducible component of the
diagonal root datum is `e_0 - e_n`. -/
@[simp]
theorem coe_componentHighestRoot_diagonalRootBase
    (C : (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.Component) :
    ((diagonalRootBase.{u} n).rationalBase.componentHighestRoot C).val =
      (.up 0, .up (Fin.last n)) := by
  set θ := (diagonalRootBase.{u} n).rationalBase.componentHighestRoot C with hθ
  have hlt : θ.val.1.down < θ.val.2.down := by
    rw [← diagonalRootBase_isPos_iff, ← RootPairing.Base.isPos_rationalBase_iff]
    exact RootPairing.Base.isPos_componentHighestRoot _ C
  -- A root `e_i - e_j` which is not orthogonal to `θ = e_a - e_b` satisfies `j - i ≤ b - a`.
  have hmax (p : DiagonalRootIndex.{u} (n + 1))
      (hp : (diagonalRootDatum.{u} (n + 1)).rationalRootSystem.pairing p θ ≠ 0) :
      (p.val.2.down : ℤ) - p.val.1.down ≤ θ.val.2.down - θ.val.1.down := by
    have h := (diagonalRootBase.{u} n).rationalBase.root'_le_root'_componentHighestRoot
      (C := C) (x := (diagonalRootDatum.{u} (n + 1)).rationalCoweight fun i ↦ -(i.down : ℤ))
      (fun i hi _ ↦ ?_) ((RootPairing.componentOf_eq_of_pairing_ne_zero hp).trans
        (RootPairing.Base.componentOf_componentHighestRoot _ C))
    · rw [← hθ] at h
      simp only [RootPairing.root'_rationalCoweight, diagonalRootDatum_root'_apply,
        Int.cast_le] at h
      omega
    · rw [RootPairing.Base.support_rationalBase, mem_diagonalRootBase_support] at hi
      obtain ⟨k, rfl⟩ := hi
      simp
  clear_value θ
  obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩ := θ
  dsimp only at hlt hmax ⊢
  have ha : a = 0 := by
    by_contra h0
    have h0 : 0 < a := Fin.pos_iff_ne_zero.2 h0
    have := hmax ⟨(.up 0, .up b), by simpa using (h0.trans hlt).ne⟩
      (by simp [diagonalRootDatum_pairing_apply, h0.ne, (h0.trans hlt).ne, hlt.ne'])
    dsimp only [Fin.val_zero] at this
    rw [Fin.lt_def] at h0
    omega
  have hb : b = Fin.last n := by
    by_contra hn
    have hn : b < Fin.last n := Fin.lt_last_iff_ne_last.2 hn
    have := hmax ⟨(.up a, .up (Fin.last n)), by simpa using (hlt.trans hn).ne⟩
      (by simp [diagonalRootDatum_pairing_apply, hn.ne', (hlt.trans hn).ne', hlt.ne])
    dsimp only at this
    rw [Fin.lt_def] at hn
    omega
  rw [ha, hb]

end TauCeti.GeneralLinear
