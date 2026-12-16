/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
public import TauCeti.Algebra.AddCircle
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Unit-square criterion for cyclic pairings

Two pairings presented on `ZMod m` by `cxy / m` and `dxy / m` are isometric exactly
when their coefficients differ by a unit square. The modulus is arbitrary, so the
criterion includes mixed-prime orders and degenerate pairings, and reduces cyclic
pairing classification to arithmetic in the residue ring.

The proof adapts the generator and unit argument of
`TauCeti.FiniteQuadraticModule.nonempty_isometry_dyadicCyclic_iff` in
`TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Classification`.
-/

public section

namespace TauCeti.FiniteBilinearModule

universe u v

/-- Pairings with cyclic presentations of the same order are isometric exactly when
their coefficients differ by a unit square. The presentations may have any finite
order, and neither pairing is required to be nondegenerate. -/
theorem nonempty_isometry_iff_exists_unit_sq (A : FiniteBilinearModule.{u})
    (B : FiniteBilinearModule.{v}) {m : ℕ}
    (eA : ZMod m ≃+ A) (eB : ZMod m ≃+ B) (c d : ZMod m)
    (hA : ∀ x y, A.pairing (eA x) (eA y) = ZMod.toRatAddCircle m (c * x * y))
    (hB : ∀ x y, B.pairing (eB x) (eB y) = ZMod.toRatAddCircle m (d * x * y)) :
    Nonempty (Isometry A B) ↔ ∃ u : (ZMod m)ˣ, c = d * (u : ZMod m) ^ 2 := by
  have : Finite (ZMod m) := Finite.of_injective eA eA.injective
  have : NeZero m := ⟨by rintro rfl; exact not_finite (ZMod 0)⟩
  constructor
  · rintro ⟨f⟩
    let e := (eA.trans f.toAddEquiv).trans eB.symm
    let u : (ZMod m)ˣ := ((ZMod.AddAutEquivUnits m) e).toMul
    have hu : (u : ZMod m) = e 1 := by
      simp [u, ZMod.AddAutEquivUnits_apply]
    have h := f.map_pairing (eA 1) (eA 1)
    have he : f (eA 1) = eB (e 1) := by simp [e]
    rw [he, hB, hA] at h
    exact ⟨u, by simpa [hu, pow_two, mul_assoc] using
      (ZMod.toRatAddCircle_injective m h).symm⟩
  · rintro ⟨u, hu⟩
    let e := (eA.symm.trans (AddAut.mulRight u)).trans eB
    refine ⟨{ toAddEquiv := e, map_pairing' := ?_ }⟩
    intro x y
    obtain ⟨x, rfl⟩ := eA.surjective x
    obtain ⟨y, rfl⟩ := eA.surjective y
    simp only [e, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, AddAut.mulRight_apply]
    rw [hB, hA]
    congr 1
    rw [hu]
    ring

end TauCeti.FiniteBilinearModule
