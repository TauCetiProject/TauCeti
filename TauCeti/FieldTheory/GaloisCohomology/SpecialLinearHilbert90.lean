/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.GeneralLinearHilbert90
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Hilbert 90 for the special linear group

Let `L/k` be a field extension, finite or infinite. Every locally constant cocycle of `Gal(L/k)`
with values in `SL n L` is a coboundary. By Hilbert 90 for `GL n L` the cocycle is split by an
invertible matrix `X`. The determinant of `X` is fixed by `Gal(L/k)`, so its inverse is
the determinant of a Galois-invariant diagonal matrix over `L` that corrects `X`.

## Main results

* `TauCeti.GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle`:
  Hilbert 90 for `SL n L`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1, Corollary to Proposition 3.
-/

public section

namespace TauCeti.GaloisDescent

open Matrix

/-- **Hilbert 90** for the special linear group and a field extension `L/k`, finite or infinite.
Every locally constant cocycle of `Gal(L/k)` for the entrywise action on `SL n L` is a
coboundary. -/
theorem exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle {k L n : Type*}
    [Field k] [Field L] [Algebra k L] [Fintype n] [DecidableEq n]
    (c : Gal(L/k) → SpecialLinearGroup n L) (hcont : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) =
      c g * SpecialLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) (c h)) :
    ∃ X : SpecialLinearGroup n L, ∀ g,
      c g * SpecialLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) X = X := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, fun g ↦ SpecialLinearGroup.ext _ _ fun i ↦ isEmptyElim i⟩
  obtain ⟨X, hX⟩ := exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle
    (fun g ↦ (c g).toGL) (hcont.comp _) fun g h ↦ by rw [hc, map_mul, SpecialLinearGroup.toGL_map]
  -- The determinant of `X` is fixed by the Galois group, so its inverse is fixed as well.
  have hdet (g : Gal(L/k)) : g (X : Matrix n n L).det = (X : Matrix n n L).det := by
    have h := congrArg (fun Y ↦ (GeneralLinearGroup.det Y : L)) (hX g)
    simpa [GeneralLinearGroup.map_det] using h
  let i : n := Classical.arbitrary n
  let D : GL n L := GeneralLinearGroup.diagonal (Pi.mulSingle i X.det⁻¹)
  let Y : GL n L := X * D
  have hY : Y ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup n L →* GL n L).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
    simp [Y, D]
  obtain ⟨Z, hZ⟩ := hY
  refine ⟨Z, fun g ↦ SpecialLinearGroup.toGL_injective ?_⟩
  have hD : GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) D = D := by
    let φ := Units.map (MulSemiringAction.toRingHom Gal(L/k) L g : L →* L)
    have hφ : φ X.det = X.det := by
      apply Units.ext
      simpa [φ] using hdet g
    dsimp only [D]
    rw [TauCeti.map_diagGL, ← Pi.mulSingle_op (M := fun _ : n ↦ Lˣ) (N := fun _ ↦ Lˣ)
      (fun _ ↦ φ) (fun _ ↦ map_one φ) i X.det⁻¹, map_inv, hφ]
  simp only [map_mul, SpecialLinearGroup.toGL_map, hZ, Y, hD, ← mul_assoc, hX]

end TauCeti.GaloisDescent
