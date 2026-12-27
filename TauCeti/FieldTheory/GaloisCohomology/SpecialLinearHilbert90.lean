/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.FieldTheory.GaloisCohomology.GeneralLinearHilbert90
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DetSection

/-!
# Hilbert 90 for the special linear group

Let `L/k` be a Galois extension, finite or infinite. Every locally constant cocycle of `Gal(L/k)`
with values in `SL n L` is a coboundary. By Hilbert 90 for `GL n L` the cocycle is split by an
invertible matrix `X`. The determinant of `X` is fixed by `Gal(L/k)`, so it is in `k`, and the
product of `X` with a diagonal matrix over `k` has determinant `1`.

## Main results

* `TauCeti.GaloisDescent.exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle`:
  Hilbert 90 for `SL n L`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1, Corollary to Proposition 3.
-/

public section

namespace TauCeti.GaloisDescent

open Matrix

/-- **Hilbert 90** for the special linear group and a Galois extension `L/k`, finite or infinite.
Every locally constant cocycle of `Gal(L/k)` for the entrywise action on `SL n L` is a
coboundary. -/
theorem exists_mul_map_eq_of_isLocallyConstant_specialLinearGroup_cocycle {k L n : Type*}
    [Field k] [Field L] [Algebra k L] [IsGalois k L] [Fintype n] [DecidableEq n]
    (c : Gal(L/k) → SpecialLinearGroup n L) (hcont : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) =
      c g * SpecialLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) (c h)) :
    ∃ X : SpecialLinearGroup n L, ∀ g,
      c g * SpecialLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) X = X := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, fun g ↦ SpecialLinearGroup.ext _ _ fun i ↦ isEmptyElim i⟩
  have hmap (g : Gal(L/k)) (A : SpecialLinearGroup n L) :
      (SpecialLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) A).toGL =
        GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g) A.toGL := by
    ext i j
    simp
  obtain ⟨X, hX⟩ := exists_mul_map_eq_of_isLocallyConstant_generalLinearGroup_cocycle
    (fun g ↦ (c g).toGL) (hcont.comp _) fun g h ↦ by rw [hc, map_mul, hmap]
  -- The determinant of `X` is fixed by the Galois group, so it comes from a unit of `k`.
  have hdet (g : Gal(L/k)) : g (X.det : L) = X.det := by
    have h := congrArg (fun Y ↦ (GeneralLinearGroup.det Y : L)) (hX g)
    simpa [GeneralLinearGroup.map_det] using h
  obtain ⟨d, hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) _).2 hdet
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact X.det.ne_zero (by rw [← hd, map_zero])
  let i : n := Classical.arbitrary n
  let D : GL n k := GeneralLinearGroup.diagonal (Pi.mulSingle i (Units.mk0 d hd0)⁻¹)
  let Y : GL n L := X * GeneralLinearGroup.map (algebraMap k L) D
  have hY : Y ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup n L →* GL n L).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul,
      GeneralLinearGroup.map_det, det_diagGL_mulSingle, map_inv, mul_inv_eq_one]
    exact Units.ext hd.symm
  obtain ⟨Z, hZ⟩ := hY
  refine ⟨Z, fun g ↦ SpecialLinearGroup.toGL_injective ?_⟩
  have hD : GeneralLinearGroup.map (MulSemiringAction.toRingHom Gal(L/k) L g)
      (GeneralLinearGroup.map (algebraMap k L) D) = GeneralLinearGroup.map (algebraMap k L) D := by
    ext i j
    simp
  rw [map_mul, hmap, hZ, map_mul, hD, ← mul_assoc, hX]

end TauCeti.GaloisDescent
