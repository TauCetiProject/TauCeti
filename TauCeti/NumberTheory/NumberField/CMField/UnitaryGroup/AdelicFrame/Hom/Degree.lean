/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom

/-!
# Isometries raising a degree on the space of maps

Let `S` and `T` be hermitian spaces with adelic frames over a CM field `E`, with degrees `e` and
`d` on their coordinates, and give the entry `(i, j)` of a map from `S` to `T` the degree
`d i - e j`. If the rational coordinates of adelic isometries `g` of `S` and `h` of `T` differ from
the identity by matrices raising the degree by at least `k ≥ 0`, so do those of the isometry
`x ↦ h x g⁻¹` of `Hom(S, T)`.

## Main results

* `TauCeti.FramedHermitianSpace.raisesDegree_rationalCoords_hom_onHom_fst_sub_one`,
  `TauCeti.FramedHermitianSpace.raisesDegree_rationalCoords_hom_onHom_snd_sub_one`: the isometry
  `x ↦ h x g⁻¹` raises the degree, at the infinite and at the finite places.

## References

Adapted from `New.Grading.hasDegreeGe_ratCoordMatrix_onHom_sub_one` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), which is the
case `k = 1`.
-/

public section

open Matrix NumberField TauCeti.GlobalNumberFields
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {e : n → ℤ} {d : n' → ℤ} {k : ℤ}

/-- At the infinite places, if the rational coordinates of `g` and `h` differ from the identity by
matrices raising the degrees `e` and `d` by at least `k ≥ 0`, those of `x ↦ h x g⁻¹` differ from the
identity by a matrix raising the degree `d i - e j` of the entries by at least `k`. -/
theorem raisesDegree_rationalCoords_hom_onHom_fst_sub_one
    {p : adelicUnitaryGroup E s × adelicUnitaryGroup E s'}
    (hg : RaisesDegree e k ((S.rationalCoords p.1).1 - 1))
    (hh : RaisesDegree d k ((T.rationalCoords p.2).1 - 1)) (hk : 0 ≤ k) :
    RaisesDegree (fun r : n' × n ↦ d r.1 - e r.2) k
      (((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).1 - 1) := by
  rw [rationalCoords_hom_onHom_fst]
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
    hh.kronecker_sub_one (hg.inv_sub_one hk).transpose_sub_one hk

/-- At the finite places, if the rational coordinates of `g` and `h` differ from the identity by
matrices raising the degrees `e` and `d` by at least `k ≥ 0`, those of `x ↦ h x g⁻¹` differ from the
identity by a matrix raising the degree `d i - e j` of the entries by at least `k`. -/
theorem raisesDegree_rationalCoords_hom_onHom_snd_sub_one
    {p : adelicUnitaryGroup E s × adelicUnitaryGroup E s'}
    (hg : RaisesDegree e k ((S.rationalCoords p.1).2 - 1))
    (hh : RaisesDegree d k ((T.rationalCoords p.2).2 - 1)) (hk : 0 ≤ k) :
    RaisesDegree (fun r : n' × n ↦ d r.1 - e r.2) k
      (((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).2 - 1) := by
  rw [rationalCoords_hom_onHom_snd]
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
    hh.kronecker_sub_one (hg.inv_sub_one hk).transpose_sub_one hk

end TauCeti.FramedHermitianSpace
