/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Point
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover

/-!
# Bifurcations of tori in terms of their twisted determinant signs

In Taubes's count of embedded pseudoholomorphic curves, a square-zero torus `C` with
`Λ = H₁(C; ℤ)` carries a determinant sign `t χ` for its normal operator twisted by each sign
character `χ : Λ → ℤ/2`, and it is weighted by the local series `f_(σ, i)` of the label
`(σ, i) = (t 0, TauCeti.twistIndex t)`: its weight in multiplicity `n` is
`TauCeti.torusWeight (decide (t 0 = 1)) (TauCeti.twistLabel h t) n`. Along a generic path of
almost complex structures, the bifurcations of tori are the changes of one of these signs. This
file states the invariance of the weighted count under such changes directly in terms of the
signs, for the count without points (`TauCeti.configurationCount`) and through points
(`TauCeti.pointConfigurationCount`), deriving the label changes that
`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Basic` and
`TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Point` take as hypotheses.

* **Birth and death of tori.** The untwisted sign `t 0` changes: two tori of the same class whose
  signs differ only at the trivial sign character have the same twist index and opposite
  untwisted signs, so they cancel in every multiplicity
  (`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`,
  `TauCeti.pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero`).
* **Period doubling.** The sign `t κ` of a nonzero sign character `κ` changes, while a torus in
  twice the class, near the double cover of `C` defined by `κ`, appears on one side. If that torus
  carries the signs `TauCeti.coverTwistSign κ.ker t` of this double cover, computed from the signs
  `t` of `C` on the other side, then replacing `C` by the torus with the changed sign together with
  the new torus does not change the count, whether `t κ` goes from `+` to `-` or from `-` to `+`
  (`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`,
  `TauCeti.pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`).
  The identity of local series behind this is
  `TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`, which compares the labels in all
  multiplicities. Equivalently, by `TauCeti.coverTwistSign_ker_update`, the new torus carries the
  signs of the double cover of the torus beside it, with the untwisted sign reversed.
* **Below the double cover.** When the area cutoff is less than the area of the double cover of
  `C`, a change of a twisted sign `t κ` does not change the count, with no torus in twice the class
  (`TauCeti.configurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul`,
  `TauCeti.pointConfigurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul`).

The signs, the classes and compatibility of the candidates, and the description of a bifurcation
as the replacement of one cluster of tori by another, are inputs here; that the cover signs are the
determinant signs of the twisted normal operators of the new torus is an analytic statement not
proved here.

## Main results

* `TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`: birth and death of
  tori.
* `TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`: period
  doubling.
* `TauCeti.configurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul`: a
  twisted sign change below the double cover.
* `TauCeti.pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero`,
  `TauCeti.pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`,
  `TauCeti.pointConfigurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul`:
  the same through points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open Module

namespace TauCeti

variable {ι H P Λ : Type*} [AddCommGroup H] [AddCommGroup Λ] [DecidableEq (Λ →+ ZMod 2)]
  {r : ι → ι → Prop} {cls : ι → H}
  {pts : ι → Finset P} {w : ι → ℕ → ℤ} {s : Set ι} {A : H} {ω : H →+ ℝ}
  {t : (Λ →+ ZMod 2) → SignType}

/-- Reversing a nonzero untwisted sign reverses the determinant sign of the label. -/
private theorem decide_update_zero_neg_eq_one (ht : t 0 ≠ 0) :
    decide (Function.update t 0 (-t 0) 0 = 1) = !decide (t 0 = 1) := by
  rw [Function.update_self]
  generalize t 0 = a at ht
  revert a
  decide

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-! ### Birth and death -/

/-- **Birth and death of tori, in terms of the signs.** Let `c` and `d` be two compatible tori
outside `s` of the same class, with the same compatibility with the candidates of `s`, both with
`H₁` the lattice `Λ` of rank two: `c` with the signs `t`, whose untwisted sign `t 0` is nonzero,
and `d` with the same twisted signs and the opposite untwisted sign. If the candidates have
positive area `ω`, with finitely many of area at most `ω A`, then adding `c` and `d` to `s` does
not change the count in class `A`. -/
theorem configurationCount_insert_insert_of_eq_torusWeight_update_zero (h : finrank ℤ Λ = 2)
    {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c) (hcls : cls d = cls c)
    (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : t 0 ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwd : w d = torusWeight (decide (Function.update t 0 (-t 0) 0 = 1))
      (twistLabel h (Function.update t 0 (-t 0))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c (insert d s)) A = configurationCount r cls w s A := by
  rw [twistLabel_update_zero, decide_update_zero_neg_eq_one ht] at hwd
  exact configurationCount_insert_insert_of_eq_torusWeight_not hc hd hr hcls hcomp hwc hwd hpos
    hfin

/-- **Birth and death of tori through the points, in terms of the signs.** Let `c` and `d` be
two compatible tori outside `s` of the same class, through the same points, with the same
compatibility with the candidates of `s`, both with `H₁` the lattice `Λ` of rank two: `c` with
the signs `t`, whose untwisted sign `t 0` is nonzero, and `d` with the same twisted signs and the
opposite untwisted sign. If the candidates have positive area `ω`, with finitely many of area at
most `ω A`, then adding `c` and `d` to `s` does not change the count through the points in class
`A`. -/
theorem pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero
    (h : finrank ℤ Λ = 2) {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c)
    (hcls : cls d = cls c) (hpts : pts d = pts c)
    (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : t 0 ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwd : w d = torusWeight (decide (Function.update t 0 (-t 0) 0 = 1))
      (twistLabel h (Function.update t 0 (-t 0))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (insert c (insert d s)) A =
      pointConfigurationCount r cls pts w s A := by
  rw [twistLabel_update_zero, decide_update_zero_neg_eq_one ht] at hwd
  exact pointConfigurationCount_insert_insert_of_eq_torusWeight_not hc hd hr hcls hpts hcomp hwc
    hwd hpos hfin

/-! ### Period doubling -/

variable {κ : Λ →+ ZMod 2}

/-- **Period doubling, in terms of the signs.** Let `c` be a torus outside `s` with `H₁` the
lattice `Λ` of rank two and nonzero signs `t`, and let `κ` be a nonzero sign character. Let `c'`
and `d` be compatible tori outside `s`, with the same compatibility with the candidates of `s` as
`c`: `c'` of the class of `c`, with the signs `t` except that `t κ` is reversed, and `d` of twice
that class, with the signs `TauCeti.coverTwistSign κ.ker t` of the double cover of `c` defined by
`κ`. If the candidates have positive area `ω`, with finitely many of area at most `ω A`, then
replacing `c` by `c'` and `d` does not change the count in class `A`. -/
theorem configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign
    (h : finrank ℤ Λ = 2) {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : ∀ χ, t χ ≠ 0) (hκ : κ ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ (-t κ) 0 = 1))
      (twistLabel h (Function.update t κ (-t κ))))
    (hwd : w d = torusWeight (decide (coverTwistSign κ.ker t 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex κ.ker).trans h)
        (coverTwistSign κ.ker t)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact configurationCount_insert_eq_insert_insert_of_torusWeightSeries_eq hc hc' hd hr hcls'
    hclsd hcomp' hcompd hwc hwc' hwd hpos hfin
    (torusWeightSeries_eq_mul_expand_coverTwistSign h ht hκ)

/-- **Period doubling through the points, in terms of the signs.** Let `c` be a torus outside `s`
with `H₁` the lattice `Λ` of rank two and nonzero signs `t`, and let `κ` be a nonzero sign
character. Let `c'` and `d` be compatible tori outside `s`, through the same points as `c` and
with the same compatibility with the candidates of `s`: `c'` of the class of `c`, with the signs
`t` except that `t κ` is reversed, and `d` of twice that class, with the signs
`TauCeti.coverTwistSign κ.ker t` of the double cover of `c` defined by `κ`. If the candidates have
positive area `ω`, with finitely many of area at most `ω A`, then replacing `c` by `c'` and `d`
does not change the count through the points in class `A`. -/
theorem pointConfigurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign
    (h : finrank ℤ Λ = 2) {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hpts' : pts c' = pts c) (hptsd : pts d = pts c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) (ht : ∀ χ, t χ ≠ 0) (hκ : κ ≠ 0)
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ (-t κ) 0 = 1))
      (twistLabel h (Function.update t κ (-t κ))))
    (hwd : w d = torusWeight (decide (coverTwistSign κ.ker t 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex κ.ker).trans h)
        (coverTwistSign κ.ker t)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (insert c s) A =
      pointConfigurationCount r cls pts w (insert c' (insert d s)) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact pointConfigurationCount_insert_eq_insert_insert_of_torusWeightSeries_eq hc hc' hd hr
    hcls' hclsd hpts' hptsd hcomp' hcompd hwc hwc' hwd hpos hfin
    (torusWeightSeries_eq_mul_expand_coverTwistSign h ht hκ)

/-- **Changing a twisted sign below the double cover, in terms of the signs.** Let `c` and `c'` be
tori outside `s` of the same class, with the same compatibility with the candidates of `s`, both
with `H₁` the lattice `Λ` of rank two: `c` with the signs `t`, and `c'` with the signs `t` except
that the sign of a nonzero sign character `κ` is changed to any sign `a`. If the candidates have
positive area `ω`, with finitely many of area at most `ω A`, and `ω A` is less than the area of the
double cover of `c`, then replacing `c` by `c'` does not change the count in class `A`: no torus
in twice the class of `c` enters the count. -/
theorem configurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul
    (h : finrank ℤ Λ = 2) {c c' : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hcls' : cls c' = cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c) (hκ : κ ≠ 0) {a : SignType}
    (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ a 0 = 1))
      (twistLabel h (Function.update t κ a)))
    (hpos : ∀ e ∈ insert c (insert c' s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' s) | ω (cls e) ≤ ω A}.Finite) (hA : ω A < 2 * ω (cls c)) :
    configurationCount r cls w (insert c s) A = configurationCount r cls w (insert c' s) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact configurationCount_insert_eq_insert_of_area_lt_two_mul hc hc' hcls' hcomp' hwc hwc' hpos
    hfin hA

/-- **Changing a twisted sign below the double cover through the points, in terms of the
signs.** Let `c` and `c'` be tori outside `s` of the same class, through the same points, with the
same compatibility with the candidates of `s`, both with `H₁` the lattice `Λ` of rank two: `c`
with the signs `t`, and `c'` with the signs `t` except that the sign of a nonzero sign character
`κ` is changed to any sign `a`. If the candidates have positive area `ω`, with finitely many of
area at most `ω A`, and `ω A` is less than the area of the double cover of `c`, then replacing `c`
by `c'` does not change the count through the points in class `A`. -/
theorem pointConfigurationCount_insert_eq_insert_of_eq_torusWeight_update_of_area_lt_two_mul
    (h : finrank ℤ Λ = 2) {c c' : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hcls' : cls c' = cls c)
    (hpts' : pts c' = pts c) (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c) (hκ : κ ≠ 0)
    {a : SignType} (hwc : w c = torusWeight (decide (t 0 = 1)) (twistLabel h t))
    (hwc' : w c' = torusWeight (decide (Function.update t κ a 0 = 1))
      (twistLabel h (Function.update t κ a)))
    (hpos : ∀ e ∈ insert c (insert c' s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' s) | ω (cls e) ≤ ω A}.Finite) (hA : ω A < 2 * ω (cls c)) :
    pointConfigurationCount r cls pts w (insert c s) A =
      pointConfigurationCount r cls pts w (insert c' s) A := by
  rw [Function.update_of_ne hκ.symm] at hwc'
  exact pointConfigurationCount_insert_eq_insert_of_area_lt_two_mul hc hc' hcls' hpts' hcomp' hwc
    hwc' hpos hfin hA

end TauCeti
