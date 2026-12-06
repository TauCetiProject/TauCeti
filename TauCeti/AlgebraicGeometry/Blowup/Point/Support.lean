/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.Transform
public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.IdealSheaf.FiniteLength
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# The support of an ideal transform at a regular surface point

Let `I` be an ideal sheaf cosupported at a closed point `p` whose local ring is regular of
dimension two. Blowing up `p` and dividing the total transform by the exceptional divisor to the
order of `I` leaves an ideal cosupported at finitely many closed regular points of local
dimension two. At each such point the colength strictly decreases, so these points are eligible
centres for the next quadratic transformation.

The colength estimate is `length_quotient_stalkIdeal_blowupTransform_lt`. Finite colength at every
stalk makes the transform's closed subscheme locally Artinian. Its support lies in the fibre over
`p` and is quasi-compact, hence finite. The exceptional fibre is a projective line; quotienting by
its Cartier equation computes the ambient local dimension at its closed points.

## References

* O. Zariski, *Polynomial ideals defined by infinitely near base points*, Amer. J. Math. 60
  (1938), 151–204.
* C. Huneke, I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, Chapter 14.
* The Stacks Project, Lemma 54.3.1 (Tag 0AGQ), the exceptional projective line.
-/

public section

open IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {p : X}
variable [IsRegularLocalRing (X.presheaf.stalk p)]
variable (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
variable {I : X.IdealSheafData} {r : ℕ}
variable (hI : (I.support : Set X) ⊆ {p})
variable (hr' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (r + 1))

include hdim hI hr'

/-- The transform of an ideal cosupported at a regular surface point, taken to an exponent at least
its order there, cuts out a locally Artinian subscheme of the point blowup. -/
theorem isLocallyArtinian_subscheme_blowupTransform :
    IsLocallyArtinian
      ((vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupTransform I r).subscheme := by
  classical
  let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  have := LocallyOfFiniteType.isLocallyNoetherian (P.blowupTransform I r).subschemeι
  apply isLocallyArtinian_subscheme_of_length_stalkIdeal_lt_top
  intro z hz
  have hzp : P.blowupToBase z = p := hI ((P.support_blowupTransform_le I r) hz)
  have hpI : P.blowupToBase z ∈ I.support := (P.support_blowupTransform_le I r) hz
  rw [hzp] at hpI
  have hp : IsClosed ({p} : Set X) := by
    have heq : (I.support : Set X) = {p} :=
      Set.Subset.antisymm hI (Set.singleton_subset_iff.mpr hpI)
    exact heq ▸ I.support.isClosed
  -- Choose the actual order; the requested exponent may be larger.
  have hex : ∃ d : ℕ, ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (d + 1) := ⟨r, hr'⟩
  let d := Nat.find hex
  have hd' : ¬ I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ (d + 1) := Nat.find_spec hex
  have hd0 : d ≠ 0 := by
    intro hd0
    apply hd'
    simpa only [hd0, zero_add, pow_one] using
      IsLocalRing.le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top p).mp hpI)
  have hd : I.stalkIdeal p ≤ maximalIdeal (X.presheaf.stalk p) ^ d := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    have hnlt : n < Nat.find hex := by omega
    have h := Nat.find_min hex hnlt
    simpa only [not_not, hn, Nat.succ_eq_add_one] using h
  have hId := (le_vanishingIdeal_closure_singleton_pow_iff hp).mpr hd
  obtain ⟨s, hs⟩ := I.exists_maximalIdeal_pow_le_stalkIdeal_of_support_subset_singleton hI
  have hfin := Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_quotient_maximalIdeal_pow
    (A := X.presheaf.stalk p) s)
  have hdrop := length_quotient_stalkIdeal_blowupTransform_lt hdim hId hd0 hs hd' hzp
  have hmono := stalkIdeal_mono (P.blowupTransform_mono I (Nat.find_min' hex hr')) z
  exact (TauCeti.length_quotient_anti hmono).trans_lt
    (hdrop.trans ((TauCeti.length_quotient_anti hs).trans_lt hfin.lt_top))

/-- The transform, at an exponent at least the order of an ideal cosupported at a regular
surface point, is cosupported at finitely many points of the point blowup. -/
theorem finite_support_blowupTransform :
    (((vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupTransform I r).support :
      Set (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup).Finite := by
  let P := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  let J := P.blowupTransform I r
  have : IsLocallyArtinian J.subscheme :=
    isLocallyArtinian_subscheme_blowupTransform hdim hI hr'
  apply J.finite_support_of_isLocallyArtinian
  obtain ⟨U, -, hpU, hc⟩ := P.blowupToBase.exists_isOpen_mem_isCompact_preimage p
  exact hc.of_isClosed_subset J.support.isClosed fun z hz ↦ by
    have hzp : P.blowupToBase z = p := hI ((P.support_blowupTransform_le I r) hz)
    simpa only [Set.mem_preimage, hzp] using hpU

/-- Every point left in the transform's support is a closed point of the point blowup. -/
theorem isClosed_singleton_of_mem_support_blowupTransform
    {z : (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup}
    (hz : z ∈ ((vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupTransform I r).support) :
    IsClosed ({z} : Set (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup) := by
  have := isLocallyArtinian_subscheme_blowupTransform hdim hI hr'
  exact isClosed_singleton_of_isLocallyArtinian _ hz

/-- Points in the transform's support have local dimension two. Together with regularity of the
point blowup, this permits the local colength estimate to be applied again at each of them. -/
theorem ringKrullDim_stalk_eq_two_of_mem_support_blowupTransform
    {z : (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup}
    (hz : z ∈ ((vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupTransform I r).support) :
    ringKrullDim
      ((vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowup.presheaf.stalk z) = 2 := by
  have hzclosed := isClosed_singleton_of_mem_support_blowupTransform hdim hI hr' hz
  have hzp : (vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩).blowupToBase z = p :=
    hI (((vanishingIdeal ⟨closure {p}, isClosed_closure⟩).support_blowupTransform_le I r) hz)
  revert z
  rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p]
  intro z _ hzclosed hzp
  exact ringKrullDim_stalk_blowup_eq_two_of_isClosed hdim hzclosed hzp

end AlgebraicGeometry.Scheme.IdealSheafData
