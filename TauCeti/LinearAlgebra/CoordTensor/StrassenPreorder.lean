/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Rank
public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder
public import TauCeti.LinearAlgebra.CoordTensor.BorderRank

/-!
# Restriction of tensors is a Strassen preorder

Coordinate tensors with the direct sum `+`, the Kronecker product `*`, the zero tensor and the
unit tensor satisfy the commutative semiring identities up to the equivalence
`AntisymmRel restrictLE` (`TauCeti.CoordTensor.antisymmRel_restrictLE_add_comm` and its
siblings), and restriction is compatible with both operations. With at least two parties over a
nontrivial commutative semiring, restriction orders the unit tensors `Nat.unaryCast n` as `ℕ`
(`TauCeti.CoordTensor.unaryCast_restrictLE_unaryCast_iff`).

Over a semifield and with at least one party, a tensor `t` that is not a restriction of `0` has a
nonzero, hence invertible, coordinate, so it contains the unit tensor `1`
(`TauCeti.CoordTensor.one_restrictLE_of_isUnit_coeff`). As every tensor `s` is then a restriction
of `Nat.unaryCast (tensorRank s)`, `s` is a restriction of `Nat.unaryCast (tensorRank s) * t`.
Hence, over a semifield and with at least two parties, restriction is a Strassen preorder
(`TauCeti.IsStrassenPreorder`); the rank of `t` for this preorder, the least `r` with `t` a
restriction of `Nat.unaryCast r`, is the tensor rank
(`TauCeti.CoordTensor.abstractRank_restrictLE`).

## Main results

* `TauCeti.CoordTensor.exists_restrictLE_unaryCast_mul`: over a semifield and with at least one
  party, restriction is Archimedean.
* `TauCeti.CoordTensor.isStrassenPreorder_restrictLE`: over a semifield and with at least two
  parties, restriction is a Strassen preorder.
* `TauCeti.CoordTensor.abstractRank_restrictLE`: the rank of a tensor for restriction is its
  tensor rank.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 2.20.
* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, §2.3.
-/

public section

namespace TauCeti

namespace CoordTensor

variable {F ι : Type*}

section Semifield

variable [Semifield F] [Fintype ι] [DecidableEq ι]

/-- Over a semifield and with at least one party, restriction is Archimedean: if `t` is not a
restriction of `0`, every tensor `s` is a restriction of `Nat.unaryCast r * t` for some `r`. -/
theorem exists_restrictLE_unaryCast_mul [Nonempty ι] (s : CoordTensor F ι) {t : CoordTensor F ι}
    (ht : ¬t.restrictLE 0) : ∃ r : ℕ, s.restrictLE (Nat.unaryCast r * t) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (mt restrictLE_zero_iff.2 ht)
  refine ⟨s.tensorRank, ?_⟩
  refine (restrictLE_unaryCast_iff.2 (tensorRank_le_iff.1 le_rfl)).trans <|
    (antisymmRel_restrictLE_one_mul _).2.trans <| (antisymmRel_restrictLE_mul_comm _ _).1.trans ?_
  exact (restrictLE_refl _).mul (one_restrictLE_of_isUnit_coeff hx.isUnit)

/-- **Strassen.** Over a semifield and with at least two parties, restriction of coordinate tensors,
with the direct sum, the Kronecker product and the unit tensors, is a Strassen preorder. -/
theorem isStrassenPreorder_restrictLE [Nontrivial ι] :
    IsStrassenPreorder (restrictLE : CoordTensor F ι → CoordTensor F ι → Prop) where
  refl_le := restrictLE_refl
  trans_le _ _ _ := restrictLE.trans
  add_comm_le s t := (antisymmRel_restrictLE_add_comm s t).1
  add_assoc_equiv := antisymmRel_restrictLE_add_assoc
  zero_add_equiv := antisymmRel_restrictLE_zero_add
  mul_comm_le s t := (antisymmRel_restrictLE_mul_comm s t).1
  mul_assoc_equiv := antisymmRel_restrictLE_mul_assoc
  one_mul_equiv := antisymmRel_restrictLE_one_mul
  zero_mul_equiv := antisymmRel_restrictLE_zero_mul
  mul_add_equiv := antisymmRel_restrictLE_mul_add
  add_right_mono _ _ u h := h.add (restrictLE_refl u)
  mul_right_mono _ _ u h := h.mul (restrictLE_refl u)
  unaryCast_le_iff _ _ := unaryCast_restrictLE_unaryCast_iff
  exists_le_unaryCast_mul s _ ht := exists_restrictLE_unaryCast_mul s ht

end Semifield

section Rank

variable [CommSemiring F] [Fintype ι] [DecidableEq ι]

/-- Over a commutative semiring F, for a finite set ι of parties and a coordinate tensor t, the
abstract rank of t for the restriction preorder equals its tensor rank. Both are the least natural
number r such that t is a restriction of the unit tensor ⟨r⟩. This lets the abstract theory of
asymptotic ranks apply to coordinate tensors. -/
@[simp]
theorem abstractRank_restrictLE (t : CoordTensor F ι) :
    abstractRank restrictLE t = t.tensorRank := by
  rw [abstractRank_def, t.tensorRank_eq_sInf_restrictLE_unaryCast]

end Rank

end CoordTensor

end TauCeti
