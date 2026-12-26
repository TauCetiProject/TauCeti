/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Finite-order points of affine groups

A point annihilated by a power prime to the characteristic of its value field is semisimple:
each of its actions is annihilated by the separable polynomial `X ^ n - 1`.
Consequently a unipotent point of such order is the identity. In characteristic zero this
excludes every nonidentity torsion unipotent point, and applies in particular to the image of
a unipotent point in a finite constant quotient.

Conversely, the order of a semisimple point of finite order is nonzero in the value field, because
a point of `p`-power order in characteristic `p` is unipotent.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
* The operator criterion is `Module.End.isSemisimple_of_pow_eq_one`.
-/

public section

namespace TauCeti.HopfAlgebra

universe u v w

variable {k : Type u} {H : Type v} {K : Type w}
variable [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
variable [Field K] [Algebra k K]

/-- A point whose `n`-th power is the identity is semisimple if `n` is nonzero in its
value field. Neither finite type nor reducedness is needed. -/
theorem isSemisimplePoint_of_pow_eq_one {g : WithConv (H →ₐ[k] K)} {n : ℕ}
    (hn : (n : K) ≠ 0) (hg : g ^ n = 1) : IsSemisimplePoint g := by
  rw [isSemisimplePoint_iff_forall_isSemisimple_endOfPoint]
  intro M
  apply Module.End.isSemisimple_of_pow_eq_one hn
  simpa only [map_pow, map_one, Comodule.pointsRepresentation_apply] using
    congrArg (Comodule.pointsRepresentation (R := k) (H := H) (A := K) M) hg

/-- Over a characteristic-zero value field, every finite-order point is semisimple. -/
theorem isSemisimplePoint_of_isOfFinOrder [CharZero K]
    {g : WithConv (H →ₐ[k] K)} (hg : IsOfFinOrder g) : IsSemisimplePoint g :=
  isSemisimplePoint_of_pow_eq_one (Nat.cast_ne_zero.mpr hg.orderOf_pos.ne')
    (pow_orderOf_eq_one g)

/-- The order of a semisimple point of finite order is nonzero in the value field. -/
theorem IsSemisimplePoint.natCast_orderOf_ne_zero {k H K : Type u} [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] [Field K] [Algebra k K] {g : WithConv (H →ₐ[k] K)}
    (hg : IsSemisimplePoint g) (hfin : IsOfFinOrder g) : (orderOf g : K) ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := CharP.exists K
  have hdvd : p ∣ orderOf g := (CharP.cast_eq_zero_iff K p _).mp h0
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right <| by
    rintro rfl
    exact hfin.orderOf_pos.ne' (Nat.eq_zero_of_zero_dvd hdvd)⟩
  -- The power `g ^ (orderOf g / p)` is semisimple and of order `p`, hence unipotent.
  have ho := orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hdvd
  have hone : g ^ (orderOf g / p) = 1 :=
    (hg.pow _).eq_one_of_isUnipotent <| isUnipotentPoint_of_pow_char_pow_eq_one p (n := 1) <| by
      rw [pow_one, orderOf_dvd_iff_pow_eq_one.mp ho.dvd]
  exact (Fact.out : p.Prime).ne_one (by rw [← ho, hone, orderOf_one])

end TauCeti.HopfAlgebra

namespace TauCeti.HopfAlgebra.IsUnipotentPoint

universe u

variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]
variable [Field K] [Algebra k K]

/-- A unipotent point whose `n`-th power is the identity is trivial when `n` is nonzero in
the value field. -/
theorem eq_one_of_pow_eq_one
    {g : WithConv (H →ₐ[k] K)} (hg : IsUnipotentPoint g)
    {n : ℕ} (hn : (n : K) ≠ 0) (hpow : g ^ n = 1) : g = 1 :=
  (isSemisimplePoint_of_pow_eq_one hn hpow).eq_one_of_isUnipotent hg

/-- A unipotent point of finite order over a characteristic-zero value field is the identity. -/
theorem eq_one_of_isOfFinOrder [CharZero K] {g : WithConv (H →ₐ[k] K)}
    (hg : IsUnipotentPoint g) (hfin : IsOfFinOrder g) : g = 1 :=
  (isSemisimplePoint_of_isOfFinOrder hfin).eq_one_of_isUnipotent hg

end TauCeti.HopfAlgebra.IsUnipotentPoint
