/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
import Mathlib.Algebra.CharP.Reduced
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.KleinFour
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# `2`-subgroups of `PGL(2, K)` in characteristic two

Let `K` be a field of characteristic two. By Cayley–Hamilton a `2 × 2` matrix `A` satisfies
`A ^ 2 = (trace A) • A + (det A) • 1`. So if `trace A = 0` then `A ^ 2` is scalar, while if
`trace A ≠ 0` then `A` is scalar as soon as `A ^ 2` is, and `A ^ 2` has trace `(trace A) ^ 2 ≠ 0`;
by induction, `A` is scalar as soon as some power `A ^ 2 ^ n` is. Hence
**every element of `PGL(2, K)` whose order is a power of two has order at most two**: `PGL(2, K)`
has no element of order four, so no subgroup isomorphic to the symmetric group `S₄`, and every
`2`-subgroup is an elementary abelian `2`-group. In characteristic two the classes of two
invertible matrices commute only if the matrices do, since a scalar `u` with `u ^ 2 = 1` is `1`.

Over a perfect field, a nontrivial `2`-subgroup fixes a unique projective point, which its
normaliser therefore preserves. By `MonoidHom.eq_bot_of_isPGroup_of_not_hasInvariantLine` in
`ProjGenLinGroup/FixedPoints.lean`, the projective image of a two-dimensional representation
without an invariant line has no nontrivial normal `2`-subgroup. This excludes the alternating
group `A₄`, whose Klein four subgroup is normal, and dihedral groups of order `2 n` with
`n ≠ 0` even, whose rotation of order two is central.

These are the characteristic-two exclusions used in the proof of Khare and Wintenberger's
Lemma 6.1, which combines them with Dickson's classification of the finite subgroups of
`PGL(2, k)`, for `k` an algebraic closure of `𝔽₂`, and with the reducibility of representations
with abelian projective image. Perfectness is needed for the second part: over `K = 𝔽₂(s)` the
representation of `ℤ` sending `1` to `!![0, s; 1, 0]`, whose square is the scalar `s`, has
projective image of order two but no invariant line, since `s` has no square root in `K`.

## Main results

* `Matrix.ProjGenLinGroup.sq_eq_one_of_pow_two_pow_eq_one`: elements of `PGL(2, K)` of
  `2`-power order have order at most two, so `2`-subgroups have exponent two
  (`Matrix.ProjGenLinGroup.sq_eq_one_of_isPGroup`) and are commutative
  (`Matrix.ProjGenLinGroup.commute_of_isPGroup`); `Matrix.ProjGenLinGroup.orderOf_ne_four` and
  `Matrix.ProjGenLinGroup.isEmpty_mulEquiv_perm_fin_four` exclude elements of order four and
  subgroups isomorphic to `S₄`.
* `Matrix.ProjGenLinGroup.commute_of_commute_mk`: lifts of commuting elements of `PGL(2, R)`
  commute.
* `MonoidHom.isEmpty_mulEquiv_alternatingGroup_fin_four`,
  `MonoidHom.isEmpty_mulEquiv_dihedralGroup`: over a perfect field of characteristic two, the
  projective image of a two-dimensional representation without an invariant line is isomorphic
  neither to `A₄` nor to a dihedral group of order `2 n` with `n ≠ 0` even.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), Lemma 6.1 and its proof.
-/

public section

open Matrix

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {K : Type*} [Field K] [CharP K 2]

/-- **In characteristic two, an element of `PGL(2, K)` of `2`-power order has order at most
two.** -/
theorem sq_eq_one_of_pow_two_pow_eq_one {x : PGL(2, K)} {n : ℕ} (hx : x ^ 2 ^ n = 1) :
    x ^ 2 = 1 := by
  -- A traceless lift squares to a scalar; a lift with nonzero trace is itself scalar.
  induction x using ProjGenLinGroup.induction_on with | mk g =>
  by_cases htr : (g : Matrix (Fin 2) (Fin 2) K).trace = 0
  · exact mk_sq_eq_one_of_trace_eq_zero htr
  · rw [← map_pow, mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
      Units.val_pow_eq_pow_val] at hx
    rw [mk_eq_one.2 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
      (mem_range_scalar_of_pow_two_pow_mem_range_scalar_fin_two htr hx)), one_pow]

/-- In characteristic two, every element of a `2`-subgroup of `PGL(2, K)` has order at most two,
so a `2`-subgroup of `PGL(2, K)` is an elementary abelian `2`-group. -/
theorem sq_eq_one_of_isPGroup {Q : Subgroup PGL(2, K)} (hQ : IsPGroup 2 Q) {x : PGL(2, K)}
    (hx : x ∈ Q) : x ^ 2 = 1 := by
  obtain ⟨n, hn⟩ := hQ ⟨x, hx⟩
  exact sq_eq_one_of_pow_two_pow_eq_one (n := n) (by simpa using congrArg Subtype.val hn)

/-- In characteristic two, any two elements of a `2`-subgroup of `PGL(2, K)` commute: they are
their own inverses. -/
theorem commute_of_isPGroup {Q : Subgroup PGL(2, K)} (hQ : IsPGroup 2 Q) {x y : PGL(2, K)}
    (hx : x ∈ Q) (hy : y ∈ Q) : Commute x y := by
  have h2 (q : Q) : orderOf q ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa using sq_eq_one_of_isPGroup hQ q.property))
  exact (Commute.of_orderOf_dvd_two h2 ⟨x, hx⟩ ⟨y, hy⟩).map Q.subtype

/-- In characteristic two, `PGL(2, K)` has no element of order four. -/
theorem orderOf_ne_four (x : PGL(2, K)) : orderOf x ≠ 4 := fun h ↦ by
  have h2 := orderOf_dvd_of_pow_eq_one (sq_eq_one_of_pow_two_pow_eq_one (n := 2)
    (by rw [show 2 ^ 2 = 4 by norm_num, ← h, pow_orderOf_eq_one]))
  rw [h] at h2
  norm_num at h2

/-- In characteristic two, no subgroup of `PGL(2, K)` is isomorphic to the symmetric group `S₄`,
which has an element of order four. -/
theorem isEmpty_mulEquiv_perm_fin_four (H : Subgroup PGL(2, K)) :
    IsEmpty (H ≃* Equiv.Perm (Fin 4)) := by
  refine ⟨fun e ↦ orderOf_ne_four ((e.symm (finRotate 4) : H) : PGL(2, K)) ?_⟩
  rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ← Equiv.Perm.lcm_cycleType]
  simp [cycleType_finRotate]

/-- Over a reduced ring of characteristic two, two invertible `2 × 2` matrices whose classes in
`PGL(2, R)` commute already commute. -/
theorem commute_of_commute_mk {R : Type*} [CommRing R] [IsReduced R] [CharP R 2]
    {a b : GL (Fin 2) R} (h : Commute (mk a) (mk b)) : Commute a b := by
  -- `b * a * u = a * b` for a scalar `u`; taking determinants, `u ^ 2 = 1`, so `u = 1`.
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 (show mk (b * a) = mk (a * b) by
    rw [map_mul, map_mul]
    exact h.eq.symm)
  have hu2 : u ^ 2 = 1 := by
    have hdet := congrArg GeneralLinearGroup.det hu
    rw [map_mul, map_mul, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin,
      mul_comm (GeneralLinearGroup.det b)] at hdet
    exact mul_eq_left.1 hdet
  have hu1 : u = 1 := Units.ext (frobenius_inj R 2 (by
    simpa [frobenius_def] using congrArg Units.val hu2))
  rw [hu1, map_one, mul_one] at hu
  exact hu.symm

end Matrix.ProjGenLinGroup

namespace MonoidHom

variable {G : Type*} [Group G] {K : Type*} [Field K] [CharP K 2] [PerfectRing K 2]
  {ρ : G →* GL (Fin 2) K}

/-- Over a perfect field of characteristic two, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to the alternating group `A₄`: the
Klein four subgroup of `A₄` is a nontrivial normal `2`-subgroup. -/
theorem isEmpty_mulEquiv_alternatingGroup_fin_four (hρ : ¬ ρ.HasInvariantLine) :
    IsEmpty (ρ.projectiveImage ≃* alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have := alternatingGroup.normal_kleinFour h4
  have hcard := alternatingGroup.kleinFour_card_of_card_eq_four h4
  refine isEmpty_mulEquiv_of_isPGroup (p := 2) hρ (N := alternatingGroup.kleinFour (Fin 4))
    (IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num)) fun h ↦ ?_
  rw [h, Subgroup.card_bot] at hcard
  norm_num at hcard

/-- Over a perfect field of characteristic two, the projective image of a two-dimensional
representation without an invariant line is not isomorphic to a dihedral group of order `2 n`
with `n ≠ 0` even: the rotation by a half turn generates a central subgroup of order two. -/
theorem isEmpty_mulEquiv_dihedralGroup (hρ : ¬ ρ.HasInvariantLine) {n : ℕ} (hn : Even n)
    (hn₀ : n ≠ 0) : IsEmpty (ρ.projectiveImage ≃* DihedralGroup n) := by
  obtain ⟨m, rfl⟩ := hn
  have h2m : ((m : ZMod (m + m)) + m) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_self]
  -- The half-turn rotation `r m` is central, nontrivial, and squares to one.
  have hcen : DihedralGroup.r (m : ZMod (m + m)) ∈ Subgroup.center (DihedralGroup (m + m)) := by
    rw [Subgroup.mem_center_iff]
    rintro (i | i)
    · simp only [DihedralGroup.r_mul_r, add_comm]
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
      linear_combination h2m
  have hsq : DihedralGroup.r (m : ZMod (m + m)) ^ 2 = 1 := by
    rw [sq, DihedralGroup.r_mul_r, h2m, DihedralGroup.one_def]
  have hne : DihedralGroup.r (m : ZMod (m + m)) ≠ 1 := by
    rw [DihedralGroup.one_def, Ne, DihedralGroup.r.injEq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hn₀ (by have := Nat.le_of_dvd (by omega) h; omega)
  have := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hcen)
  refine isEmpty_mulEquiv_of_isPGroup (p := 2) hρ
    (N := Subgroup.zpowers (DihedralGroup.r (m : ZMod (m + m)))) (IsPGroup.of_card (n := 1) ?_)
    (by rwa [Ne, Subgroup.zpowers_eq_bot])
  rw [Nat.card_zpowers, orderOf_eq_prime hsq hne, pow_one]

end MonoidHom
