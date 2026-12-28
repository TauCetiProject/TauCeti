/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint

/-!
# Two-primary torsion of `y² = x³ - x` when `2` is a nonsquare

The Legendre curve `y² = x (x - 1) (x + 1) = x³ - x` has the three points of order two `(0, 0)`,
`(1, 0)` and `(-1, 0)`. Over a field `K` in which `2` is not a square (so `2 ≠ 0`), the halving
criterion `TauCeti.scaledLegendre_halving_iff_squares` shows that `(1, 0)` and `(-1, 0)` are never
twice a point, and that `(0, 0)` is twice a point exactly when `-1` is a square. A half `(x, y)`
of `(0, 0)` has `x² = -1` (`TauCeti.two_nsmul_some_eq_scaledLegendreRootPoint_zero_iff`). Such an
`x` is not a square: if `x = s²`, then `(s - s³)² = s² - 2 x² + x³ = 2`. So no half of `(0, 0)` is
itself twice a point, and the curve has no point of order eight over `K`.

Over a finite field `F` with `q ≡ 5 mod 8` elements, `-1` is a square and `2` is not. Then
exactly two points killed by `2`, namely `0` and `(0, 0)`, are doubles of points killed by `4`, so
`8` points are killed by `4`. The points of the form `4 • P` are odd in number, since one of
order two would be `4 • P` for a point `P` of order eight. Hence the number of points of
`y² = x³ - x` over `F` is `8` times an odd number: its `2`-adic valuation is exactly `3`.

## Main results

* `TauCeti.exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff`: when `2` is a nonsquare, the
  only point of order two of `y² = x (x - 1) (x + 1)` that can be twice a point is `(0, 0)`, and
  it is one exactly when `-1` is a square.
* `TauCeti.CurveX3SubX.two_nsmul_ne_pointOne`: when `2` is a nonsquare, the point `(1, 0)` of
  `y² = x³ - x` is not twice a point.
* `TauCeti.four_nsmul_eq_zero_of_eight_nsmul_eq_zero_legendre_neg_one`: when `2` is a nonsquare,
  every point of `y² = x³ - x` killed by `8` is killed by `4`.
* `TauCeti.addOrderOf_ne_eight_legendre_neg_one`: when `2` is a nonsquare, `y² = x³ - x` has no
  point of order eight.
* `TauCeti.multiplicity_two_pointCount_legendre_neg_one`: over a finite field with `q ≡ 5 mod 8`
  elements, the number of points of `y² = x³ - x`, the point at infinity included, has `2`-adic
  valuation `3`.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), 355–392, §6, Lemma 6.5 and its proof, for prime fields. The
  argument here bounds the halves of `(0, 0)` through their first coordinate rather than through
  an explicit half.
-/

public section

namespace TauCeti

open WeierstrassCurve WeierstrassCurve.Affine

section Field

variable {K : Type*} [Field K]

/-- The equation `y² = x (x - 1) (x + 1)` is elliptic when `2` is not a square. -/
private theorem isElliptic_scaledLegendre_neg_one (h2 : ¬IsSquare (2 : K)) :
    (scaledLegendre (1 : K) (-1)).IsElliptic :=
  (isElliptic_scaledLegendre_iff_ne_zero _ _ (ne_zero_of_not_isSquare h2)).mpr
    ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero,
      neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)⟩

variable [DecidableEq K]

/-- **Which points of order two are doubles.** Over a field in which `2` is not a square, the
points `(1, 0)` and `(-1, 0)` of `y² = x (x - 1) (x + 1)` are not twice a point, and `(0, 0)` is
twice a point exactly when `-1` is a square. -/
theorem exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff (h2 : ¬IsSquare (2 : K))
    (j : Fin 3) :
    (∃ Q : (scaledLegendre (1 : K) (-1)).toAffine.Point,
      2 • Q = scaledLegendreRootPoint one_ne_zero (neg_ne_zero.mpr one_ne_zero)
        (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) j) ↔
      j = 0 ∧ IsSquare (-1 : K) := by
  have := isElliptic_scaledLegendre_neg_one h2
  rw [scaledLegendreRootPoint_eq_some, scaledLegendre_halving_iff_squares]
  fin_cases j
  · simp
  · simpa [one_add_one_eq_two] using h2
  · simp only [Fin.reduceFinMk, Matrix.cons_val, one_mul, sub_self, IsSquare.zero, and_true,
      Fin.reduceEq, false_and, iff_false, not_and]
    intro h₁ h₂
    exact h2 (by simpa [show (-1 - 1 : K) / -1 = 2 by ring] using h₂.div h₁)

/-- Over a field in which `2` is not a square, the point `(1, 0)` of `y² = x³ - x` is not twice a
point. -/
theorem CurveX3SubX.two_nsmul_ne_pointOne [NeZero (2 : K)] (h2 : ¬IsSquare (2 : K))
    (P : (CurveX3SubX.curve K).toAffine.Point) : 2 • P ≠ CurveX3SubX.pointOne K := by
  have h : (CurveX3SubX.curve K).toAffine.Nonsingular 1 0 :=
    equation_iff_nonsingular.1 ((CurveX3SubX.equation_iff 1 0).2 (by simp))
  rw [CurveX3SubX.pointOne_eq_some h]
  revert P h
  rw [← legendre_neg_one, ← scaledLegendre_one]
  intro P h hP
  simpa using (exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff h2 1).1
    ⟨P, by simpa [scaledLegendreRootPoint_eq_some] using hP⟩

/-- Over a field in which `2` is not a square, no half of `(0, 0)` on `y² = x (x - 1) (x + 1)` is
itself twice a point. -/
private theorem not_exists_two_nsmul_eq_of_two_nsmul_eq_scaledLegendreRootPoint_zero
    (h2 : ¬IsSquare (2 : K)) {Q : (scaledLegendre (1 : K) (-1)).toAffine.Point}
    (hQ : 2 • Q = scaledLegendreRootPoint one_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) 0) : ¬∃ P, 2 • P = Q := by
  have := isElliptic_scaledLegendre_neg_one h2
  rintro ⟨P, rfl⟩
  rcases h : 2 • P with _ | ⟨x, y, hxy⟩
  · rw [h] at hQ
    exact scaledLegendreRootPoint_ne_zero _ _ _ 0 (hQ.symm.trans (smul_zero 2))
  rw [h, two_nsmul_some_eq_scaledLegendreRootPoint_zero_iff] at hQ
  -- The half `(x, y)` has `x² = -1`, and `x = s²` would give `(s - s³)² = 2`.
  obtain ⟨s, rfl⟩ := ((scaledLegendre_halving_iff_squares hxy).mp ⟨P, h⟩).1
  exact h2 ⟨s - s ^ 3, by linear_combination (-(s * s) + 2) * hQ⟩

/-- Over a field in which `2` is not a square, every point of `y² = x³ - x` killed by `8` is killed
by `4`. -/
theorem four_nsmul_eq_zero_of_eight_nsmul_eq_zero_legendre_neg_one (h2 : ¬IsSquare (2 : K))
    (P : (legendre (-1 : K)).toAffine.Point) (h8 : 8 • P = 0) : 4 • P = 0 := by
  revert P
  rw [← scaledLegendre_one]
  intro P h8
  by_contra h4
  have h44 : 4 • P = 2 • 2 • P := by rw [smul_smul]; rfl
  -- `4 • P` is a point of order two that is a double, so it is `(0, 0)`; then `2 • P` is a half
  -- of `(0, 0)` that is itself a double.
  obtain ⟨j, hj⟩ := ((two_nsmul_eq_zero_iff_scaledLegendre one_ne_zero _
    (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) (ne_zero_of_not_isSquare h2) _).mp
      (by rwa [smul_smul])).resolve_left h4
  obtain ⟨rfl, -⟩ := (exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff h2 j).mp
    ⟨2 • P, h44.symm.trans hj.symm⟩
  exact not_exists_two_nsmul_eq_of_two_nsmul_eq_scaledLegendreRootPoint_zero h2
    (h44.symm.trans hj.symm) ⟨P, rfl⟩

/-- **No point of order eight.** Over a field in which `2` is not a square, the curve
`y² = x³ - x` has no point of order eight. -/
theorem addOrderOf_ne_eight_legendre_neg_one (h2 : ¬IsSquare (2 : K))
    (P : (legendre (-1 : K)).toAffine.Point) : addOrderOf P ≠ 8 := by
  intro hP
  have := addOrderOf_dvd_of_nsmul_eq_zero
    (four_nsmul_eq_zero_of_eight_nsmul_eq_zero_legendre_neg_one h2 P
      (hP ▸ addOrderOf_nsmul_eq_zero P))
  rw [hP] at this
  norm_num at this

/-- Over a field in which `-1` is a square and `2` is not, the points of `y² = x (x - 1) (x + 1)`
that are twice a point killed by `4` are `0` and `(0, 0)`. -/
private theorem card_range_two_nsmul_ker_four (h1 : IsSquare (-1 : K)) (h2 : ¬IsSquare (2 : K)) :
    Nat.card ((nsmulAddMonoidHom (α := (scaledLegendre (1 : K) (-1)).toAffine.Point) 2).comp
      (nsmulAddMonoidHom 4).ker.subtype).range = 2 := by
  set T₀ := scaledLegendreRootPoint one_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) 0
  suffices h : (((nsmulAddMonoidHom (α := (scaledLegendre (1 : K) (-1)).toAffine.Point) 2).comp
      (nsmulAddMonoidHom 4).ker.subtype).range : Set _) = {0, T₀} by
    rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq,
      Set.ncard_pair (scaledLegendreRootPoint_ne_zero _ _ _ 0).symm]
  ext T
  simp only [SetLike.mem_coe, AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
    AddSubgroup.coe_subtype, nsmulAddMonoidHom_apply, Subtype.exists, AddMonoidHom.mem_ker,
    exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, hP4, rfl⟩
    rcases (two_nsmul_eq_zero_iff_scaledLegendre one_ne_zero _
      (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) (ne_zero_of_not_isSquare h2)
        (2 • P)).mp
        (by rwa [smul_smul]) with h | ⟨j, hj⟩
    · exact .inl h
    obtain ⟨rfl, -⟩ := (exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff h2 j).mp
      ⟨P, hj.symm⟩
    exact .inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, smul_zero 4, smul_zero 2⟩
    obtain ⟨P, hP⟩ := (exists_two_nsmul_eq_scaledLegendreRootPoint_neg_one_iff h2 0).mpr
      ⟨rfl, h1⟩
    refine ⟨P, ?_, hP⟩
    rw [show 4 = 2 * 2 from rfl, mul_nsmul, hP, two_nsmul_scaledLegendreRootPoint]

/-- Over a field in which `-1` is a square and `2` is not, exactly `8` points of
`y² = x (x - 1) (x + 1)` are killed by `4`. -/
private theorem card_ker_nsmul_four (h1 : IsSquare (-1 : K)) (h2 : ¬IsSquare (2 : K)) :
    Nat.card (nsmulAddMonoidHom (α := (scaledLegendre (1 : K) (-1)).toAffine.Point) 4).ker =
      8 := by
  set A := (nsmulAddMonoidHom (α := (scaledLegendre (1 : K) (-1)).toAffine.Point) 4).ker
  set ψ := (nsmulAddMonoidHom (α := (scaledLegendre (1 : K) (-1)).toAffine.Point) 2).comp A.subtype
  -- Doubling maps the points killed by `4` onto `{0, (0, 0)}`, with kernel the points killed
  -- by `2`.
  have hker : ψ.ker.map A.subtype = (nsmulAddMonoidHom 2).ker := by
    ext P
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
      Function.comp_apply, AddSubgroup.coe_subtype, nsmulAddMonoidHom_apply, Subtype.exists,
      exists_and_right, exists_eq_right, ψ, A]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rw [show 4 = 2 * 2 from rfl, mul_nsmul, h, smul_zero]
  rw [← AddSubgroup.card_ker_mul_card_range ψ, card_range_two_nsmul_ker_four h1 h2,
    ← AddSubgroup.card_map_of_injective A.subtype_injective, hker,
    card_ker_nsmul_two_scaledLegendre one_ne_zero (neg_ne_zero.mpr one_ne_zero)
      (neg_one_ne_one_of_two_ne_zero (ne_zero_of_not_isSquare h2)) (ne_zero_of_not_isSquare h2)]

end Field

section Finite

variable {F : Type*} [Field F] [Finite F]

/-- **The exact two-part of the point count of `y² = x³ - x`.** Over a finite field with
`q ≡ 5 mod 8` elements, the number of points of `y² = x³ - x`, the point at infinity included, is
`8` times an odd number: its `2`-adic valuation is `3`. -/
theorem multiplicity_two_pointCount_legendre_neg_one (hF : Nat.card F % 8 = 5) :
    multiplicity 2 (legendre (-1 : F)).pointCount = 3 := by
  classical
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  have h1 : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have h2 : ¬IsSquare (2 : F) := fun h ↦ (FiniteField.isSquare_two_iff.mp h).2 hF
  -- The points of the form `4 • P` are odd in number: one of order two would be `4 • P` for a
  -- point `P` of order eight.
  have hodd : ¬2 ∣ Nat.card
      (nsmulAddMonoidHom (α := (legendre (-1 : F)).toAffine.Point) 4).range := by
    intro h
    obtain ⟨⟨T, P, hP⟩, hT⟩ := exists_prime_addOrderOf_dvd_card' 2 h
    replace hT : addOrderOf T = 2 := by rwa [← AddSubgroup.addOrderOf_coe] at hT
    rw [nsmulAddMonoidHom_apply] at hP
    subst hP
    have h8 : 8 • P = 0 := by
      rw [show 8 = 2 * 4 from rfl, mul_nsmul', ← hT, addOrderOf_nsmul_eq_zero]
    rw [four_nsmul_eq_zero_of_eight_nsmul_eq_zero_legendre_neg_one h2 P h8, addOrderOf_zero] at hT
    exact absurd hT (by norm_num)
  revert hodd
  rw [← scaledLegendre_one]
  intro hodd
  have := isElliptic_scaledLegendre_neg_one h2
  rw [pointCount_eq_card_point, ← AddSubgroup.card_ker_mul_card_range (nsmulAddMonoidHom 4),
    card_ker_nsmul_four h1 h2]
  rw [Nat.multiplicity_mul (by norm_num) Nat.card_pos.ne', multiplicity_eq_zero_of_not_dvd hodd,
    show 8 = 2 ^ 3 from rfl, Nat.multiplicity_prime_pow]

end Finite

end TauCeti
