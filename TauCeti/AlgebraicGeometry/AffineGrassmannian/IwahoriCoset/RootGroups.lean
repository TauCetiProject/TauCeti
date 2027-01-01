/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.ClosedSubgroup
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Polynomial
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RootGroups.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Real root elements in Iwahori subgroups

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
with root groups `x_i : 𝔾ₐ → G`, and let `B` be a closed subgroup of `G`. The subgroups `I_form` of
`G(R⸨t⸩)` and `I_poly` of `G(R[t, t⁻¹])` are the images of the preimages of `B(R)` under evaluation
at `t = 0` on `G(R⟦t⟧)` and `G(R[t])`. For a Borel subgroup `B` they are the formal and the
polynomial Iwahori subgroup.

This file determines which points of the root groups lie in these subgroups. The point `x_i(a)` lies
in `I_form`, or in `I_poly`, exactly when `a` has no terms of negative exponent and `x_i(a₀)` lies
in `B(R)`, for the constant term `a₀` of `a`. In particular, for the real root elements `x_i(u tⁿ)`
with `u ≠ 0`:

* if `α_i` is a positive root of `B`, then `x_i(u tⁿ)` lies in the Iwahori subgroup exactly when
  `n ≥ 0`;
* if `α_i` is not a positive root of `B`, then `x_i(u tⁿ)` lies in the Iwahori subgroup exactly when
  `n ≥ 1`.

So the real root elements in the Iwahori subgroup are those of the positive affine roots. This is
proved for every closed subgroup `B` over a field `k` of characteristic zero and every commutative
`k`-algebra `R`, where `α_i` is positive if its root space lies in `Lie B`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_iwahoriLoopSubgroup_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_polynomialIwahoriLoopSubgroup_iff`: the
  points `x_i(a)` in `I_form` and `I_poly`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_single_mem_iwahoriLoopSubgroup_iff_isPositiveRoot`
  and
  `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_C_mul_T_mem_polynomialIwahoriLoopSubgroup_iff_isPositiveRoot`:
  the bounds on `n` for a closed subgroup in characteristic zero.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.4.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.AffineGrassmannian
open scoped LaurentPolynomial LaurentSeries Polynomial PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w w'

namespace TauCeti

namespace SplitMaximalTorus.RootGroups

section CommRing

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) (B : HopfIdeal k H) (i : ι)

/-- **The root groups in the formal Iwahori subgroup.** For a Laurent series `a`, the loop `x_i(a)`
reduces into `B(R)` at `t = 0` exactly when `a` is a power series and `x_i(a₀)` lies in `B(R)`. -/
theorem rootPoints_mem_iwahoriLoopSubgroup_iff (R : CommAlgCat.{u} k) (a : R⸨X⸩) :
    dsimp% D.rootPoints i (.ofAdd a) ∈ iwahoriLoopSubgroup H B R ↔
      (∀ n < 0, a.coeff n = 0) ∧
        D.rootPoints i (.ofAdd (a.coeff 0)) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  -- `I_form` is the image of the preimage of `B(R)` under the injection `R⟦X⟧ → R⸨X⸩`.
  -- The values of the loop functors at `R` are by definition groups of algebra homomorphisms out of
  -- `H`, where the root groups live. Rewriting does not unfold this.
  refine ((mem_iwahoriLoopSubgroup_iff H B R _).trans (Subgroup.mem_map
    (f := ((positiveLoopToLoop k H).app R).hom)).symm).trans ?_
  rw [positiveLoopToLoop_app_hom]
  refine (D.rootPoints_mem_map_mapValue_iff (A := R⟦X⟧) (B := R⸨X⸩)
    (φ := HahnSeries.ofPowerSeriesAlg ℤ k)
    (by simpa only [HahnSeries.coe_ofPowerSeriesAlg] using HahnSeries.ofPowerSeries_injective)
      i).trans ?_
  rw [← LaurentSeries.mem_range_ofPowerSeries_iff, HahnSeries.coe_ofPowerSeriesAlg, Set.mem_range,
    ← exists_and_right]
  refine exists_congr fun f ↦ and_congr_right ?_
  rintro rfl
  rw [rootPoints_mem_positiveLoopPreimage_iff, ← Nat.cast_zero,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  -- The algebra `R` is definitionally equal to `CommAlgCat.of k R`.
  exact Iff.rfl

/-- **The root groups in the polynomial Iwahori subgroup.** For a Laurent polynomial `a`, the loop
`x_i(a)` lies in `I_poly` exactly when `a` is a polynomial and `x_i(a₀)` lies in `B(R)`. -/
theorem rootPoints_mem_polynomialIwahoriLoopSubgroup_iff (R : CommAlgCat.{w'} k) (a : R[T;T⁻¹]) :
    dsimp% D.rootPoints i (.ofAdd a) ∈ polynomialIwahoriLoopSubgroup H B R ↔
      (∀ n < 0, a.coeff n = 0) ∧
        D.rootPoints i (.ofAdd (a.coeff 0)) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  -- `I_poly` is the image of the preimage of `B(R)` under the injection `R[X] → R[T;T⁻¹]`.
  -- As above, the values of the loop functors are by definition groups of algebra homomorphisms.
  refine ((mem_polynomialIwahoriLoopSubgroup_iff H B R _).trans (Subgroup.mem_map
    (f := ((positivePolynomialLoopToPolynomialLoop k H).app R).hom)).symm).trans ?_
  rw [positivePolynomialLoopToPolynomialLoop_app_hom, Cocharacter.ofPolyPoint_def]
  refine (D.rootPoints_mem_map_mapValue_iff (A := R[X]) (B := R[T;T⁻¹])
    (φ := Polynomial.toLaurentAlg.restrictScalars k) Polynomial.toLaurent_injective i).trans ?_
  simp_rw [← exists_toLaurent_eq_iff, ← exists_and_right]
  refine exists_congr fun f ↦ and_congr_right ?_
  rintro rfl
  rw [AlgHom.restrictScalars_apply, Polynomial.toLaurentAlg_apply, ← Nat.cast_zero,
    LaurentPolynomial.coeff_toLaurent_natCast]
  exact D.rootPoints_mem_positivePolynomialLoopPreimage_iff i B R f

variable {B i} in
/-- The conditions of the two previous theorems, if the coefficients `c` are those of `u tⁿ`. -/
private theorem forall_and_rootPoints_mem_iff {R : CommAlgCat.{w'} k} {c : ℤ → R} {n : ℤ} {u : R}
    (hn : c n = u) (hc : ∀ m, m ≠ n → c m = 0) :
    ((∀ m < 0, c m = 0) ∧
        D.rootPoints i (.ofAdd (c 0)) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R) ↔
      u = 0 ∨ 0 < n ∨
        n = 0 ∧ D.rootPoints i (.ofAdd u) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  have h0 {a : R} (ha : a = 0) :
      D.rootPoints i (.ofAdd a) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
    rw [ha, ofAdd_zero, map_one]
    exact one_mem _
  subst hn
  rcases lt_trichotomy n 0 with h | rfl | h
  · refine ⟨fun hm ↦ .inl (hm.1 n h), ?_⟩
    rintro (hu | hn | ⟨hn, -⟩)
    · exact ⟨fun m _ ↦ if hm : m = n then hm ▸ hu else hc m hm, h0 (hc 0 h.ne')⟩
    · omega
    · omega
  · refine ⟨fun hm ↦ .inr (.inr ⟨rfl, hm.2⟩), fun hm ↦ ⟨fun m hm ↦ hc m hm.ne, ?_⟩⟩
    rcases hm with hu | hn | ⟨-, hu⟩
    exacts [h0 hu, absurd hn (lt_irrefl 0), hu]
  · exact ⟨fun _ ↦ .inr (.inl h), fun _ ↦ ⟨fun m hm ↦ hc m (by omega), h0 (hc 0 h.ne)⟩⟩

/-- The element `x_i(u tⁿ)` lies in the formal Iwahori subgroup exactly when `u = 0`, or `n > 0`, or
`n = 0` and `x_i(u)` lies in `B(R)`. -/
theorem rootPoints_single_mem_iwahoriLoopSubgroup_iff (R : CommAlgCat.{u} k) (n : ℤ) (u : R) :
    dsimp% D.rootPoints i (.ofAdd (HahnSeries.single n u : R⸨X⸩)) ∈ iwahoriLoopSubgroup H B R ↔
      u = 0 ∨ 0 < n ∨
        n = 0 ∧ D.rootPoints i (.ofAdd u) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  refine (D.rootPoints_mem_iwahoriLoopSubgroup_iff B i R _).trans ?_
  exact D.forall_and_rootPoints_mem_iff (HahnSeries.coeff_single_same n u)
    fun _ ↦ HahnSeries.coeff_single_of_ne

/-- The element `x_i(u tⁿ)` lies in the polynomial Iwahori subgroup exactly when `u = 0`, or
`n > 0`, or `n = 0` and `x_i(u)` lies in `B(R)`. -/
theorem rootPoints_C_mul_T_mem_polynomialIwahoriLoopSubgroup_iff (R : CommAlgCat.{w'} k)
    (n : ℤ) (u : R) :
    dsimp% D.rootPoints i (.ofAdd (LaurentPolynomial.C u * LaurentPolynomial.T n)) ∈
        polynomialIwahoriLoopSubgroup H B R ↔
      u = 0 ∨ 0 < n ∨
        n = 0 ∧ D.rootPoints i (.ofAdd u) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R := by
  refine (D.rootPoints_mem_polynomialIwahoriLoopSubgroup_iff B i R _).trans ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact D.forall_and_rootPoints_mem_iff (by simp) fun m hm ↦ by simp [hm]

end CommRing

section CharZero

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) (B : HopfIdeal k H) (i : ι)

/-- **Real root bounds for the formal Iwahori subgroup.** Let `B` be a closed subgroup, for example
a Borel subgroup containing `T`, over a field of characteristic zero. For `u ≠ 0`, the element
`x_i(u tⁿ)` lies in the formal Iwahori subgroup of `B` exactly when `n ≥ 0` if the root `α_i` is
positive, and exactly when `n ≥ 1` if it is not. -/
theorem rootPoints_single_mem_iwahoriLoopSubgroup_iff_isPositiveRoot (R : CommAlgCat.{u} k)
    (n : ℤ) (u : R) :
    dsimp% D.rootPoints i (.ofAdd (HahnSeries.single n u : R⸨X⸩)) ∈ iwahoriLoopSubgroup H B R ↔
      u = 0 ∨ 0 < n ∨ n = 0 ∧ T.IsPositiveRoot B (P.root i) := by
  refine (D.rootPoints_single_mem_iwahoriLoopSubgroup_iff B i R n u).trans ?_
  -- The algebra `R` is definitionally equal to `CommAlgCat.of k R`, but not syntactically.
  have h : D.rootPoints i (.ofAdd u) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R ↔ _ :=
    D.rootPoints_mem_quotientPointsSubgroup_iff B i u
  rw [h]
  tauto

/-- **Real root bounds for the polynomial Iwahori subgroup.** Let `B` be a closed subgroup, for
example a Borel subgroup containing `T`, over a field of characteristic zero. For `u ≠ 0`, the
element `x_i(u tⁿ)` lies in the polynomial Iwahori subgroup of `B` exactly when `n ≥ 0` if the root
`α_i` is positive, and exactly when `n ≥ 1` if it is not. -/
theorem rootPoints_C_mul_T_mem_polynomialIwahoriLoopSubgroup_iff_isPositiveRoot
    (R : CommAlgCat.{w'} k) (n : ℤ) (u : R) :
    dsimp% D.rootPoints i (.ofAdd (LaurentPolynomial.C u * LaurentPolynomial.T n)) ∈
        polynomialIwahoriLoopSubgroup H B R ↔
      u = 0 ∨ 0 < n ∨ n = 0 ∧ T.IsPositiveRoot B (P.root i) := by
  refine (D.rootPoints_C_mul_T_mem_polynomialIwahoriLoopSubgroup_iff B i R n u).trans ?_
  -- The algebra `R` is definitionally equal to `CommAlgCat.of k R`, but not syntactically.
  have h : D.rootPoints i (.ofAdd u) ∈ CommHopfAlgCat.quotientPointsSubgroup H B R ↔ _ :=
    D.rootPoints_mem_quotientPointsSubgroup_iff B i u
  rw [h]
  tauto

end CharZero

end SplitMaximalTorus.RootGroups

end TauCeti
