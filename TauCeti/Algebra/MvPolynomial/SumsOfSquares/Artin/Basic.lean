/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.RealClosure.OrderExtension
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Algebra.Order.Ring.Ordering.Space
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Transfer
import TauCeti.RingTheory.Localization.IsSumSq
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Artin's theorem on nonnegative polynomials

Let `R` be an ordered real closed field. Artin's theorem, the answer to Hilbert's seventeenth
problem, says that a polynomial over `R` is a sum of squares of rational functions exactly when it
is nonnegative at every point. Without fractions: `f` is nonnegative at every point exactly when
`h ^ 2 * f` is a sum of squares of polynomials for some polynomial `h ≠ 0`. The factor `h ^ 2`
cannot be left out: the Motzkin polynomial is nonnegative on `ℝ ^ 2` and is not a sum of squares of
polynomials (`TauCeti.not_isSumSq_motzkin`). The statement does not say that `h` can be chosen to
vanish only at zeros of `f`.

We first prove the forward direction for coefficients in an ordered field `K` with an order
embedding into `R`. Nonnegativity on points over `R` gives a sum of squares with nonnegative
weights from `K`. When `K = R`, each weight is itself a square. See
`TauCeti.Algebra.MvPolynomial.SumsOfSquares.Artin.Subfield` for the subfield equivalences.

Let `F` be any field that is an algebra over the polynomial ring over `K`. If the image of `f`
lies outside the cone of weighted sums of squares, some ordering of `F` contains the cone and
makes that image negative. This ordering extends the order on `K`. The images of the variables
give a point over `F` where `f` is negative, so transfer over `K` gives such a point over `R`.

Conversely, if `h ≠ 0` and `h ^ 2 * f` is a sum of polynomial squares, then `f` is nonnegative where
`h` does not vanish. These points are dense in the order topology, so `f` is nonnegative everywhere.
This direction holds over every ordered field.

## Main results

* `StrictMono.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg` gives the weighted sum of
  squares in any field algebra over the polynomial ring, with nonnegative weights from `K`.
* `TauCeti.MvPolynomial.isSumSq_algebraMap_of_forall_eval_nonneg`: a polynomial over an ordered
  real closed field that is nonnegative at every point is a sum of squares in every field that is
  an algebra over the polynomial ring.
* `TauCeti.MvPolynomial.eval_nonneg_of_isSumSq_sq_mul`: over an ordered field, `f` is nonnegative
  at every point if `h ^ 2 * f` is a sum of squares of polynomials for some `h ≠ 0`.
* `IsSumSq.eval_nonneg_of_algebraMap`: over an ordered field, a sum of squares of rational functions
  that is a polynomial is nonnegative at every point.
* `TauCeti.MvPolynomial.isSumSq_algebraMap_fractionRing_iff`: **Artin's theorem**.
* `TauCeti.MvPolynomial.exists_isSumSq_sq_mul_iff`: Artin's theorem without fractions.
* `TauCeti.MvPolynomial.isSumSq_algebraMap_div_algebraMap_iff`: Artin's theorem for quotients.

## Implementation notes

Bochnak, Coste and Roy state the theorem for finitely many variables. Here the variables form any
type, since the transfer theorem and the density of the points with `h ≠ 0` hold for any set of
variables. A usual proof takes the point of `R` from the Artin–Lang homomorphism theorem; here it
comes from the transfer of polynomial systems from an ordered field containing `K`, which needs no
finitely generated algebra.

## References

* E. Artin, *Über die Zerlegung definiter Funktionen in Quadrate*, Abh. Math. Sem. Univ. Hamburg 5
  (1927), 100–115.
* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.1.1,
  p. 103, and Remark 6.1.10, p. 106, for quotients. The transfer theorem is Proposition 4.1.1,
  pp. 83–84.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial RealClosure

section Subfield

variable {σ K R F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Field F] [Algebra (MvPolynomial σ K) F]
  {f : MvPolynomial σ K} {i : K →+* R}

/-- Let `K` be an ordered field with an order embedding `i` in an ordered real closed field `R`, and
let `F` be a field that is an algebra over the polynomials over `K`, for instance the field of
rational functions. If a polynomial over `K` is nonnegative at every point with coordinates in `R`,
then its image in `F` is a finite sum of squares with nonnegative weights from `K`. -/
theorem _root_.StrictMono.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg [IsRealClosed R]
    (hi : StrictMono i) (hf : ∀ x : σ → R, 0 ≤ eval₂ i x f) :
    algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) := by
  let φ : K →+* F := (algebraMap (MvPolynomial σ K) F).comp C
  have : NeZero (2 : F) := NeZero.nat_of_injective (n := 2) φ.injective
  refine (OrderingSpace.mem_iff_forall_mem_cone (φ.sumSq_le_extensionCone)).2 fun P hP ↦ ?_
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hφ : StrictMono φ :=
    φ.strictMono_of_extensionCone_nonneg fun x hx ↦ P.linearOrder_nonneg_iff.2 (hP hx)
  rw [← P.linearOrder_nonneg_iff]
  by_contra! h
  -- The images of the variables form a point at which `f` takes the value `algebraMap _ F f`.
  have hgen : eval (algebraMap (MvPolynomial σ K) F ∘ X) (f.map φ) = algebraMap _ F f := by
    simp only [φ, eval_map, RingHom.eval₂_comp_C_comp_X]
  obtain ⟨x, hx⟩ := hi.exists_sign_eval_map hφ (fun _ : Unit ↦ f) (· () = -1)
    ⟨_, sign_eq_neg_one_iff.2 (hgen.trans_lt h)⟩
  exact (hf x).not_gt (eval_map i x f ▸ sign_eq_neg_one_iff.1 hx)

end Subfield

variable {σ R F : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {f : MvPolynomial σ R}

/-- Let `R` be an ordered real closed field and let `F` be a field that is an algebra over the
polynomials over `R` in any set of variables, for instance the field of rational functions. If a
polynomial is nonnegative at every point with coordinates in `R`, then its image in `F` is a sum of
squares. -/
theorem isSumSq_algebraMap_of_forall_eval_nonneg [IsRealClosed R] [Field F]
    [Algebra (MvPolynomial σ R) F] (hf : ∀ x, 0 ≤ eval x f) :
    IsSumSq (algebraMap (MvPolynomial σ R) F f) := by
  refine RingHom.isSumSq_of_mem_extensionCone ((algebraMap (MvPolynomial σ R) F).comp C)
    (fun _ ha ↦ (IsSquare.of_nonneg ha).isSumSq.map _) ?_
  exact StrictMono.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg
    (i := RingHom.id R) strictMono_id (by simpa only [eval₂_id] using hf)

/-- Over an ordered field, if `h ^ 2 * f` is a sum of squares of polynomials for some polynomial
`h ≠ 0`, then `f` is nonnegative at every point. -/
theorem eval_nonneg_of_isSumSq_sq_mul {h : MvPolynomial σ R} (hh : h ≠ 0)
    (hf : IsSumSq (h ^ 2 * f)) (x : σ → R) : 0 ≤ eval x f := by
  let : TopologicalSpace R := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  have : PerfectSpace R := perfectSpace_iff_forall_not_isolated.2 fun _ ↦ inferInstance
  refine (dense_setOf_eval_ne_zero h hh).induction (P := fun x ↦ 0 ≤ eval x f) (fun y hy ↦ ?_)
    (isClosed_le continuous_const (continuous_eval f)) x
  have hy2 := (hf.map (eval y)).nonneg
  rw [map_mul, map_pow] at hy2
  exact nonneg_of_mul_nonneg_right hy2 (sq_pos_of_ne_zero (Set.mem_ofPred.1 hy))

/-- Over an ordered field, a polynomial that is a sum of squares in the field `F` of rational
functions is nonnegative at every point. -/
theorem _root_.IsSumSq.eval_nonneg_of_algebraMap [CommSemiring F] [Algebra (MvPolynomial σ R) F]
    [IsFractionRing (MvPolynomial σ R) F]
    (hf : IsSumSq (algebraMap (MvPolynomial σ R) F f)) (x : σ → R) : 0 ≤ eval x f := by
  obtain ⟨h, hh, hs⟩ := (IsFractionRing.isSumSq_algebraMap_iff F).1 hf
  exact eval_nonneg_of_isSumSq_sq_mul hh hs x

variable [IsRealClosed R]

/-- **Artin's theorem without fractions**: over an ordered real closed field `R`, some product
`h ^ 2 * f` with a polynomial `h ≠ 0` is a sum of squares of polynomials exactly when `f` is
nonnegative at every point. -/
theorem exists_isSumSq_sq_mul_iff :
    (∃ h ≠ 0, IsSumSq (h ^ 2 * f)) ↔ ∀ x : σ → R, 0 ≤ eval x f :=
  ⟨fun ⟨_, hh, hs⟩ ↦ eval_nonneg_of_isSumSq_sq_mul hh hs, fun hf ↦
    (IsFractionRing.isSumSq_algebraMap_iff (FractionRing (MvPolynomial σ R))).1
      (isSumSq_algebraMap_of_forall_eval_nonneg hf)⟩

/-- **Artin's theorem** (Hilbert's seventeenth problem; Bochnak–Coste–Roy, Theorem 6.1.1): over an
ordered real closed field `R`, a polynomial in any set of variables is a sum of squares in the field
`F` of rational functions exactly when it is nonnegative at every point. -/
theorem isSumSq_algebraMap_fractionRing_iff [CommSemiring F] [Algebra (MvPolynomial σ R) F]
    [IsFractionRing (MvPolynomial σ R) F] :
    IsSumSq (algebraMap (MvPolynomial σ R) F f) ↔ ∀ x : σ → R, 0 ≤ eval x f := by
  rw [IsFractionRing.isSumSq_algebraMap_iff F, exists_isSumSq_sq_mul_iff]

/-- **Artin's theorem for rational functions** (Bochnak–Coste–Roy, Remark 6.1.10): over an ordered
real closed field, the quotient `p / q` of two polynomials is a sum of squares in the field `F` of
rational functions exactly when it is nonnegative at every point where `q` does not vanish. For
`q = 0` the quotient is `0` by convention, and both sides hold. -/
theorem isSumSq_algebraMap_div_algebraMap_iff [Semifield F] [Algebra (MvPolynomial σ R) F]
    [IsFractionRing (MvPolynomial σ R) F] {p q : MvPolynomial σ R} :
    IsSumSq (algebraMap (MvPolynomial σ R) F p / algebraMap (MvPolynomial σ R) F q) ↔
      ∀ x : σ → R, eval x q ≠ 0 → 0 ≤ eval x p / eval x q := by
  rw [isSumSq_div_iff_isSumSq_mul, ← map_mul, isSumSq_algebraMap_fractionRing_iff]
  refine forall_congr' fun x ↦ ?_
  rw [map_mul, div_nonneg_iff, ← mul_nonneg_iff]
  refine ⟨fun h _ ↦ h, fun h ↦ ?_⟩
  -- Where `q` vanishes, so does `p * q`.
  rcases eq_or_ne (eval x q) 0 with hq | hq
  · rw [hq, mul_zero]
  · exact h hq

end TauCeti.MvPolynomial
