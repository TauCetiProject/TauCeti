/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Torsion.Free
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Division
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
-- Proof-only: carrying points of `W` to the completion.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
-- Proof-only: the torsion of the nonsingular points of a singular cubic.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
-- Proof-only: integers outside `u` are nonzero in the residue field.
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
-- Proof-only: the abscissa of an `n`-torsion point is a root of `ΨSqₙ`, whose top coefficient `n²`
-- is a unit when `n` is.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
-- Proof-only: over a separably closed field there are `n²` points of order dividing `n`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Torsion and reduction

Let `A` be a Dedekind domain with fraction field `F`, let `u` be a height-one prime of `A`, and let
`W` be an elliptic curve over `F` with an integral model at `u`. A point of `W(F)` whose order
`n` lies outside `u` has integral coordinates at `u`: its `x`-coordinate is a root of the division
polynomial `ΨSqₙ`, whose top coefficient `n²` is a unit at `u`. This holds at an arbitrary valuation
`v` of a field, for `v n = 1`, and the results at `u` are deduced from it.

When the integral model has unit discriminant, so that `W` has good reduction at `u`, reduction of
points is a homomorphism `W(F) →+ W_k(k)` to the points of the reduced curve
(`WeierstrassCurve.Affine.Point.reductionHom`), whose kernel is the point at infinity together with
the points whose `x`-coordinate has a pole. Integrality of prime-to-`u` torsion therefore says that
this homomorphism is injective on the `n`-torsion `W(F)[n]` for every `n ∉ u`: Silverman AEC
VII.3.1(b), read over the global field. When the residue field is finite this bounds the
prime-to-`u` torsion: `#W(F)[n]` divides `#W_k(k)`.

Over the completed field `F_u`, every nonsingular point of the reduced curve is the reduction of a
point of `E₀(F_u)`, and multiplication by `n ∉ u` is bijective on the formal kernel. Correcting an
arbitrary lift by a point of that kernel therefore gives a unique `n`-torsion lift in `E₀(F_u)`,
whether the reduction is good or bad. Thus reduction is an additive equivalence from the `n`-torsion
of `E₀(F_u)` onto the `n`-torsion of the nonsingular points of the reduced curve, rather than only
an injection as over a global field. At good reduction `E₀(F_u)` is all of `W(F_u)`. At bad
reduction this is how points of `E₀(F_u)` of a given order prime to `u` are produced, from points
of that order on the nonsingular locus of a singular cubic over the residue field.

Torsion of order divisible by the residue characteristic `p` is caught as well when the
ramification at `u` is small relative to `p`: if `p ∉ u ^ (p - 1)`, the kernel of reduction has no
`p`-torsion either (Silverman AEC IV.6.1;
`WeierstrassCurve.eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd`). When every
prime `p` satisfies `p ∉ u ^ (p - 1)`, as at every odd prime of `ℤ`, reduction is therefore
injective on the whole torsion subgroup of `W(F)`, and its order divides `#W_k(k)`.

At bad reduction, when the integral model has singular reduction, the same integrality makes
reduction injective on the points of `W(F)[n]` with nonsingular reduction, for `n ∉ u`. Those land
in the `n`-torsion of the nonsingular points of a singular cubic over the residue field, whose
order divides `n`. So the subgroup `E₀(F)` of points with nonsingular reduction meets `W(F)[n]` in
at most `n` points, and the rest of `W(F)[n]` is seen by the index `[E(F) : E₀(F)]`:
`#W(F)[n]` divides `n · [E(F) : E₀(F)]`. In particular, if `W(F)[n]` is all of the `n²` torsion
points, `n` divides that index. This is the step of the criterion of Néron, Ogg and Shafarevich
(Silverman AEC VII.7.1) that turns unramified torsion of unbounded order into good reduction, the
index being bounded independently of `n` over unramified extensions.

At additive reduction the singular point of the reduced cubic is a cusp, whose nonsingular points
have no torsion prime to the residue characteristic. Then `E₀(F)` meets `W(F)[n]` only in the point
at infinity, for every `n ∉ u`.

## Main results

Unless indicated otherwise, the results are in `WeierstrassCurve.Affine.Point`.

* `valuation_xCoord_le_one_of_zsmul_eq_zero`: at an arbitrary valuation `v` and for an integral
  model of `W`, a point of `W(F)` killed by an integer `n` with `v n = 1` has integral
  `x`-coordinate: it is a root of `ΨSqₙ`, whose top coefficient `n²` is a unit.
* `eq_zero_of_nonsingularReductionHom_eq_zero_of_zsmul_eq_zero`: at an arbitrary valuation `v`, with
  good or bad reduction, a point of `E₀(F)` killed by `n` with `v n = 1` cannot lie in the kernel of
  reduction.
* `eq_zero_of_reductionHom_eq_zero_of_zsmul_eq_zero` and
  `injOn_reductionHom_torsionBy_of_valuation_eq_one`: at good reduction at an arbitrary valuation
  `v`, reduction is injective on `W(F)[n]` for `v n = 1`.
* `WeierstrassCurve.torsionReduction`: at good reduction at an arbitrary valuation, reduction of
  points restricted to the `n`-torsion.
* `WeierstrassCurve.torsionReduction_bijective`: over a separably closed field, this is a bijection
  onto the `n`-torsion of the reduced curve, for `n` nonzero in the residue field.
* `valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero`: a point of
  `W(F)` killed by an integer `n ∉ u` has coordinates integral at `u`.
* `eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero`: at good reduction, a point of order prime to
  `u` that reduces to the point at infinity is zero.
* `injOn_reductionHom_torsionBy`: at good reduction, reduction is injective on `W(F)[n]` for
  `n ∉ u`.
* `card_torsionBy_dvd_card_reduction`: at good reduction, `#W(F)[n]` divides the number of points
  of the reduced curve for `n ∉ u`.
* `WeierstrassCurve.nsmul_ker_nonsingularReductionHom_bijective`: multiplication by `n ∉ u` is
  bijective on the kernel of nonsingular reduction over the completed field.
* `existsUnique_nonsingularReduction_torsion_lift`: over the completed field, with good or bad
  reduction, every nonsingular reduced `n`-torsion point has a unique `n`-torsion lift with
  nonsingular reduction, for `n ∉ u`.
* `WeierstrassCurve.torsionNonsingularReductionAddEquiv`: reduction identifies the `n`-torsion of
  `E₀(F_u)` with the `n`-torsion of the nonsingular points of the reduced curve, for `n ∉ u`.
* `existsUnique_torsion_lift`: over the completed field with good reduction, every reduced
  `n`-torsion point has a unique `n`-torsion lift, for `n ∉ u`.
* `WeierstrassCurve.torsionReductionAddEquiv`: reduction identifies the `n`-torsion over the
  completed field with the `n`-torsion of its reduction, for `n ∉ u`.
* `valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero_of_forall_prime_dvd`: a
  nonzero point of `W(F)` killed by an integer `n ≠ 0` whose prime factors `p` satisfy
  `p ∉ u ^ (p - 1)` has coordinates integral at `u`.
* `eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero_of_forall_prime_dvd`: at good reduction, such
  a point that reduces to the point at infinity is zero.
* `injOn_reductionHom_torsion`: at good reduction, if every prime `p` satisfies
  `p ∉ u ^ (p - 1)`, reduction is injective on the torsion subgroup of `W(F)`.
* `injOn_reductionHom_primaryComponent`: at good reduction, if a prime `p` satisfies
  `p ∉ u ^ (p - 1)`, reduction is injective on the `p`-primary torsion of `W(F)`.
* `card_torsion_dvd_card_reduction`: under the same hypotheses, the order of the torsion subgroup
  of `W(F)` divides the number of points of the reduced curve.
* `eq_zero_of_nonsingularReductionHom_eq_zero_of_nsmul_eq_zero`: at bad reduction, a point of
  `E₀(F)` killed by an integer prime to `u` cannot lie in the kernel of reduction.
* `natCard_nonsingularReduction_inf_torsionBy_dvd`: at bad reduction, the number of points of
  `W(F)[n]` with nonsingular reduction divides `n`, for `n ∉ u`.
* `nonsingularReduction_inf_torsionBy_eq_bot`: at additive reduction, no nonzero point of
  `W(F)[n]` has nonsingular reduction, for `n ∉ u`.
* `natCard_torsionBy_dvd_mul_index_nonsingularReduction`: at bad reduction, `#W(F)[n]` divides
  `n · [E(F) : E₀(F)]` for `n ∉ u`.
* `dvd_index_nonsingularReduction`: at bad reduction, if `W(F)[n]` has `n²` points for some
  `n ∉ u`, then `n` divides `[E(F) : E₀(F)]`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.6.1, VII.2.1, VII.3.1 and
  VII.7.1.
-/

public section

namespace WeierstrassCurve.Affine.Point

open IsDedekindDomain IsLocalRing

section Valuation

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  {W : Affine F} [IsIntegral v.valuationSubring W] [DecidableEq F]

/-- **Torsion of order prime to the residue characteristic is integral**, at an arbitrary valuation
`v`: if `v n = 1`, every point of `W(F)` killed by `n` has integral `x`-coordinate, for any integral
model of `W`. -/
theorem valuation_xCoord_le_one_of_zsmul_eq_zero {n : ℤ} (hn : v n = 1)
    {P : W.Point} (h : n • P = 0) : v P.xCoord ≤ 1 := by
  rcases P with _ | ⟨x, y, hxy⟩
  · simp [← zero_def]
  have hunit : IsUnit (n : v.valuationSubring) :=
    (Valuation.valuationSubring.integers v).isUnit_of_one' (by simpa using hn)
  have := (Valuation.valuationSubring.integers v).isIntegrallyClosedIn
  have hroot : (((integralModel v.valuationSubring W).baseChange F).ΨSq n).eval x = 0 := by
    rw [baseChange_integralModel_eq, eval_ΨSq_eq_zero_iff_zsmul_eq_zero W hxy,
      zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, h]
  obtain ⟨a, ha⟩ := isInteger_of_eval_ΨSq_eq_zero _ hunit hroot
  rw [xCoord_some, ← ha]
  exact (Valuation.valuationSubring.integers v).map_le_one a

/-- **Nonsingular reduction has no torsion prime to the residue characteristic in its kernel**
(Silverman AEC VII.3.1(b)), at an arbitrary valuation `v`: if `v n = 1`, a point of `E₀(F)` killed
by `n` that reduces to the point at infinity is the point at infinity. -/
theorem eq_zero_of_nonsingularReductionHom_eq_zero_of_zsmul_eq_zero
    [DecidableEq (ResidueField v.valuationSubring)] {n : ℤ} (hn : v n = 1)
    {P : W.nonsingularReduction v} (hP : W.nonsingularReductionHom v P = 0)
    (h : n • (P : W.Point) = 0) : P = 0 :=
  ZeroMemClass.coe_eq_zero.mp (((nonsingularReductionHom_eq_zero_iff v P).mp hP).resolve_right
    (valuation_xCoord_le_one_of_zsmul_eq_zero v hn h).not_gt)

variable [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq (ResidueField v.valuationSubring)]

/-- **At good reduction, reduction has no torsion prime to the residue characteristic in its
kernel** (Silverman AEC VII.3.1(b)), at an arbitrary valuation `v`: if `v n = 1`, a point killed by
`n` that reduces to the point at infinity is the point at infinity. -/
theorem eq_zero_of_reductionHom_eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : v n = 1) {P : W.Point}
    (hP : reductionHom v P = 0) (h : n • P = 0) : P = 0 :=
  ((reductionHom_eq_zero_iff v P).mp hP).resolve_right
    (valuation_xCoord_le_one_of_zsmul_eq_zero v hn h).not_gt

/-- **At good reduction, reduction is injective on torsion prime to the residue characteristic**
(Silverman AEC VII.3.1(b)), at an arbitrary valuation `v`: if `v n = 1`, reduction of points is
injective on the `n`-torsion `W(F)[n]`. -/
theorem injOn_reductionHom_torsionBy_of_valuation_eq_one {n : ℤ} (hn : v n = 1) :
    Set.InjOn (reductionHom v (W := W)) (AddSubgroup.torsionBy W.Point n) := by
  intro P hP Q hQ hPQ
  rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff] at hP hQ
  rw [← sub_eq_zero]
  exact eq_zero_of_reductionHom_eq_zero_of_zsmul_eq_zero v hn (by rw [map_sub, hPQ, sub_self])
    (by rw [zsmul_sub, hP, hQ, sub_zero])

variable (W) in
/-- **Reduction on the `n`-torsion**, at good reduction: the restriction of the reduction
homomorphism `W(F) →+ W_k(k)` to the points killed by `n`. -/
noncomputable def _root_.WeierstrassCurve.torsionReduction (n : ℤ) :
    Submodule.torsionBy ℤ W.Point n →+
      Submodule.torsionBy ℤ ((integralModel v.valuationSubring W).map
        (residue v.valuationSubring)).toAffine.Point n :=
  (TauCeti.torsionByMap n (reductionHom v (W := W)).toIntLinearMap).toAddMonoidHom

/-- `WeierstrassCurve.torsionReduction` sends a point to its reduction. -/
@[simp]
theorem _root_.WeierstrassCurve.coe_torsionReduction_apply (n : ℤ)
    (P : Submodule.torsionBy ℤ W.Point n) :
    (W.torsionReduction v n P : ((integralModel v.valuationSubring W).map
      (residue v.valuationSubring)).toAffine.Point) = reductionHom v (P : W.Point) := by
  rw [torsionReduction, LinearMap.toAddMonoidHom_coe, TauCeti.coe_torsionByMap_apply,
    AddMonoidHom.coe_toIntLinearMap]

variable (W) in
/-- **Reduction is a bijection on the `n`-torsion** over a separably closed field, at good
reduction and for `n` nonzero in the residue field (Silverman AEC VII.3.1): it is injective, and
both groups have `n²` elements. -/
theorem _root_.WeierstrassCurve.torsionReduction_bijective [IsSepClosed F] {n : ℤ}
    (hn : (n : ResidueField v.valuationSubring) ≠ 0) :
    Function.Bijective (W.torsionReduction v n) := by
  -- good reduction makes `W` itself elliptic
  have : W.IsElliptic := baseChange_integralModel_eq v.valuationSubring W ▸ inferInstance
  have hv := v.map_intCast_eq_one_of_residueField_intCast_ne_zero hn
  have hn₀ : n ≠ 0 := fun h ↦ hn (by simp [h])
  have hfin := ((integralModel v.valuationSubring W).map
    (residue v.valuationSubring)).finite_torsionBy hn₀
  have hle := (((integralModel v.valuationSubring W).map
    (residue v.valuationSubring)).natCard_torsionBy_le_natAbs_sq hn₀).trans_eq
      (W.natCard_torsionBy (v.ne_zero_iff.mp (hv ▸ one_ne_zero))).symm
  -- pass from `AddSubgroup.torsionBy` to `Submodule.torsionBy ℤ`
  simp only [Submodule.mem_toAddSubgroup] at hfin hle
  refine Function.Injective.bijective_of_nat_card_le ((injective_iff_map_eq_zero _).mpr
    fun P hP ↦ ZeroMemClass.coe_eq_zero.mp ?_) hle
  exact eq_zero_of_reductionHom_eq_zero_of_zsmul_eq_zero v hv
    (by rw [← coe_torsionReduction_apply, hP, ZeroMemClass.coe_zero])
    ((Submodule.mem_torsionBy_iff _ _).mp P.property)

end Valuation

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
  (u : HeightOneSpectrum A) {W : Affine F}

local notation "O_u" => u.adicCompletionIntegers F
local notation "F_u" => u.adicCompletion F

open scoped Classical in
/-- A nonzero point of `W(F)` killed by `n` has both coordinates integral at `u`, for any integral
model of `W` at `u`, as soon as the kernel of reduction of every integral model over the completion
has no nonzero `n`-torsion. -/
private theorem valuation_le_one_of_forall_kerReduction
    [IsIntegral (u.valuation F).valuationSubring W] [W.IsElliptic] [DecidableEq F] {n : ℕ}
    (hker : ∀ (C : WeierstrassCurve O_u) [(C.baseChange F_u).IsElliptic]
      {Q : (C.baseChange F_u).toAffine.Point}, Q ∈ C.kerReduction u → n • Q = 0 → Q = 0)
    {P : W.Point} (hP : P ≠ 0) (h : n • P = 0) :
    u.valuation F P.xCoord ≤ 1 ∧ u.valuation F P.yCoord ≤ 1 := by
  -- over the completion, a nonzero point of order `n` on an integral curve has integral
  -- coordinates; writing the curve as `C⁄F_u` for an integral model `C` puts it in the form the
  -- formal-group result is stated for
  have key (W' : WeierstrassCurve F_u) [hW' : IsIntegral O_u W'] [W'.IsElliptic]
      (Q : W'.toAffine.Point) (hQ : Q ≠ 0) (hnQ : n • Q = 0) :
      Valued.v Q.xCoord ≤ 1 ∧ Valued.v Q.yCoord ≤ 1 := by
    obtain ⟨C, rfl⟩ := hW'.integral
    exact C.valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_notMem_range u fun hmem ↦
      hQ (hker C (C.range_formalPointHomAdicCompletion_eq_kerReduction u ▸ hmem) hnQ)
  have hval (a : F) : Valued.v (algebraMap F F_u a) = u.valuation F a :=
    u.valuedAdicCompletion_eq_valuation' a
  -- the coefficients of `W`, integral at `u`, stay integral in the completion
  have hmem (a : F) (ha : u.valuation F a ≤ 1) : algebraMap F F_u a ∈ O_u :=
    (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr ((hval a).trans_le ha)
  have : IsIntegral O_u (W.map (algebraMap F F_u)) :=
    ⟨⟨⟨_, hmem _ (valuation_a₁_le_one _)⟩, ⟨_, hmem _ (valuation_a₂_le_one _)⟩,
      ⟨_, hmem _ (valuation_a₃_le_one _)⟩, ⟨_, hmem _ (valuation_a₄_le_one _)⟩,
      ⟨_, hmem _ (valuation_a₆_le_one _)⟩⟩, rfl⟩
  obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, ∃ hxy : W.Nonsingular x y, P = some x y hxy := by
    cases P with
    | zero => exact absurd rfl hP
    | some x y hxy => exact ⟨x, y, hxy, rfl⟩
  -- carry the point to the completion
  have hnQ : n • mapAlong (algebraMap F F_u) (algebraMap F F_u).injective (some x y hxy) = 0 := by
    rw [← natCast_zsmul, ← mapAlong_zsmul, natCast_zsmul, h, mapAlong_zero]
  have hv := key _ _ (by simp) hnQ
  rw [mapAlong_some, xCoord_some, yCoord_some, hval, hval] at hv
  rwa [xCoord_some, yCoord_some]

/-- **Torsion of order prime to `u` is integral at `u`**: a point of `W(F)` killed by an integer
`n ∉ u` has both coordinates integral at `u`, for any integral model of `W` at `u`. -/
theorem valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero
    [IsIntegral (u.valuation F).valuationSubring W] [DecidableEq F] {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal) {P : W.Point} (h : n • P = 0) :
    u.valuation F P.xCoord ≤ 1 ∧ u.valuation F P.yCoord ≤ 1 := by
  have hx := valuation_xCoord_le_one_of_zsmul_eq_zero (u.valuation F) (n := n) (P := P)
    (by simpa using (u.valuation_eq_one_iff_notMem (K := F)).mpr hn) (by rwa [natCast_zsmul])
  rcases P with _ | ⟨x, y, hxy⟩
  · simp [← zero_def]
  · rw [xCoord_some] at hx
    rw [xCoord_some, yCoord_some]
    exact ⟨hx, valuation_y_le_one_of_valuation_x_le_one _ hxy.left hx⟩

/-- **Torsion is integral at `u` when ramification is small relative to the prime factors of its
order**: a nonzero point of `W(F)` killed by an integer `n ≠ 0` whose prime factors `p` all satisfy
`p ∉ u ^ (p - 1)` has both coordinates integral at `u`, for any integral model of `W` at `u`. -/
theorem valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero_of_forall_prime_dvd
    [IsIntegral (u.valuation F).valuationSubring W] [W.IsElliptic] [DecidableEq F] {n : ℕ}
    (hn : n ≠ 0)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ n → (p : A) ∉ u.asIdeal ^ (p - 1)) {P : W.Point}
    (hP : P ≠ 0) (h : n • P = 0) :
    u.valuation F P.xCoord ≤ 1 ∧ u.valuation F P.yCoord ≤ 1 :=
  valuation_le_one_of_forall_kerReduction u (fun C _ _ hQ hnQ ↦
    C.eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd u hn hnu hQ hnQ) hP h

section GoodReduction

variable [IsIntegral (u.valuation F).valuationSubring W]
  [(integralModel (u.valuation F).valuationSubring W).IsElliptic] [DecidableEq F]
  [DecidableEq (ResidueField (u.valuation F).valuationSubring)]

/-- **At good reduction, reduction has no torsion prime to `u` in its kernel** (Silverman AEC
VII.3.1(b)): a point killed by an integer `n ∉ u` that reduces to the point at infinity is the
point at infinity. -/
theorem eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero {n : ℕ} (hn : (n : A) ∉ u.asIdeal)
    {P : W.Point} (hP : reductionHom (u.valuation F) P = 0) (h : n • P = 0) : P = 0 :=
  eq_zero_of_reductionHom_eq_zero_of_zsmul_eq_zero (u.valuation F) (n := n)
    (by simpa using (u.valuation_eq_one_iff_notMem (K := F)).mpr hn) hP (by rwa [natCast_zsmul])

/-- **At good reduction, reduction is injective on torsion prime to `u`** (Silverman AEC
VII.3.1(b)): for `n ∉ u`, reduction of points is injective on the `n`-torsion `W(F)[n]`. -/
theorem injOn_reductionHom_torsionBy {n : ℕ} (hn : (n : A) ∉ u.asIdeal) :
    Set.InjOn (reductionHom (u.valuation F) (W := W)) (AddSubgroup.torsionBy W.Point n) :=
  injOn_reductionHom_torsionBy_of_valuation_eq_one (u.valuation F)
    (by simpa using (u.valuation_eq_one_iff_notMem (K := F)).mpr hn)

omit [DecidableEq (ResidueField (u.valuation F).valuationSubring)] in
/-- **At good reduction, the torsion prime to `u` divides the reduced point count**: for `n ∉ u`,
the order of `W(F)[n]` divides the number of points of the reduced curve. When the reduced curve
has infinitely many points, `Nat.card` reads `0` there and the statement is vacuous. -/
theorem card_torsionBy_dvd_card_reduction {n : ℕ} (hn : (n : A) ∉ u.asIdeal) :
    Nat.card (AddSubgroup.torsionBy W.Point n) ∣
      Nat.card ((integralModel (u.valuation F).valuationSubring W).map
        (residue (u.valuation F).valuationSubring)).toAffine.Point := by
  classical
  exact AddSubgroup.card_dvd_of_injective
    ((reductionHom (u.valuation F)).comp (AddSubgroup.torsionBy W.Point n).subtype)
    fun P Q hPQ ↦ Subtype.ext (injOn_reductionHom_torsionBy u hn P.property Q.property hPQ)

/-- **At good reduction, the kernel of reduction has no `n`-torsion when ramification is small
relative to the prime factors of `n`** (Silverman AEC VII.3.1 and IV.6.1): a point killed by an
integer `n ≠ 0` whose prime factors `p` all satisfy `p ∉ u ^ (p - 1)` and that reduces to the point
at infinity is the point at infinity. -/
theorem eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero_of_forall_prime_dvd {n : ℕ} (hn : n ≠ 0)
    (hnu : ∀ p : ℕ, p.Prime → p ∣ n → (p : A) ∉ u.asIdeal ^ (p - 1)) {P : W.Point}
    (hP : reductionHom (u.valuation F) P = 0) (h : n • P = 0) : P = 0 := by
  -- good reduction makes `W` itself elliptic
  have : W.IsElliptic := by
    rw [← baseChange_integralModel_eq (u.valuation F).valuationSubring W]
    exact inferInstanceAs ((integralModel _ W).map (algebraMap _ F)).IsElliptic
  by_contra hP0
  rcases (reductionHom_eq_zero_iff _ P).mp hP with hP' | hx
  · exact hP0 hP'
  · exact hx.not_ge
      (valuation_xCoord_le_one_and_valuation_yCoord_le_one_of_nsmul_eq_zero_of_forall_prime_dvd u
        hn hnu hP0 h).1

/-- **At good reduction, reduction is injective on the torsion when ramification is small relative
to `p`** (Silverman AEC VII.3.1 and IV.6.1): if every prime `p` satisfies `p ∉ u ^ (p - 1)`,
that is, if the residue characteristic `p` of `u` has ramification index less than `p - 1` at `u`,
then reduction of points is injective on the whole torsion subgroup of `W(F)`. Over `ℚ` this holds
at every odd prime. -/
theorem injOn_reductionHom_torsion
    (hu : ∀ p : ℕ, p.Prime → (p : A) ∉ u.asIdeal ^ (p - 1)) :
    Set.InjOn (reductionHom (u.valuation F) (W := W)) (AddCommGroup.torsion W.Point) := by
  intro P hP Q hQ hPQ
  obtain ⟨m, hm, hmP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  obtain ⟨k, hk, hkQ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  rw [← sub_eq_zero]
  refine eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero_of_forall_prime_dvd u
    (Nat.mul_ne_zero hm.ne' hk.ne') (fun p hp _ ↦ hu p hp) (by rw [map_sub, hPQ, sub_self]) ?_
  rw [nsmul_sub, mul_nsmul, hmP, nsmul_zero, mul_comm m k, mul_nsmul, hkQ, nsmul_zero, sub_zero]

/-- **At good reduction, reduction is injective on the `p`-primary torsion when the ramification
of `p` is small** (Silverman AEC VII.3.1 and IV.6.1): if a prime `p` satisfies `p ∉ u ^ (p - 1)`,
then reduction of points is injective on the points of `W(F)` of `p`-power order. -/
theorem injOn_reductionHom_primaryComponent {p : ℕ} (hp : p.Prime)
    (hpu : (p : A) ∉ u.asIdeal ^ (p - 1)) :
    Set.InjOn (reductionHom (u.valuation F) (W := W))
      (AddCommGroup.primaryComponent W.Point p) := by
  intro P hP Q hQ hPQ
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp (sub_mem hP hQ)
  rw [← sub_eq_zero]
  refine eq_zero_of_reductionHom_eq_zero_of_nsmul_eq_zero_of_forall_prime_dvd u
    (pow_ne_zero n hp.ne_zero) (fun ℓ hℓ hℓp ↦ ?_) (by rw [map_sub, hPQ, sub_self]) hn
  rwa [Nat.prime_eq_prime_of_dvd_pow hℓ hp hℓp]

omit [DecidableEq (ResidueField (u.valuation F).valuationSubring)] in
/-- **At good reduction, the torsion divides the reduced point count when ramification is small
relative to `p`**: if every prime `p` satisfies `p ∉ u ^ (p - 1)`, the order of the torsion
subgroup of `W(F)` divides the number of points of the reduced curve. When the reduced curve has
infinitely many points, `Nat.card` reads `0` there and the statement is vacuous. -/
theorem card_torsion_dvd_card_reduction
    (hu : ∀ p : ℕ, p.Prime → (p : A) ∉ u.asIdeal ^ (p - 1)) :
    Nat.card (AddCommGroup.torsion W.Point) ∣
      Nat.card ((integralModel (u.valuation F).valuationSubring W).map
        (residue (u.valuation F).valuationSubring)).toAffine.Point := by
  classical
  exact AddSubgroup.card_dvd_of_injective
    ((reductionHom (u.valuation F)).comp (AddCommGroup.torsion W.Point).subtype)
    fun P Q hPQ ↦ Subtype.ext (injOn_reductionHom_torsion u hu P.property Q.property hPQ)

end GoodReduction

section Completion

variable (C : WeierstrassCurve (u.adicCompletionIntegers F))
  [DecidableEq (u.adicCompletion F)]
  [DecidableEq (ResidueField
    (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ))).valuationSubring)]

local notation "R_u" =>
  Valuation.valuationSubring
    (Valued.v : Valuation (u.adicCompletion F) (WithZero (Multiplicative ℤ)))

local instance : IsIntegral O_u (C.baseChange F_u) := ⟨C, rfl⟩

local instance : HenselianLocalRing O_u := by
  have : IsAdicComplete (maximalIdeal O_u) O_u :=
    (u.isAdic_maximalIdeal_adicCompletionIntegers (K := F)).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  infer_instance

local instance : HenselianLocalRing R_u :=
  inferInstanceAs (HenselianLocalRing O_u)

section NonsingularReduction

variable [(C.baseChange (u.adicCompletion F)).IsElliptic]

/-- Over the completion, a point with nonsingular reduction lies in the formal kernel of reduction
`E₁` exactly when it reduces to the point at infinity. -/
theorem mem_kerReduction_iff_nonsingularReductionHom_eq_zero
    (P : (C.baseChange F_u).toAffine.nonsingularReduction Valued.v) :
    (P : (C.baseChange F_u).toAffine.Point) ∈ C.kerReduction u ↔
      (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v P = 0 := by
  rw [mem_kerReduction_iff, nonsingularReductionHom_eq_zero_iff, reduction_eq_zero_iff]

/-- Multiplication by an integer nonzero in the residue field is bijective on the kernel of
nonsingular reduction over the completed field. -/
theorem _root_.WeierstrassCurve.nsmul_ker_nonsingularReductionHom_bijective {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal) :
    Function.Bijective
      (fun P : ((C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v).ker ↦ n • P) := by
  -- The formal-kernel API fixes classical equality decisions on the completed field.
  cases Subsingleton.elim (inferInstance : DecidableEq F_u)
    (fun a b ↦ Classical.propDecidable (a = b))
  classical
  let ρ := (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v
  have hns (P : C.kerReduction u) :
      (P : (C.baseChange F_u).toAffine.Point) ∈
        (C.baseChange F_u).toAffine.nonsingularReduction Valued.v := by
    rw [mem_nonsingularReduction_iff, (mem_kerReduction_iff u C).1 P.property,
      Projective.nonsingularLift_iff]
    exact Projective.nonsingular_zero
  let e : ρ.ker ≃+ C.kerReduction u :=
    { toFun := fun P ↦ ⟨P.val.val,
        (mem_kerReduction_iff_nonsingularReductionHom_eq_zero u C P.val).2 P.property⟩
      invFun := fun P ↦ ⟨⟨P, hns P⟩,
        (mem_kerReduction_iff_nonsingularReductionHom_eq_zero u C ⟨P, hns P⟩).1 P.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hd := C.nsmul_kerReduction_bijective u hn
  constructor
  · intro P Q h
    apply e.injective
    apply hd.1
    simpa only [map_nsmul] using congrArg e h
  · intro P
    obtain ⟨Q, hQ⟩ := hd.2 (e P)
    exact ⟨e.symm Q, e.injective (by simpa only [map_nsmul, e.apply_symm_apply] using hQ)⟩

/-- **Prime-to-residue-characteristic torsion with nonsingular reduction lifts uniquely.** Over a
completed discretely valued field, with good or bad reduction, every nonsingular point of the
reduced curve killed by an integer `n` prime to the residue characteristic is the reduction of
exactly one point with nonsingular reduction killed by `n` (Silverman VII.2.1 and VII.3.1). -/
theorem existsUnique_nonsingularReduction_torsion_lift {n : ℕ} (hn : (n : A) ∉ u.asIdeal)
    (Q : ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point)
    (hQ : n • Q = 0) :
    ∃! P : (C.baseChange F_u).toAffine.nonsingularReduction Valued.v,
      n • P = 0 ∧ (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v P = Q := by
  let ρ := (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v
  have hker : Function.Bijective (fun P : ρ.ker ↦ (n : ℤ) • P) := by
    simpa only [natCast_zsmul] using C.nsmul_ker_nonsingularReductionHom_bijective u hn
  -- The additive and ℤ-linear kernels have definitionally equal carriers.
  simpa only [natCast_zsmul, AddMonoidHom.coe_toIntLinearMap] using
    TauCeti.existsUnique_torsion_lift_of_bijective_ker_smul (n : ℤ) ρ.toIntLinearMap
      (nonsingularReductionHom_surjective Valued.v) hker
      Q (by simpa only [natCast_zsmul] using hQ)

/-- **Specialization identifies the prime-to-residue-characteristic torsion with nonsingular
reduction.** Over the completed field, with good or bad reduction, reduction is an isomorphism from
the `n`-torsion of `E₀(F_u)` onto the `n`-torsion of the nonsingular points of the reduced curve,
for `n` prime to the residue characteristic. -/
noncomputable def _root_.WeierstrassCurve.torsionNonsingularReductionAddEquiv
    {n : ℕ} (hn : (n : A) ∉ u.asIdeal) :
    Submodule.torsionBy ℤ ((C.baseChange F_u).toAffine.nonsingularReduction Valued.v) (n : ℤ) ≃+
      Submodule.torsionBy ℤ
        ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point (n : ℤ) := by
  let ρ := (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v
  have hker : Function.Bijective (fun P : ρ.ker ↦ (n : ℤ) • P) := by
    simpa only [natCast_zsmul] using C.nsmul_ker_nonsingularReductionHom_bijective u hn
  -- The additive and ℤ-linear kernels have definitionally equal carriers.
  exact AddEquiv.ofBijective (TauCeti.torsionByMap (n : ℤ) ρ.toIntLinearMap).toAddMonoidHom
    (TauCeti.bijective_torsionByMap_of_bijective_ker_smul (n : ℤ) ρ.toIntLinearMap
      (nonsingularReductionHom_surjective Valued.v)
      hker)

/-- The torsion specialization equivalence with nonsingular reduction sends a point to its
reduction. -/
@[simp]
theorem _root_.WeierstrassCurve.coe_torsionNonsingularReductionAddEquiv_apply {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal)
    (P : Submodule.torsionBy ℤ
      ((C.baseChange F_u).toAffine.nonsingularReduction Valued.v) (n : ℤ)) :
    (C.torsionNonsingularReductionAddEquiv u hn P :
      ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point) =
        (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v P :=
  TauCeti.coe_torsionByMap_apply _ _ _

/-- The inverse torsion specialization equivalence with nonsingular reduction lifts a reduced
point to a point with that reduction. -/
@[simp]
theorem _root_.WeierstrassCurve.nonsingularReductionHom_torsionNonsingularReductionAddEquiv_symm
    {n : ℕ} (hn : (n : A) ∉ u.asIdeal)
    (Q : Submodule.torsionBy ℤ
      ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point (n : ℤ)) :
    (C.baseChange F_u).toAffine.nonsingularReductionHom Valued.v
        ((C.torsionNonsingularReductionAddEquiv u hn).symm Q :
          (C.baseChange F_u).toAffine.nonsingularReduction Valued.v) = Q := by
  have h := congrArg Subtype.val ((C.torsionNonsingularReductionAddEquiv u hn).apply_symm_apply Q)
  simpa only [coe_torsionNonsingularReductionAddEquiv_apply] using h

end NonsingularReduction

variable [C.IsElliptic]

local instance : (C.baseChange F_u).IsElliptic :=
  inferInstanceAs (C.map (algebraMap O_u F_u)).IsElliptic

local instance : ((C.baseChange F_u).integralModel O_u).IsElliptic := by
  rw [integralModel_baseChange_self]
  infer_instance

local instance : (integralModel R_u (C.baseChange F_u).toAffine).IsElliptic :=
  inferInstanceAs (((C.baseChange F_u).integralModel O_u).IsElliptic)

/-- Over the completion, the kernel of the good-reduction homomorphism is the formal kernel
of reduction `E₁`. -/
theorem mem_kerReduction_iff_reductionHom_eq_zero {P : (C.baseChange F_u).toAffine.Point} :
    P ∈ C.kerReduction u ↔ reductionHom Valued.v P = 0 := by
  rw [mem_kerReduction_iff, reductionHom_eq_zero_iff, reduction_eq_zero_iff]

/-- **Prime-to-residue-characteristic torsion lifts uniquely under good reduction.** Over a
completed discretely valued field, every reduced point killed by an integer prime to the
residue characteristic has a unique lift killed by that integer (Silverman VII.3.1). -/
theorem existsUnique_torsion_lift {n : ℕ} (hn : (n : A) ∉ u.asIdeal)
    (Q : ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point)
    (hQ : n • Q = 0) :
    ∃! P : (C.baseChange F_u).toAffine.Point,
      n • P = 0 ∧ reductionHom Valued.v P = Q := by
  -- at good reduction every point has nonsingular reduction
  obtain ⟨P, hP, huniq⟩ := existsUnique_nonsingularReduction_torsion_lift u C hn Q hQ
  refine ⟨P, ⟨congrArg Subtype.val hP.1, (reductionHom_apply _ _ P.property).trans hP.2⟩,
    fun S hS ↦ ?_⟩
  have hS₀ : S ∈ (C.baseChange F_u).toAffine.nonsingularReduction Valued.v := by simp
  exact congrArg Subtype.val (huniq ⟨S, hS₀⟩ ⟨Subtype.ext hS.1,
    (reductionHom_apply _ _ hS₀).symm.trans hS.2⟩)

/-- **Specialization identifies the prime-to-residue-characteristic torsion at good
reduction.** The reduced curve is the actual integral model selected by `reductionHom`.
The source is over the completed field; the analogous assertion over a global field need not
hold. -/
noncomputable def _root_.WeierstrassCurve.torsionReductionAddEquiv
    {n : ℕ} (hn : (n : A) ∉ u.asIdeal) :
    Submodule.torsionBy ℤ (C.baseChange F_u).toAffine.Point (n : ℤ) ≃+
      Submodule.torsionBy ℤ
        ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point (n : ℤ) := by
  let ρ := reductionHom Valued.v (W := (C.baseChange F_u).toAffine)
  have hker : Function.Bijective (fun P : ρ.ker ↦ (n : ℤ) • P) := by
    -- The formal-kernel API fixes classical equality decisions on the completed field.
    cases Subsingleton.elim (inferInstance : DecidableEq F_u)
      (fun a b ↦ Classical.propDecidable (a = b))
    classical
    have heq : ρ.ker = C.kerReduction u := by
      ext P
      exact (mem_kerReduction_iff_reductionHom_eq_zero u C).symm
    rw [heq]
    simpa only [natCast_zsmul] using C.nsmul_kerReduction_bijective u hn
  have hbij : Function.Bijective ((C.baseChange F_u).torsionReduction Valued.v n) := by
    rw [torsionReduction, LinearMap.toAddMonoidHom_coe]
    -- the additive and ℤ-linear kernels of `ρ` have definitionally equal carriers
    exact TauCeti.bijective_torsionByMap_of_bijective_ker_smul (n : ℤ) ρ.toIntLinearMap
      (reductionHom_surjective Valued.v) hker
  exact AddEquiv.ofBijective ((C.baseChange F_u).torsionReduction Valued.v n) hbij

/-- The torsion specialization equivalence sends a point to its reduction. -/
@[simp]
theorem _root_.WeierstrassCurve.coe_torsionReductionAddEquiv_apply {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal)
    (P : Submodule.torsionBy ℤ (C.baseChange F_u).toAffine.Point (n : ℤ)) :
    (C.torsionReductionAddEquiv u hn P :
      ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point) =
        reductionHom Valued.v (W := (C.baseChange F_u).toAffine) P := by
  simp only [torsionReductionAddEquiv, AddEquiv.ofBijective_apply, coe_torsionReduction_apply]

/-- The inverse torsion specialization equivalence lifts a reduced point to a point with
that reduction. -/
@[simp]
theorem _root_.WeierstrassCurve.reductionHom_torsionReductionAddEquiv_symm {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal)
    (Q : Submodule.torsionBy ℤ
      ((integralModel R_u (C.baseChange F_u)).map (residue R_u)).toAffine.Point (n : ℤ)) :
    reductionHom Valued.v (W := (C.baseChange F_u).toAffine)
        ((C.torsionReductionAddEquiv u hn).symm Q : (C.baseChange F_u).toAffine.Point) = Q := by
  have h := congrArg Subtype.val ((C.torsionReductionAddEquiv u hn).apply_symm_apply Q)
  simpa only [coe_torsionReductionAddEquiv_apply] using h

end Completion

section BadReduction

variable [IsIntegral (u.valuation F).valuationSubring W] [DecidableEq F]

/-- **At bad reduction, nonsingular reduction has no torsion prime to `u` in its kernel**
(Silverman AEC VII.3.1(b)): a point in `E₀(F)` killed by an integer `n ∉ u` that reduces to the
point at infinity is the point at infinity. -/
theorem eq_zero_of_nonsingularReductionHom_eq_zero_of_nsmul_eq_zero {n : ℕ}
    [DecidableEq (ResidueField (u.valuation F).valuationSubring)]
    (hn : (n : A) ∉ u.asIdeal) {P : W.nonsingularReduction (u.valuation F)}
    (hP : W.nonsingularReductionHom (u.valuation F) P = 0) (h : n • (P : W.Point) = 0) :
    P = 0 :=
  eq_zero_of_nonsingularReductionHom_eq_zero_of_zsmul_eq_zero (u.valuation F) (n := n)
    (by simpa using (u.valuation_eq_one_iff_notMem (K := F)).mpr hn) hP (by rwa [natCast_zsmul])

/-- **At bad reduction, the `n`-torsion with nonsingular reduction is small** (Silverman AEC
VII.7.1): if the integral model of `W` at `u` has singular reduction, then for `n ∉ u` the number of
points of `W(F)[n]` with nonsingular reduction divides `n`. In particular `E₀(F) ∩ W(F)[n]` is
never all of `(ℤ / n)²` for `n > 1`. -/
theorem natCard_nonsingularReduction_inf_torsionBy_dvd (hΔ : u.valuation F W.Δ < 1) {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal) :
    Nat.card ↥(W.nonsingularReduction (u.valuation F) ⊓ AddSubgroup.torsionBy W.Point n) ∣ n := by
  classical
  -- the reduced curve is singular, and `n` is invertible over the residue field
  have hΔk : ((integralModel (u.valuation F).valuationSubring W).map
      (residue (u.valuation F).valuationSubring)).Δ = 0 := by
    rw [map_Δ, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    rwa [← integralModel_Δ_eq (u.valuation F).valuationSubring W,
      ValuationSubring.algebraMap_apply] at hΔ
  have hnk := (u.natCast_residueField_valuationSubring_eq_zero_iff (K := F) n).not.2 hn
  -- reduction is injective on the `n`-torsion with nonsingular reduction
  let ρ := (W.nonsingularReductionHom (u.valuation F)).comp
    (AddSubgroup.inclusion (inf_le_left (b := AddSubgroup.torsionBy W.Point n)))
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero ρ).2 fun P hP ↦ ?_
    have hP' := eq_zero_of_nonsingularReductionHom_eq_zero_of_nsmul_eq_zero u hn hP
      ((AddSubgroup.torsionBy.nsmul_iff (A := W.Point)).1 P.property.2)
    have hPval := congrArg
      (fun Q : W.nonsingularReduction (u.valuation F) ↦ (Q : W.Point)) hP'
    exact Subtype.ext hPval
  -- and its image consists of `n`-torsion points of the singular reduced curve
  have hρn (P) : ρ P ∈ AddSubgroup.torsionBy _ n := by
    have hnP : n • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 P.property.2)
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hnP, _root_.map_zero]
  exact (AddSubgroup.card_dvd_of_injective (ρ.codRestrict _ hρn)
    fun P Q h ↦ hρ (congrArg Subtype.val h)).trans (natCard_torsionBy_dvd_of_Δ_eq_zero hΔk hnk)

/-- **At additive reduction, `E₀` has no torsion prime to `u`** (Silverman AEC III.2.5 and
VII.3.1): if the reduction of the integral model of `W` at `u` is a cuspidal cubic, with `Δ = 0` and
`c₄ = 0`, then for `n ∉ u` the only point of `W(F)[n]` with nonsingular reduction is the point at
infinity. -/
theorem nonsingularReduction_inf_torsionBy_eq_bot
    (hΔ : ((integralModel (u.valuation F).valuationSubring W).map
      (residue (u.valuation F).valuationSubring)).Δ = 0)
    (hc₄ : ((integralModel (u.valuation F).valuationSubring W).map
      (residue (u.valuation F).valuationSubring)).c₄ = 0) {n : ℕ} (hn : (n : A) ∉ u.asIdeal) :
    W.nonsingularReduction (u.valuation F) ⊓ AddSubgroup.torsionBy W.Point n = ⊥ := by
  classical
  refine eq_bot_iff.2 fun P ⟨hP₀, hP⟩ ↦ ?_
  have hnP : n • P = 0 := AddSubgroup.torsionBy.nsmul_iff.1 hP
  -- the reduction of `P` is an `n`-torsion point of the cusp, hence the point at infinity
  have hρ : W.nonsingularReductionHom (u.valuation F) ⟨P, hP₀⟩ = 0 := by
    have hmem : W.nonsingularReductionHom (u.valuation F) ⟨P, hP₀⟩ ∈
        AddSubgroup.torsionBy _ n := by
      have h0 : n • (⟨P, hP₀⟩ : W.nonsingularReduction (u.valuation F)) = 0 := Subtype.ext hnP
      rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, h0, _root_.map_zero]
    have hnk := (u.natCast_residueField_valuationSubring_eq_zero_iff (K := F) n).not.2 hn
    rwa [torsionBy_eq_bot_of_Δ_eq_zero_of_c₄_eq_zero hΔ hc₄ hnk, AddSubgroup.mem_bot] at hmem
  exact AddSubgroup.mem_bot.2
    (congrArg Subtype.val (eq_zero_of_nonsingularReductionHom_eq_zero_of_nsmul_eq_zero u hn hρ hnP))

/-- **At bad reduction, torsion forces a large index of `E₀`** (Silverman AEC VII.7.1): if the
integral model of `W` at `u` has singular reduction, then for `n ∉ u` the number of points of
`W(F)[n]` divides `n · [E(F) : E₀(F)]`, where `E₀(F)` is the subgroup of points with nonsingular
reduction. -/
theorem natCard_torsionBy_dvd_mul_index_nonsingularReduction (hΔ : u.valuation F W.Δ < 1) {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal) :
    Nat.card (AddSubgroup.torsionBy W.Point n) ∣
      n * (W.nonsingularReduction (u.valuation F)).index := by
  rw [← (W.nonsingularReduction (u.valuation F)).relIndex_mul_card
    (AddSubgroup.torsionBy W.Point n), mul_comm n]
  exact mul_dvd_mul (AddSubgroup.relIndex_dvd_index_of_normal _ _)
    (natCard_nonsingularReduction_inf_torsionBy_dvd u hΔ hn)

/-- **At bad reduction, full `n`-torsion forces `n` to divide the index of `E₀`** (Silverman AEC
VII.7.1): if the integral model of `W` at `u` has singular reduction and `W(F)[n]` has `n²` points
for some `n ∉ u`, then `n` divides `[E(F) : E₀(F)]`. In particular, when that index is finite,
`n` is at most the index: full torsion of order prime to `u` beyond the index excludes bad
reduction. -/
theorem dvd_index_nonsingularReduction (hΔ : u.valuation F W.Δ < 1) {n : ℕ}
    (hn : (n : A) ∉ u.asIdeal) (h : Nat.card (AddSubgroup.torsionBy W.Point n) = n ^ 2) :
    n ∣ (W.nonsingularReduction (u.valuation F)).index := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have := natCard_torsionBy_dvd_mul_index_nonsingularReduction u hΔ hn
  rw [h, sq] at this
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn0)).1 this

end BadReduction

end WeierstrassCurve.Affine.Point

end
