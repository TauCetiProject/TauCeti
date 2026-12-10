/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.NumberTheory.BinaryQuartic.Height
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Real

/-!
# Archimedean masses of elliptic families

Bhargava and Shankar compute the average size of the `2`-Selmer group of elliptic curves over `ℚ`
as a product of local masses, one for each place. At the real place a family is described by a
set `S ⊆ ℝ²` of invariant pairs `(I, J)`, its set of signs: `{Δ > 0}`, `{Δ < 0}` or `{Δ ≠ 0}`,
where `Δ(I, J) = (4I³ - J²)/27`. Its archimedean masses at height `X` are

* `M_∞(S; X) = ∫_{(I, J) ∈ S, H(I, J) < X} dI dJ`
  (`TauCeti.EllipticFamily.archimedeanMass`), and
* `M_∞(V, S; X) = ∫_{(I, J) ∈ S, H(I, J) < X} #(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2] dI dJ`
  (`TauCeti.EllipticFamily.archimedeanSelmerMass`),

where `H(I, J) = max (|I|³, J²/4)` is the invariant height (`TauCeti.BinaryQuartic.pairHeight`) and
`E = E^{I,J}` is the curve `y² = x³ - (I/3) x - J/27`, the curve `y² = x³ + Ax + B` at
`(I, J) = (-3A, -27B)`. The first is the real factor of the number of curves of height below `X`,
the second that of the number of their `2`-Selmer elements, counted as orbits of binary quartic
forms with invariants `(I, J)`.

The weight `H(t²I, t³J) = t⁶ H(I, J)` makes both masses homogeneous of degree `5/6` in `X` for
every `S` stable under `(I, J) ↦ (t²I, t³J)` for `t > 0`, as each set of signs is
(`TauCeti.EllipticFamily.archimedeanMass_eq_rpow_mul`); if such an `S` is also open and nonempty,
they are positive for `X > 0`.
The three sets of signs have masses `(8/5) X^(5/6)`, `(32/5) X^(5/6)` and `8 X^(5/6)`: the region
`H < 1` is the box `|I| < 1, |J| < 2` of area `8`, and its part with `Δ > 0` is
`0 < I < 1, |J| < 2 I^(3/2)`, of area `∫₀¹ 4 I^(3/2) dI = 8/5`.

Off the null curve `Δ = 0`, the integrand of the Selmer mass is `1/2`
(`TauCeti.EllipticFamily.realTwoDescentRatio_eq_one_half`): `#E(ℝ)[2]` is twice `#(E(ℝ) ⧸ 2E(ℝ))`,
with values `4` and `2` when `Δ > 0` and `2` and `1` when `Δ < 0`. Hence
`M_∞(V, S; X) = M_∞(S; X) / 2` for every `S`
(`TauCeti.EllipticFamily.archimedeanSelmerMass_eq_archimedeanMass_div_two`).
This is the archimedean factor `1/2` of Bhargava and Shankar's computation, in which it cancels
the factor `2` of the `2`-adic Selmer mass.

## Main definitions

* `TauCeti.EllipticFamily.realTwoDescentRatio`: `#(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2]` for `E = E^{I,J}`.
* `TauCeti.EllipticFamily.archimedeanMass`: `M_∞(S; X)`.
* `TauCeti.EllipticFamily.archimedeanSelmerMass`: `M_∞(V, S; X)`.

## Main results

* `TauCeti.EllipticFamily.archimedeanMass_pow_six_mul` and
  `TauCeti.EllipticFamily.archimedeanMass_eq_rpow_mul`: `M_∞(S; X) = X^(5/6) M_∞(S; 1)`.
* `TauCeti.EllipticFamily.archimedeanMass_pos`: `M_∞(S; X) > 0` for a nonempty open `S`.
* `TauCeti.EllipticFamily.archimedeanMass_setOf_disc_pos`,
  `TauCeti.EllipticFamily.archimedeanMass_setOf_disc_neg` and
  `TauCeti.EllipticFamily.archimedeanMass_setOf_disc_ne_zero`: the three sets of signs have masses
  `(8/5) X^(5/6)`, `(32/5) X^(5/6)` and `8 X^(5/6)`.
* `TauCeti.EllipticFamily.archimedeanSelmerMass_eq_archimedeanMass_div_two`:
  `M_∞(V, S; X) = M_∞(S; X) / 2`.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242,
  §2.4, (24)–(25); §3.5, (68)–(69); §3.6, (74).
-/

public section

open MeasureTheory Set WeierstrassCurve TauCeti.BinaryQuartic

namespace TauCeti

namespace EllipticFamily

/-! ### The archimedean two-descent ratio -/

/-- The archimedean two-descent ratio `#(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2]` of the curve
`E^{I,J} : y² = x³ - (I/3) x - J/27`, the integrand of the archimedean Selmer mass. It is `1/2`
whenever `4I³ ≠ J²` (`TauCeti.EllipticFamily.realTwoDescentRatio_eq_one_half`); on the null curve
`4I³ = J²` the curve is singular and the ratio is that of its group of nonsingular points. -/
noncomputable def realTwoDescentRatio (I J : ℝ) : ℝ :=
  ((nsmulAddMonoidHom (α := (shortCurve (-(I / 3)) (-(J / 27))).toAffine.Point) 2).range.index :
      ℝ) /
    Nat.card (Submodule.torsionBy ℤ (shortCurve (-(I / 3)) (-(J / 27))).toAffine.Point 2)

/-- `TauCeti.EllipticFamily.realTwoDescentRatio`, unfolded. -/
theorem realTwoDescentRatio_def (I J : ℝ) :
    realTwoDescentRatio I J =
      ((nsmulAddMonoidHom (α := (shortCurve (-(I / 3)) (-(J / 27))).toAffine.Point) 2).range.index :
          ℝ) /
        Nat.card (Submodule.torsionBy ℤ (shortCurve (-(I / 3)) (-(J / 27))).toAffine.Point 2) :=
  (rfl)

/-- **The archimedean two-descent ratio is one half**: if `4I³ ≠ J²`, then `E^{I,J}` is an
elliptic curve over `ℝ` with `#(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2] = 1/2`: the two orders are `2` and `4`
when `4I³ > J²`, and `1` and `2` when `4I³ < J²`. -/
theorem realTwoDescentRatio_eq_one_half {I J : ℝ} (h : 4 * I ^ 3 - J ^ 2 ≠ 0) :
    realTwoDescentRatio I J = 1 / 2 := by
  have : (shortCurve (-(I / 3)) (-(J / 27))).IsElliptic := by
    rw [isElliptic_iff_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    exact fun h' ↦ h (by linear_combination (-27 : ℝ) * h')
  rw [realTwoDescentRatio_def, index_range_nsmul_two_eq_realComponentCount,
    natCard_torsionBy_two_eq_two_mul_realComponentCount]
  have hc : ((shortCurve (-(I / 3)) (-(J / 27))).realComponentCount : ℝ) ≠ 0 := by
    exact_mod_cast realComponentCount_ne_zero
  push_cast
  field_simp

/-- The discriminant curve `4I³ = J²` is a Lebesgue-null subset of `ℝ²`: each vertical slice has
at most two points. -/
private theorem volume_setOf_disc_eq_zero :
    volume {p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 = 0} = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  refine Filter.Eventually.of_forall fun I ↦ ?_
  refine Set.Finite.measure_zero
    (((Set.finite_singleton √(4 * I ^ 3)).insert (-√(4 * I ^ 3))).subset fun J hJ ↦ ?_) _
  have hJ' : |J| = √(4 * I ^ 3) := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    simp only [mem_preimage, mem_ofPred_eq] at hJ
    linarith
  rcases (abs_eq (Real.sqrt_nonneg _)).mp hJ' with hJ'' | hJ'' <;> simp [hJ'']

/-- The archimedean two-descent ratio is `1/2` at almost every invariant pair. -/
theorem ae_realTwoDescentRatio_eq_one_half :
    ∀ᵐ p : ℝ × ℝ, realTwoDescentRatio p.1 p.2 = 1 / 2 :=
  ae_iff.2 <| measure_mono_null
    (fun _ hp ↦ by_contra fun h ↦ hp (realTwoDescentRatio_eq_one_half h)) volume_setOf_disc_eq_zero

/-! ### Archimedean masses -/

/-- The **archimedean mass** `M_∞(S; X)` of a set `S ⊆ ℝ²` of invariant pairs `(I, J)`: the
Lebesgue measure of the pairs in `S` of invariant height `H(I, J) = max (|I|³, J²/4)` below `X`. -/
noncomputable def archimedeanMass (S : Set (ℝ × ℝ)) (X : ℝ) : ℝ :=
  volume.real (S ∩ {p | pairHeight p.1 p.2 < X})

/-- `TauCeti.EllipticFamily.archimedeanMass`, unfolded. -/
theorem archimedeanMass_def (S : Set (ℝ × ℝ)) (X : ℝ) :
    archimedeanMass S X = volume.real (S ∩ {p | pairHeight p.1 p.2 < X}) :=
  (rfl)

/-- The **archimedean Selmer mass** `M_∞(V, S; X)` of a set `S ⊆ ℝ²` of invariant pairs: the
integral of `#(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2]`, for `E = E^{I,J}`, over the pairs in `S` of invariant
height below `X`. It is half the archimedean mass
(`TauCeti.EllipticFamily.archimedeanSelmerMass_eq_archimedeanMass_div_two`). -/
noncomputable def archimedeanSelmerMass (S : Set (ℝ × ℝ)) (X : ℝ) : ℝ :=
  ∫ p in S ∩ {p | pairHeight p.1 p.2 < X}, realTwoDescentRatio p.1 p.2

/-- `TauCeti.EllipticFamily.archimedeanSelmerMass`, unfolded. -/
theorem archimedeanSelmerMass_def (S : Set (ℝ × ℝ)) (X : ℝ) :
    archimedeanSelmerMass S X =
      ∫ p in S ∩ {p | pairHeight p.1 p.2 < X}, realTwoDescentRatio p.1 p.2 :=
  (rfl)

/-- The archimedean mass is nonnegative. -/
theorem archimedeanMass_nonneg (S : Set (ℝ × ℝ)) (X : ℝ) : 0 ≤ archimedeanMass S X :=
  measureReal_nonneg

/-- The archimedean mass vanishes at heights `X ≤ 0`, below which there are no pairs. -/
theorem archimedeanMass_of_nonpos (S : Set (ℝ × ℝ)) {X : ℝ} (hX : X ≤ 0) :
    archimedeanMass S X = 0 := by
  have : S ∩ {p : ℝ × ℝ | pairHeight p.1 p.2 < X} = ∅ :=
    eq_empty_of_forall_notMem fun p hp ↦ (hp.2.trans_le hX).not_ge (pairHeight_nonneg _ _)
  rw [archimedeanMass_def, this, measureReal_empty]

/-- The pairs of invariant height below `X` form a set of finite measure: they lie in the box
`|I| ≤ X^(1/3)`, `|J| ≤ 2 √X`. -/
private theorem volume_setOf_pairHeight_lt_ne_top (X : ℝ) :
    volume {p : ℝ × ℝ | pairHeight p.1 p.2 < X} ≠ ⊤ := by
  refine ne_top_of_le_ne_top ((isCompact_Icc (a := -X ^ (1 / 3 : ℝ)) (b := X ^ (1 / 3 : ℝ))).prod
    (isCompact_Icc (a := -(2 * √X)) (b := 2 * √X))).measure_lt_top.ne
    (measure_mono fun p hp ↦ ?_)
  exact ⟨abs_le.mp (abs_le_rpow_of_pairHeight_le (le_of_lt hp)),
    abs_le.mp (abs_le_two_mul_sqrt_of_pairHeight_le (le_of_lt hp))⟩

/-- **Weighted homogeneity of the archimedean mass**: if `S` is stable under
`(I, J) ↦ (t²I, t³J)` for every `t > 0`, as every set of signs is, then
`M_∞(S; t⁶X) = t⁵ M_∞(S; X)`. The map `(I, J) ↦ (t²I, t³J)` has determinant `t⁵` and multiplies the
height by `t⁶`. -/
theorem archimedeanMass_pow_six_mul {S : Set (ℝ × ℝ)}
    (hS : ∀ t : ℝ, 0 < t → ∀ p ∈ S, (t ^ 2 * p.1, t ^ 3 * p.2) ∈ S) {t : ℝ} (ht : 0 < t)
    (X : ℝ) : archimedeanMass S (t ^ 6 * X) = t ^ 5 * archimedeanMass S X := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (t ^ 2 • LinearMap.id).prodMap (t ^ 3 • LinearMap.id)
  have hdet : LinearMap.det L = t ^ 5 := by
    simp only [L, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
    ring
  have hpre : L ⁻¹' (S ∩ {p | pairHeight p.1 p.2 < t ^ 6 * X}) =
      S ∩ {p | pairHeight p.1 p.2 < X} := by
    ext ⟨I, J⟩
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, L, LinearMap.prodMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, pairHeight_sq_mul_pow_three_mul]
    refine and_congr ⟨fun h ↦ ?_, hS t ht (I, J)⟩ (mul_lt_mul_iff_right₀ (by positivity))
    have := hS t⁻¹ (inv_pos.2 ht) _ h
    rwa [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow,
      one_pow, one_mul, one_mul] at this
  -- `volume` on `ℝ × ℝ` is the product measure `volume.prod volume`, an additive Haar measure.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (ℝ × ℝ))
    (by rw [hdet]; positivity : LinearMap.det L ≠ 0) (S ∩ {p | pairHeight p.1 p.2 < t ^ 6 * X})
  rw [hpre, hdet] at h
  rw [archimedeanMass_def, archimedeanMass_def, measureReal_def, measureReal_def, h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **The archimedean mass is homogeneous of degree `5/6`**: if `S` is stable under
`(I, J) ↦ (t²I, t³J)` for every `t > 0`, then `M_∞(S; X) = X^(5/6) M_∞(S; 1)` for `X ≥ 0`. -/
theorem archimedeanMass_eq_rpow_mul {S : Set (ℝ × ℝ)}
    (hS : ∀ t : ℝ, 0 < t → ∀ p ∈ S, (t ^ 2 * p.1, t ^ 3 * p.2) ∈ S) {X : ℝ} (hX : 0 ≤ X) :
    archimedeanMass S X = X ^ (5 / 6 : ℝ) * archimedeanMass S 1 := by
  rcases hX.eq_or_lt with rfl | hX
  · rw [archimedeanMass_of_nonpos S le_rfl, Real.zero_rpow (by norm_num), zero_mul]
  have key (n : ℕ) : (X ^ (1 / 6 : ℝ)) ^ n = X ^ (n / 6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
    ring_nf
  have h := archimedeanMass_pow_six_mul hS (Real.rpow_pos_of_pos hX (1 / 6)) 1
  rw [mul_one, key, key] at h
  norm_num at h
  exact h

/-- **The archimedean mass of a nonempty open set of signs is positive**: if `S` is open,
nonempty and stable under `(I, J) ↦ (t²I, t³J)` for every `t > 0`, then `M_∞(S; X) > 0` for every
`X > 0`. Scaling a point of `S` down gives a point of `S` of height below `X`. -/
theorem archimedeanMass_pos {S : Set (ℝ × ℝ)} (hSo : IsOpen S) (hSne : S.Nonempty)
    (hS : ∀ t : ℝ, 0 < t → ∀ p ∈ S, (t ^ 2 * p.1, t ^ 3 * p.2) ∈ S) {X : ℝ} (hX : 0 < X) :
    0 < archimedeanMass S X := by
  obtain ⟨p, hp⟩ := hSne
  set h := pairHeight p.1 p.2
  have h0 : 0 ≤ h := pairHeight_nonneg _ _
  set t := min 1 (X / (h + 1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htX : t * (h + 1) ≤ X := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht6 : t ^ 6 ≤ t := pow_le_of_le_one ht.le ht1 (by norm_num)
  have hq : (t ^ 2 * p.1, t ^ 3 * p.2) ∈ S ∩ {p | pairHeight p.1 p.2 < X} := by
    refine ⟨hS t ht p hp, ?_⟩
    rw [mem_ofPred_eq, pairHeight_sq_mul_pow_three_mul]
    nlinarith [mul_le_mul_of_nonneg_right ht6 h0]
  have hopen : IsOpen (S ∩ {p : ℝ × ℝ | pairHeight p.1 p.2 < X}) :=
    hSo.inter (isOpen_lt continuous_pairHeight continuous_const)
  exact ENNReal.toReal_pos (hopen.measure_pos volume ⟨_, hq⟩).ne'
    (ne_top_of_le_ne_top (volume_setOf_pairHeight_lt_ne_top X) (measure_mono inter_subset_right))

/-! ### The three sets of signs -/

/-- `4(t²I)³ - (t³J)² = t⁶ (4I³ - J²)`: the discriminant is weighted homogeneous of degree `6`. -/
private theorem disc_sq_mul_pow_three_mul (t I J : ℝ) :
    4 * (t ^ 2 * I) ^ 3 - (t ^ 3 * J) ^ 2 = t ^ 6 * (4 * I ^ 3 - J ^ 2) := by
  ring

/-- The pairs of height below one form the box `|I| < 1`, `|J| < 2`. -/
private theorem setOf_pairHeight_lt_one :
    {p : ℝ × ℝ | pairHeight p.1 p.2 < 1} = Ioo (-1) 1 ×ˢ Ioo (-2) 2 := by
  ext ⟨I, J⟩
  simp only [mem_ofPred_eq, pairHeight_def, max_lt_iff, mem_prod, mem_Ioo, ← abs_lt]
  refine and_congr (pow_lt_one_iff_of_nonneg (abs_nonneg I) three_ne_zero) ?_
  rw [div_lt_one four_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

/-- The box `H < 1` has area `8`. -/
private theorem volume_real_setOf_pairHeight_lt_one :
    volume.real {p : ℝ × ℝ | pairHeight p.1 p.2 < 1} = 8 := by
  rw [setOf_pairHeight_lt_one, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- For `I ≥ 0`, `(2 I^(3/2))² = 4 I³`. -/
private theorem two_mul_rpow_sq {I : ℝ} (hI : 0 ≤ I) : (2 * I ^ (3 / 2 : ℝ)) ^ 2 = 4 * I ^ 3 := by
  rw [mul_pow, ← Real.rpow_mul_natCast hI]
  norm_num

/-- The pairs of height below one with `4I³ > J²` form the region `0 < I < 1`, `|J| < 2 I^(3/2)`.
-/
private theorem setOf_disc_pos_inter_eq_regionBetween :
    {p : ℝ × ℝ | 0 < 4 * p.1 ^ 3 - p.2 ^ 2} ∩ {p | pairHeight p.1 p.2 < 1} =
      regionBetween (fun I ↦ -(2 * I ^ (3 / 2 : ℝ))) (fun I ↦ 2 * I ^ (3 / 2 : ℝ)) (Ioo 0 1) := by
  ext ⟨I, J⟩
  simp only [mem_inter_iff, mem_ofPred_eq, regionBetween, mem_Ioo, pairHeight_def, max_lt_iff]
  constructor
  · rintro ⟨hΔ, hI, -⟩
    have hI0 : 0 < I := by
      by_contra hI0
      nlinarith [sq_nonneg J, sq_nonneg I, mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hI0)
        (sq_nonneg I)]
    have hJ := abs_lt_of_sq_lt_sq (a := J) (by rw [two_mul_rpow_sq hI0.le]; linarith)
      (by positivity)
    exact ⟨⟨hI0, (abs_lt.mp ((pow_lt_one_iff_of_nonneg (abs_nonneg I) three_ne_zero).mp hI)).2⟩,
      abs_lt.mp hJ⟩
  · rintro ⟨⟨hI0, hI1⟩, hJ₁, hJ₂⟩
    have hJ : J ^ 2 < 4 * I ^ 3 := two_mul_rpow_sq hI0.le ▸ sq_lt_sq' hJ₁ hJ₂
    have hI3 : I ^ 3 < 1 := pow_lt_one₀ hI0.le hI1 three_ne_zero
    exact ⟨by linarith, by rwa [abs_of_pos hI0], by linarith⟩

/-- The region `H < 1`, `4I³ > J²` has area `∫₀¹ 4 I^(3/2) dI = 8/5`. -/
private theorem volume_real_setOf_disc_pos_inter :
    volume.real ({p : ℝ × ℝ | 0 < 4 * p.1 ^ 3 - p.2 ^ 2} ∩ {p | pairHeight p.1 p.2 < 1}) =
      8 / 5 := by
  have hcont : Continuous fun I : ℝ ↦ 2 * I ^ (3 / 2 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hint {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo 0 1) :=
    hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hval : ∫ I in Ioo (0 : ℝ) 1, ((fun I : ℝ ↦ 2 * I ^ (3 / 2 : ℝ)) -
      fun I : ℝ ↦ -(2 * I ^ (3 / 2 : ℝ))) I = 8 / 5 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [Pi.sub_apply, sub_neg_eq_add, ← two_mul, ← mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [setOf_disc_pos_inter_eq_regionBetween, measureReal_def, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral (hint (f := fun I ↦ -(2 * I ^ (3 / 2 : ℝ))) hcont.neg)
      (hint hcont) measurableSet_Ioo
      fun I hI ↦ by have := Real.rpow_nonneg hI.1.le (3 / 2 : ℝ); linarith,
    hval, ENNReal.toReal_ofReal (by norm_num)]

/-- Away from the null curve `4I³ = J²`, the pairs of height below one split into those with
`4I³ > J²` and those with `4I³ < J²`. -/
private theorem setOf_disc_ne_zero_inter_eq_union :
    {p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 ≠ 0} ∩ {p | pairHeight p.1 p.2 < 1} =
      ({p : ℝ × ℝ | 0 < 4 * p.1 ^ 3 - p.2 ^ 2} ∩ {p | pairHeight p.1 p.2 < 1}) ∪
        ({p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 < 0} ∩ {p | pairHeight p.1 p.2 < 1}) := by
  rw [← union_inter_distrib_right]
  congr 1
  ext p
  simp only [mem_ofPred_eq, mem_union, ne_iff_lt_or_gt, or_comm]

/-- The region `H < 1`, `4I³ ≠ J²` has area `8`: removing the null curve `4I³ = J²` from the box
does not change its area. -/
private theorem volume_real_setOf_disc_ne_zero_inter :
    volume.real ({p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 ≠ 0} ∩ {p | pairHeight p.1 p.2 < 1}) = 8 := by
  have h : {p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 ≠ 0} ∩ {p | pairHeight p.1 p.2 < 1} =
      {p : ℝ × ℝ | pairHeight p.1 p.2 < 1} \ {p | 4 * p.1 ^ 3 - p.2 ^ 2 = 0} := by
    ext p
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq, and_comm]
  rw [h, measureReal_sdiff_null (by rw [measureReal_def, volume_setOf_disc_eq_zero,
    ENNReal.toReal_zero]) (by rw [volume_setOf_disc_eq_zero]; exact ENNReal.zero_ne_top),
    volume_real_setOf_pairHeight_lt_one]

/-- The region `H < 1`, `4I³ < J²` has area `8 - 8/5 = 32/5`. -/
private theorem volume_real_setOf_disc_neg_inter :
    volume.real ({p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 < 0} ∩ {p | pairHeight p.1 p.2 < 1}) =
      32 / 5 := by
  have hfin (T : Set (ℝ × ℝ)) : volume (T ∩ {p | pairHeight p.1 p.2 < 1}) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_setOf_pairHeight_lt_ne_top 1) (measure_mono inter_subset_right)
  have h := volume_real_setOf_disc_ne_zero_inter
  rw [setOf_disc_ne_zero_inter_eq_union, measureReal_union ?_ ?_ (hfin _) (hfin _),
    volume_real_setOf_disc_pos_inter] at h
  · linarith
  · refine (Set.disjoint_left.2 fun _ h₁ h₂ ↦ ?_).mono inter_subset_left inter_subset_left
    simp only [mem_ofPred_eq] at h₁ h₂
    linarith
  · exact ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_pairHeight continuous_const)).measurableSet

/-- **The archimedean mass of the curves with `Δ > 0`** is `(8/5) X^(5/6)` for `X ≥ 0`. -/
theorem archimedeanMass_setOf_disc_pos {X : ℝ} (hX : 0 ≤ X) :
    archimedeanMass {p : ℝ × ℝ | 0 < 4 * p.1 ^ 3 - p.2 ^ 2} X = 8 / 5 * X ^ (5 / 6 : ℝ) := by
  rw [archimedeanMass_eq_rpow_mul (fun t ht p hp ↦ ?_) hX, archimedeanMass_def,
    volume_real_setOf_disc_pos_inter, mul_comm]
  simp only [mem_ofPred_eq, disc_sq_mul_pow_three_mul] at hp ⊢
  positivity

/-- **The archimedean mass of the curves with `Δ < 0`** is `(32/5) X^(5/6)` for `X ≥ 0`. -/
theorem archimedeanMass_setOf_disc_neg {X : ℝ} (hX : 0 ≤ X) :
    archimedeanMass {p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 < 0} X = 32 / 5 * X ^ (5 / 6 : ℝ) := by
  rw [archimedeanMass_eq_rpow_mul (fun t ht p hp ↦ ?_) hX, archimedeanMass_def,
    volume_real_setOf_disc_neg_inter, mul_comm]
  simp only [mem_ofPred_eq, disc_sq_mul_pow_three_mul] at hp ⊢
  exact mul_neg_of_pos_of_neg (by positivity) hp

/-- **The archimedean mass of all curves**, those with `Δ ≠ 0`, is `8 X^(5/6)` for `X ≥ 0`, the
sum of the masses `(8/5) X^(5/6)` and `(32/5) X^(5/6)` of the two signs. -/
theorem archimedeanMass_setOf_disc_ne_zero {X : ℝ} (hX : 0 ≤ X) :
    archimedeanMass {p : ℝ × ℝ | 4 * p.1 ^ 3 - p.2 ^ 2 ≠ 0} X = 8 * X ^ (5 / 6 : ℝ) := by
  rw [archimedeanMass_eq_rpow_mul (fun t ht p hp ↦ ?_) hX, archimedeanMass_def,
    volume_real_setOf_disc_ne_zero_inter, mul_comm]
  simp only [mem_ofPred_eq, disc_sq_mul_pow_three_mul] at hp ⊢
  exact mul_ne_zero (by positivity) hp

/-! ### The archimedean Selmer mass -/

/-- **The archimedean Selmer mass is half the archimedean mass**:
`M_∞(V, S; X) = M_∞(S; X) / 2` for every set `S` of invariant pairs and every `X`, because the
integrand `#(E(ℝ) ⧸ 2E(ℝ)) / #E(ℝ)[2]` is `1/2` off the null curve `4I³ = J²`. -/
theorem archimedeanSelmerMass_eq_archimedeanMass_div_two (S : Set (ℝ × ℝ)) (X : ℝ) :
    archimedeanSelmerMass S X = archimedeanMass S X / 2 := by
  rw [archimedeanSelmerMass_def,
    integral_congr_ae (ae_restrict_of_ae ae_realTwoDescentRatio_eq_one_half), setIntegral_const,
    smul_eq_mul, archimedeanMass_def]
  ring

/-- **The archimedean Selmer mass is homogeneous of degree `5/6`**: if `S` is stable under
`(I, J) ↦ (t²I, t³J)` for every `t > 0`, then `M_∞(V, S; X) = X^(5/6) M_∞(V, S; 1)` for `X ≥ 0`.
-/
theorem archimedeanSelmerMass_eq_rpow_mul {S : Set (ℝ × ℝ)}
    (hS : ∀ t : ℝ, 0 < t → ∀ p ∈ S, (t ^ 2 * p.1, t ^ 3 * p.2) ∈ S) {X : ℝ} (hX : 0 ≤ X) :
    archimedeanSelmerMass S X = X ^ (5 / 6 : ℝ) * archimedeanSelmerMass S 1 := by
  rw [archimedeanSelmerMass_eq_archimedeanMass_div_two,
    archimedeanSelmerMass_eq_archimedeanMass_div_two, archimedeanMass_eq_rpow_mul hS hX]
  ring

end EllipticFamily

end TauCeti
