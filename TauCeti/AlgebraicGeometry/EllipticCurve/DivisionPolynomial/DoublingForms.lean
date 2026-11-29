/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.AbsoluteValue
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Homogenize
import TauCeti.RingTheory.Polynomial.Resultant.NonarchimedeanBounds

/-!
# Quartic doubling forms of the pointed Weierstrass model

For `y² + cxy = x³ + x`, the degree-four forms for doubling the `x` coordinate act on
pairs `(u, w)` with affine coordinate `u / w`. Over a nonarchimedean ring, when the
discriminant has absolute value one, doubling raises the maximum coordinate absolute value
to its fourth power. A nonzero pair whose maximum repeats at two iterates thus has maximum one.

The coordinate order and norm identity are those of `New.doublingForms` and
`New.norm_doublingForms` in `Lib/CM/Integrality/Doubling.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
We use `WeierstrassCurve.binaryResultant_Φ_two_ΨSq_two` and
`IsNonarchimedean.iSup_eval_eq_pow_of_binaryResultant` for the good-reduction argument.
-/

public section

namespace TauCeti

/-- The homogeneous doubling forms for `y² + cxy = x³ + x` in the coordinate convention
`(u, w) ↦ u / w`: first the numerator, then the denominator for the doubled coordinate. -/
def doublingForms {R : Type*} [CommRing R] (c : R) (p : R × R) : R × R :=
  ((p.1 ^ 2 - p.2 ^ 2) ^ 2, p.1 * p.2 * (4 * p.1 ^ 2 + c ^ 2 * p.1 * p.2 + 4 * p.2 ^ 2))

/-- The two quartic coordinate polynomials of `doublingForms`. -/
theorem doublingForms_def {R : Type*} [CommRing R] (c u w : R) :
    doublingForms c (u, w) = ((u ^ 2 - w ^ 2) ^ 2,
      u * w * (4 * u ^ 2 + c ^ 2 * u * w + 4 * w ^ 2)) := (rfl)

/-- The first coordinate is the square of the difference of the two squares. -/
@[simp] lemma doublingForms_fst {R : Type*} [CommRing R] (c : R) (p : R × R) :
    (doublingForms c p).1 = (p.1 ^ 2 - p.2 ^ 2) ^ 2 := (rfl)

/-- The second coordinate is the product of the inputs times a quadratic form. -/
@[simp] lemma doublingForms_snd {R : Type*} [CommRing R] (c : R) (p : R × R) :
    (doublingForms c p).2 =
      p.1 * p.2 * (4 * p.1 ^ 2 + c ^ 2 * p.1 * p.2 + 4 * p.2 ^ 2) := (rfl)

/-- Scaling both inputs scales the output of doubling by the fourth power. -/
theorem doublingForms_smul {R : Type*} [CommRing R] (c r : R) (p : R × R) :
    doublingForms c (r • p) = r ^ 4 • doublingForms c p := by
  rcases p with ⟨u, w⟩
  simp only [Prod.smul_mk, smul_eq_mul, doublingForms_def, Prod.mk.injEq]
  constructor <;> ring

open Polynomial in
/-- The explicit quartics are evaluations of the homogenized division polynomials. -/
private theorem doublingForms_eq_eval_homogenize {R : Type*} [CommRing R] (c u w : R) :
    let W : WeierstrassCurve R := ⟨c, 0, 0, 1, 0⟩
    doublingForms c (u, w) =
      (MvPolynomial.eval ![u, w] ((W.Φ 2).homogenize 4),
       MvPolynomial.eval ![u, w] ((W.ΨSq 2).homogenize 4)) := by
  dsimp only
  have hΦ : (⟨c, 0, 0, 1, 0⟩ : WeierstrassCurve R).Φ 2 = X ^ 4 - C 2 * X ^ 2 + 1 := by
    simp [WeierstrassCurve.Φ_two, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hΨ : (⟨c, 0, 0, 1, 0⟩ : WeierstrassCurve R).ΨSq 2 =
      C 4 * X ^ 3 + C (c ^ 2) * X ^ 2 + C 2 ^ 2 * X := by
    simp [WeierstrassCurve.ΨSq_two, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have h₂ : (C (2 : R)) ^ 2 = C 4 := by rw [← Polynomial.C_pow]; congr 1; ring
  rw [hΦ, hΨ, h₂, doublingForms_def, Prod.mk.injEq]
  simp only [homogenize_add, homogenize_sub, homogenize_C_mul, homogenize_one,
    homogenize_X_pow (by decide : 4 ≤ 4), homogenize_X_pow (by decide : 3 ≤ 4),
    homogenize_X_pow (by decide : 2 ≤ 4), homogenize_X (by decide : 4 ≠ 0),
    MvPolynomial.eval_add, map_sub (MvPolynomial.eval ![u, w]), MvPolynomial.eval_mul,
    MvPolynomial.eval_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- With unit discriminant, the nonarchimedean maximum of the two coordinates after
doubling equals the fourth power of the original maximum. -/
theorem max_abv_doublingForms {R : Type*} [CommRing R] {v : AbsoluteValue R ℝ}
    (hv : IsNonarchimedean v) {c : R} (hΔ : v (c ^ 4 - 64) = 1) (p : R × R) :
    max (v (doublingForms c p).1) (v (doublingForms c p).2) = (max (v p.1) (v p.2)) ^ 4 := by
  have : Nontrivial R := ⟨⟨c ^ 4 - 64, 0, fun h ↦ by simp [h] at hΔ⟩⟩
  have h64 : v (64 : R) ≤ 1 := hv.apply_natCast_le_one (n := 64) (by simp) (map_one v)
  have hc : v c ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg (v.nonneg c) (by decide : 4 ≠ 0)).mp
    rw [← v.map_pow, ← sub_add_cancel (c ^ 4) (64 : R)]
    exact (hv _ _).trans (max_le hΔ.le h64)
  let O := (v.toValuation hv).integer
  let c₀ : O := ⟨c, (AbsoluteValue.mem_toValuation_integer_iff hv).mpr hc⟩
  let W₀ : WeierstrassCurve O := ⟨c₀, 0, 0, 1, 0⟩
  let W : WeierstrassCurve R := ⟨c, 0, 0, 1, 0⟩
  have hmap : W₀.map O.subtype = W := by simp [W₀, W, c₀, WeierstrassCurve.map]
  have hcoeff (q : Polynomial O) (s : Fin 2 →₀ ℕ) :
      v ((MvPolynomial.map O.subtype (q.homogenize 4)).coeff s) ≤ 1 := by
    rw [MvPolynomial.coeff_map, Subring.subtype_apply]
    exact (AbsoluteValue.mem_toValuation_integer_iff hv).mp ((q.homogenize 4).coeff s).property
  have hΦ (s : Fin 2 →₀ ℕ) : v (((W.Φ 2).homogenize 4).coeff s) ≤ 1 := by
    rw [← hmap, WeierstrassCurve.map_Φ, Polynomial.homogenize_map]
    exact hcoeff _ _
  have hΨ (s : Fin 2 →₀ ℕ) : v (((W.ΨSq 2).homogenize 4).coeff s) ≤ 1 := by
    rw [← hmap, WeierstrassCurve.map_ΨSq, Polynomial.homogenize_map]
    exact hcoeff _ _
  have hdisc : W.Δ = c ^ 4 - 64 := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hres : v (MvPolynomial.binaryResultant ((W.Φ 2).homogenize 4)
      ((W.ΨSq 2).homogenize 4) 4 4) = 1 := by
    rw [W.binaryResultant_Φ_two_ΨSq_two, hdisc, v.map_pow, hΔ, one_pow]
  have h := hv.iSup_eval_eq_pow_of_binaryResultant (Polynomial.isHomogeneous_homogenize _)
    (Polynomial.isHomogeneous_homogenize _) (by decide) hΦ hΨ hres ![p.1, p.2]
  have hmax (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) :=
    le_antisymm (ciSup_le (Fin.forall_fin_two.mpr ⟨le_max_left .., le_max_right ..⟩))
      (max_le (le_ciSup (Set.finite_range f).bddAbove 0) (le_ciSup (Set.finite_range f).bddAbove 1))
  rcases p with ⟨u, w⟩
  rw [doublingForms_eq_eval_homogenize]
  simpa only [hmax, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- A nonzero pair has maximum absolute value one if that maximum repeats at two distinct
iterates of good-reduction doubling. The iterated pairs themselves need not repeat. -/
theorem max_abv_eq_one_of_doublingForms_orbit {R : Type*} [CommRing R] {v : AbsoluteValue R ℝ}
    (hv : IsNonarchimedean v) {c : R} (hΔ : v (c ^ 4 - 64) = 1)
    {p : R × R} (hp : p ≠ 0) {m n : ℕ} (hmn : m < n)
    (h : max (v (((doublingForms c)^[m]) p).1) (v (((doublingForms c)^[m]) p).2) =
      max (v (((doublingForms c)^[n]) p).1) (v (((doublingForms c)^[n]) p).2)) :
    max (v p.1) (v p.2) = 1 := by
  let f (q : R × R) := max (v q.1) (v q.2)
  have hs : Function.Semiconj f (doublingForms c) (fun t : ℝ ↦ t ^ 4) :=
    max_abv_doublingForms hv hΔ
  have hp' : 0 < f p := by
    by_contra! hle
    apply hp
    exact Prod.ext (v.eq_zero.mp ((le_max_left ..).trans hle |>.antisymm (v.nonneg _)))
      (v.eq_zero.mp ((le_max_right ..).trans hle |>.antisymm (v.nonneg _)))
  have hiter (k : ℕ) : f (((doublingForms c)^[k]) p) = f p ^ (4 ^ k) := by
    simpa only [pow_iterate] using hs.iterate_right k p
  by_contra hf
  have heq : f (((doublingForms c)^[m]) p) = f (((doublingForms c)^[n]) p) := h
  rw [hiter, hiter] at heq
  exact ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 4)).mpr hmn).ne
    (pow_right_injective₀ hp' hf heq)

end TauCeti
