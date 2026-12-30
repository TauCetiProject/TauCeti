/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.PolynomialWeight.Basic
import TauCeti.FieldTheory.RatFunc.FractionDegree
import TauCeti.RingTheory.DedekindDomain.Ideal.Coprime

/-!
# The equality case of the bound on the degree of the functional `j`-invariant

Let `W` be a Weierstrass equation of weight at most `d` over `K[t]`, for a field `K`: Weierstrass
data on `ℙ¹` with fundamental line bundle `𝒪(d)`, read in the chart with coordinate `t`, with
chart at infinity `W.reflect d` in the coordinate `s = 1/t`. Its invariants `c₄³` and `Δ` are
sections of `𝒪(12d)`, so the functional `j`-invariant `c₄³ / Δ` has map degree at most `12d`
(`WeierstrassCurve.HasWeightAtMost.mapDegree_j_le`). Since `c₄` is regular, `j` has a pole only
where `Δ` vanishes, of order at most `ord Δ`, and of order exactly `ord Δ` precisely where `c₄`
does not vanish as well. As `Δ` has `12d` zeros on `ℙ¹`, counted with multiplicity, the bound
`12d` is attained exactly when `c₄` and `Δ` have no common zero on `ℙ¹`.

This file proves this equality case in two forms.

* In terms of polynomials (`WeierstrassCurve.HasWeightAtMost.mapDegree_c₄_pow_div_Δ_eq_iff`):
  when `Δ ≠ 0`, the map degree of `c₄³ / Δ` is `12d` exactly when `c₄` and `Δ` are coprime in
  `K[t]` and do not both vanish at `∞`, that is, the coefficient of `t^(4d)` of `c₄` or the
  coefficient of `t^(12d)` of `Δ` is nonzero. These coefficients are the values at `s = 0` of `c₄`
  and `Δ` on the chart at infinity (`WeierstrassCurve.HasWeightAtMost.coeff_zero_reflect_c₄`,
  `WeierstrassCurve.HasWeightAtMost.coeff_zero_reflect_Δ`).
* In terms of reduction (`WeierstrassCurve.HasWeightAtMost.mapDegree_j_eq_iff`): when the generic
  fibre is an elliptic curve over `K(t)`, its `j`-invariant has map degree `12d` exactly when the
  equation `W` has good or multiplicative reduction at every height-one prime of `K[t]`, and its
  chart at infinity has good or multiplicative reduction at `s = 0`. Mathlib's reduction
  predicates include minimality of the given equation, so in that case the given equation is
  minimal at every place of `ℙ¹` and every bad fibre is multiplicative, the reduction type that
  Tate's algorithm labels `Iₙ` with `n ≥ 1`
  (`WeierstrassCurve.IsTateTerminal.hasMultiplicativeReduction_iff`).

For instance, when `2` and `3` are nonzero in `K`, `y² = x³ + tx + 1` has weight `1` and
`j = 6912t³/(4t³ + 27)`, of map degree `3 < 12`: the fibre at `∞` is additive, since
`c₄ = -48t` and `Δ = -16(4t³ + 27)` have degrees less than `4` and `12`.

## Main results

* `WeierstrassCurve.HasWeightAtMost.mapDegree_c₄_pow_div_Δ_eq_iff`: the polynomial form of the
  equality case.
* `WeierstrassCurve.HasWeightAtMost.mapDegree_j_eq_iff`: the functional `j`-invariant has map
  degree `12d` exactly when the reduction is good or multiplicative at every place of `ℙ¹`.

## References

* R. Miranda, *The Basic Theory of Elliptic Surfaces*, ETS Editrice, Pisa, 1989, Lecture IV
  (the `j`-map and its poles at the fibres of type `Iₙ` and `Iₙ*`).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd edition, GTM 106, Springer, 2009,
  Proposition VII.5.1 (reduction types read off the valuations of `Δ` and `c₄`).
-/

public section

open Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace WeierstrassCurve.HasWeightAtMost

section Reflect

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R[X]} {d : ℕ}

/-- The value of `c₄` at `s = 0` on the chart at infinity is the coefficient of `t^(4d)` of `c₄`:
it is nonzero exactly when `c₄`, as a section of `𝒪(4d)`, does not vanish at `∞`. -/
theorem coeff_zero_reflect_c₄ (hW : W.HasWeightAtMost d) :
    (W.reflect d).c₄.coeff 0 = W.c₄.coeff (4 * d) := by
  rw [hW.reflect_c₄, coeff_reflect, revAt_zero]

/-- The value of `Δ` at `s = 0` on the chart at infinity is the coefficient of `t^(12d)` of `Δ`:
it is nonzero exactly when `Δ`, as a section of `𝒪(12d)`, does not vanish at `∞`. -/
theorem coeff_zero_reflect_Δ (hW : W.HasWeightAtMost d) :
    (W.reflect d).Δ.coeff 0 = W.Δ.coeff (12 * d) := by
  rw [hW.reflect_Δ, coeff_reflect, revAt_zero]

end Reflect

variable {K : Type*} [Field K] {W : WeierstrassCurve K[X]} {d : ℕ}

/-- **The equality case of the `j`-degree bound, polynomial form.** For a Weierstrass equation of
weight at most `d` over `K[t]` with `Δ ≠ 0`, the fraction `c₄³ / Δ` has map degree `12d` exactly
when `c₄` and `Δ` are coprime and do not both vanish at `∞`: the coefficient of `t^(4d)` of `c₄`
or the coefficient of `t^(12d)` of `Δ` is nonzero. -/
theorem mapDegree_c₄_pow_div_Δ_eq_iff (hW : W.HasWeightAtMost d) (hΔ : W.Δ ≠ 0) :
    (algebraMap K[X] (RatFunc K) W.c₄ ^ 3 / algebraMap K[X] (RatFunc K) W.Δ).mapDegree =
        12 * d ↔
      IsCoprime W.c₄ W.Δ ∧ (W.c₄.coeff (4 * d) ≠ 0 ∨ W.Δ.coeff (12 * d) ≠ 0) := by
  have hc₄ := hW.natDegree_c₄_le
  -- the leading coefficient of `c₄³` in weight `12d` is the cube of that of `c₄` in weight `4d`
  have hcoeff : (W.c₄ ^ 3).coeff (12 * d) = W.c₄.coeff (4 * d) ^ 3 := by
    rw [show 12 * d = 3 * (4 * d) by ring]
    exact coeff_pow_of_natDegree_le hc₄
  rw [← map_pow, RatFunc.mapDegree_div_eq_iff (natDegree_pow_le.trans (by omega))
    hW.natDegree_Δ_le hΔ, IsCoprime.pow_left_iff (by norm_num), hcoeff,
    pow_ne_zero_iff (by norm_num)]

/-- **The equality case of the `j`-degree bound.** Let `W` be a Weierstrass equation of weight at
most `d` over `K[t]` defining an elliptic curve over `K(t)`. Its `j`-invariant has map degree
`12d` exactly when `W` has good or multiplicative reduction at every height-one prime of `K[t]`
and its chart at infinity `W.reflect d` has good or multiplicative reduction at `s = 0`. The
reduction predicates include minimality of the given equation, so equality says that the given
Weierstrass data are minimal at every place of `ℙ¹` and that every singular fibre is
multiplicative. -/
theorem mapDegree_j_eq_iff (hW : W.HasWeightAtMost d) [(W.baseChange (RatFunc K)).IsElliptic] :
    (W.baseChange (RatFunc K)).j.mapDegree = 12 * d ↔
      (∀ v : HeightOneSpectrum K[X],
        (W.baseChange (RatFunc K)).HasGoodReduction (Localization.AtPrime v.asIdeal) ∨
          (W.baseChange (RatFunc K)).HasMultiplicativeReduction
            (Localization.AtPrime v.asIdeal)) ∧
      (((W.reflect d).baseChange (RatFunc K)).HasGoodReduction
          (Localization.AtPrime (idealX K).asIdeal) ∨
        ((W.reflect d).baseChange (RatFunc K)).HasMultiplicativeReduction
          (Localization.AtPrime (idealX K).asIdeal)) := by
  have hΔ : W.Δ ≠ 0 := fun h ↦ (W.baseChange (RatFunc K)).isUnit_Δ.ne_zero <| by
    rw [baseChange, map_Δ, h, map_zero]
  have hj : (W.baseChange (RatFunc K)).j =
      algebraMap K[X] (RatFunc K) W.c₄ ^ 3 / algebraMap K[X] (RatFunc K) W.Δ := by
    rw [j_eq, baseChange, map_c₄, map_Δ, div_eq_inv_mul]
  -- at a height-one prime, good or multiplicative reduction says that `Δ` or `c₄` is a unit there
  have hred (V : WeierstrassCurve K[X]) (v : HeightOneSpectrum K[X]) :
      ((V.baseChange (RatFunc K)).HasGoodReduction (Localization.AtPrime v.asIdeal) ∨
        (V.baseChange (RatFunc K)).HasMultiplicativeReduction
          (Localization.AtPrime v.asIdeal)) ↔ V.c₄ ∉ v.asIdeal ∨ V.Δ ∉ v.asIdeal := by
    rw [hasGoodReduction_baseChange_iff_Δ_notMem,
      hasMultiplicativeReduction_baseChange_iff_Δ_mem_and_c₄_notMem]
    tauto
  simp_rw [hj, hW.mapDegree_c₄_pow_div_Δ_eq_iff hΔ, isCoprime_iff_forall_notMem_or_notMem hΔ,
    hred, idealX_span, Ideal.mem_span_singleton, X_dvd_iff, hW.coeff_zero_reflect_c₄,
    hW.coeff_zero_reflect_Δ]

end WeierstrassCurve.HasWeightAtMost
