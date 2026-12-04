/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.FiniteSlope
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# The operator norm bounds the slopes, and the unit-root part

Let `u` be a `(Pr)`-compact endomorphism of a normed space `M` over a complete ultrametric
nontrivially normed field `K`, with Fredholm series `H_u = det (1 - T u)`.

**Leading coefficients.** If `H_u = Q * S` is a coprime factorisation into a polynomial `Q` with
`Q(0) = 1` and an entire series `S`, then `Q = det (1 - T (u|_F))` for the finite-dimensional
Riesz–Coleman summand `F = ker Q*(u)`, so the leading coefficient of `Q` is `± det (u|_F)`. The
determinant of an endomorphism of a normed space of dimension `n` has norm at most the `n`-th power
of its operator norm, hence `‖Q.leadingCoeff‖ ≤ ‖u‖ ^ deg Q`.

**Slopes.** Suppose that the norm of `K` comes from a real additive valuation `v` with base `b > 1`.
Applied to the factor `Q_(≤σ)` carrying the slopes of the Fredholm polygon at most `σ`, whose
leading coefficient has valuation the sum of these slopes, the bound shows that every finite slope
`σ` of the Fredholm polygon satisfies `b ^ (-σ) ≤ ‖u‖`, that is, `σ ≥ -logb b ‖u‖`. Over an
algebraically closed field, where the slopes are the valuations of the nonzero eigenvalues, this
is the bound `‖λ‖ ≤ ‖u‖` on the eigenvalues `λ`. On a model space
`C₀(I, K)` the same bound also follows from the matrix coefficients
(`ContinuousLinearMap.isSupportingLine_newtonPolygon_charPowerSeries`), but the bound here depends
only on the norm of `M`, not on a presentation as a direct summand of a model space.

**The unit-root part.** If `‖u‖ ≤ 1`, the Fredholm polygon has no negative slopes. Its finite-slope
factor `Q_(≤0)` at the cutoff `0` is then pure of slope `0`, of degree the multiplicity of the
slope `0`, and the finite-slope summand `M_(≤0) = ker Q_(≤0)*(u)` is the unit-root summand
`M_(=0)`: the Riesz–Coleman summand of the slope-`0` factor of
`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_pureSlope` is the same. In the
theory of `p`-adic families this is the *ordinary part* of `u`. Without the norm bound the two
summands differ: `M_(≤0)` also contains the eigenvectors of negative slope.

## Main results

* `ContinuousLinearMap.IsPrCompact.norm_leadingCoeff_le_norm_pow`: the leading coefficient of a
  coprime polynomial factor `Q` of `H_u` with `Q(0) = 1` has norm at most `‖u‖ ^ deg Q`.
* `ContinuousLinearMap.IsPrCompact.rpow_neg_le_norm`: every finite slope `σ` of the Fredholm
  polygon satisfies `b ^ (-σ) ≤ ‖u‖`.
* `ContinuousLinearMap.IsPrCompact.newtonSlopeMultiplicity_charPowerSeries_eq_zero_of_norm_le_one`:
  if `‖u‖ ≤ 1`, there are no negative slopes.
* `ContinuousLinearMap.IsPrCompact.newtonSlopes_eq_replicate_of_norm_le_one`: if `‖u‖ ≤ 1`, the
  finite-slope factor at the cutoff `0` has only the slope `0`, with the multiplicity of `0`.
* `ContinuousLinearMap.IsPrCompact.eq_of_dvd_of_norm_le_one`: if `‖u‖ ≤ 1`, the unit-root
  projection is the finite-slope projection at the cutoff `0`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §7.
* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A.
-/

public section

open Polynomial
open PowerSeries (IsEntire)
open TauCeti.PowerSeries (IsEntirePreparation)
open scoped PowerSeries

namespace ContinuousLinearMap

variable {K M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAddCommGroup M] [NormedSpace K M] {u : M →L[K] M}

/-- **The leading coefficient of a polynomial factor of the Fredholm series.** Let `u` be
`(Pr)`-compact and `H_u = Q * S` a coprime factorisation into a polynomial `Q` with `Q(0) = 1` and
an entire series `S`. Then `‖Q.leadingCoeff‖ ≤ ‖u‖ ^ deg Q`: up to sign, the leading coefficient
of `Q` is the determinant of `u` on the finite-dimensional summand `ker Q*(u)`. -/
theorem IsPrCompact.norm_leadingCoeff_le_norm_pow (hu : u.IsPrCompact) {Q : K[X]} {S : K⟦X⟧}
    (hQ0 : Q.coeff 0 = 1) (hS : S.IsEntire) (hQS : u.charPowerSeries = (Q : K⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩) :
    ‖Q.leadingCoeff‖ ≤ ‖u‖ ^ Q.natDegree := by
  have hlc : IsUnit Q.leadingCoeff :=
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hQ0)
  obtain ⟨E, hE⟩ := hu.exists_isRieszColemanProjection hlc hS hQS hcop
  -- The restriction `w` of `u` to `range E = ker Q*(u)` has `det (1 - T w) = Q`.
  let w := u.restrict fun _ hx ↦ hE.toIsSpectralProjection.mapsTo_range hx
  have := hE.finite_range_of_isPrCompact hlc hu
  have hchar := hE.projectiveCharpolyRev_restrict_range_of_isPrCompact hu hlc hS hQS hcop
  rw [hQ0, Ring.inverse_one, map_one, one_mul] at hchar
  have hrank : Module.finrank K E.range = Q.natDegree :=
    hE.finrank_range_of_isPrCompact hu hS hQS hcop
  have hdet : ‖Q.leadingCoeff‖ = ‖w.det‖ := by
    have hcoeff := LinearMap.coeff_projectiveCharpolyRev_finrank (w : E.range →ₗ[K] E.range)
    rw [hchar, hrank] at hcoeff
    rw [leadingCoeff, hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hw : ‖w‖ ≤ ‖u‖ := opNorm_le_bound _ (norm_nonneg u) fun x ↦ u.le_opNorm x
  calc ‖Q.leadingCoeff‖ = ‖w.det‖ := hdet
    _ ≤ ‖w‖ ^ Module.finrank K E.range := w.norm_det_le_opNorm_pow
    _ ≤ ‖u‖ ^ Q.natDegree := by
      rw [hrank]
      gcongr

variable (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))

include hb hv

/-- **Slope bound by the operator norm.** Let `u` be `(Pr)`-compact over a complete ultrametric
field whose norm comes from a real additive valuation `v` with base `b`. Every finite slope `σ` of
the Fredholm polygon of `u` satisfies `b ^ (-σ) ≤ ‖u‖`, that is, `σ ≥ -logb b ‖u‖`. -/
theorem IsPrCompact.rpow_neg_le_norm (hu : u.IsPrCompact) {σ : ℝ}
    (hσ : u.charPowerSeries.newtonSlopeMultiplicity v σ ≠ 0) : b ^ (-σ) ≤ ‖u‖ := by
  obtain ⟨Q, S, E, hQS, hQ, -, -, -⟩ := hu.exists_isRieszColemanProjection_finiteSlope v hb hv σ
  have hv0 : ∀ x, v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hQ0 : Q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [hQS.coeff_zero_eq_one])
  -- The slopes of `Q` are the slopes of `H_u` at most `σ`, and `σ` is one of them.
  have hcount (s : ℝ) : (Q.newtonSlopes v).count s =
      if s ≤ σ then u.charPowerSeries.newtonSlopeMultiplicity v s else 0 := by
    rw [← Polynomial.newtonSlopeMultiplicity_coe, hQ]
  have hle : ∀ s ∈ Q.newtonSlopes v, s ≤ σ := fun s hs ↦ by
    by_contra hsσ
    simpa [hcount, hsσ] using Multiset.count_ne_zero.mpr hs
  have hcard : (Q.newtonSlopes v).card = Q.natDegree := by
    rw [card_newtonSlopes _ _ hv0, hQ0, Nat.sub_zero]
  have hσQ : σ ∈ Q.newtonSlopes v := Multiset.count_ne_zero.mp (by simpa [hcount] using hσ)
  have hd : Q.natDegree ≠ 0 := hcard ▸ (Multiset.card_pos_iff_exists_mem.mpr ⟨σ, hσQ⟩).ne'
  -- The valuation of the leading coefficient of `Q` is the sum of its slopes, at most `deg Q • σ`.
  have hsum := sum_newtonSlopes Q v hv0
  rw [trailingCoeff, hQ0, hQS.coeff_zero_eq_one, v.map_one, WithTop.untop₀_zero, sub_zero] at hsum
  have hvlead : (v Q.leadingCoeff).untop₀ ≤ Q.natDegree * σ := by
    rw [← hsum, ← nsmul_eq_mul, ← hcard]
    exact Multiset.sum_le_card_nsmul _ _ hle
  have hlead : (b ^ (-σ)) ^ Q.natDegree ≤ ‖Q.leadingCoeff‖ := by
    rw [hv _ (leadingCoeff_ne_zero.mpr (hQS.coe_ne_zero ∘ congrArg _)), ← Real.rpow_natCast,
      ← Real.rpow_mul (zero_lt_one.trans hb).le]
    exact Real.rpow_le_rpow_of_exponent_le hb.le (by linarith)
  have hcop := hQS.isCoprime (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv σ)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ)
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg u) hd).mp <| hlead.trans <|
    hu.norm_leadingCoeff_le_norm_pow hQS.coeff_zero_eq_one hQS.isEntire hQS.eq_mul hcop

/-- **No negative slopes for a contraction.** If `‖u‖ ≤ 1`, the Fredholm polygon of a
`(Pr)`-compact `u` has no negative slopes. -/
theorem IsPrCompact.newtonSlopeMultiplicity_charPowerSeries_eq_zero_of_norm_le_one
    (hu : u.IsPrCompact) (hu1 : ‖u‖ ≤ 1) {σ : ℝ} (hσ : σ < 0) :
    u.charPowerSeries.newtonSlopeMultiplicity v σ = 0 := by
  by_contra h
  linarith [hu.rpow_neg_le_norm v hb hv h, Real.one_lt_rpow hb (neg_pos.mpr hσ)]

/-- If `‖u‖ ≤ 1`, the number of slopes of the Fredholm polygon at most `0`, counted with
multiplicity, is the multiplicity of the slope `0`. -/
theorem IsPrCompact.finsum_newtonSlopeMultiplicity_Iic_zero_of_norm_le_one (hu : u.IsPrCompact)
    (hu1 : ‖u‖ ≤ 1) :
    ∑ᶠ s ∈ Set.Iic (0 : ℝ), u.charPowerSeries.newtonSlopeMultiplicity v s =
      u.charPowerSeries.newtonSlopeMultiplicity v 0 := by
  rw [finsum_eq_single _ 0 fun s hs ↦ ?_]
  · simp [finsum_eq_if]
  rw [finsum_eq_if, ite_eq_right_iff]
  exact fun hs0 ↦ hu.newtonSlopeMultiplicity_charPowerSeries_eq_zero_of_norm_le_one v hb hv hu1
    (lt_of_le_of_ne hs0 hs)

/-- **The finite-slope factor of a contraction at the cutoff `0` is unit-root.** Let `u` be
`(Pr)`-compact with `‖u‖ ≤ 1`, and let `H_u = Q * S` be the normalised entire preparation at the
radius `b ^ 0` in the degree `N_0 = ∑ᶠ s ∈ Set.Iic 0, H_u.newtonSlopeMultiplicity v s`. Then every
finite slope of `Q` is `0`, and `Q` has as many slopes as the multiplicity of the slope `0`. -/
theorem IsPrCompact.newtonSlopes_eq_replicate_of_norm_le_one (hu : u.IsPrCompact) (hu1 : ‖u‖ ≤ 1)
    {Q : K[X]} {S : K⟦X⟧}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries
      Q S) :
    Q.newtonSlopes v = Multiset.replicate (u.charPowerSeries.newtonSlopeMultiplicity v 0) 0 := by
  have hN := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv 0
  rw [← hu.finsum_newtonSlopeMultiplicity_Iic_zero_of_norm_le_one v hb hv hu1,
    ← hQS.natDegree_eq]
  refine newtonSlopes_eq_replicate_of_forall_eq (fun _ ↦ v.top_iff.mp)
    (by simp [hQS.coeff_zero_eq_one]) fun s hs ↦ ?_
  -- The slopes of `Q` are those of `H_u` at most `0`, and `H_u` has none below `0`.
  have hcount := hQS.newtonSlopeMultiplicity_left v hb hv hN.toIsDistinguished s
  rw [Polynomial.newtonSlopeMultiplicity_coe] at hcount
  have hs0 : s ≤ 0 := by
    by_contra h
    simp only [h, ↓reduceIte, Multiset.count_eq_zero] at hcount
    exact hcount hs
  refine le_antisymm hs0 (not_lt.mp fun hlt ↦ ?_)
  simp only [hs0, ↓reduceIte] at hcount
  rw [hu.newtonSlopeMultiplicity_charPowerSeries_eq_zero_of_norm_le_one v hb hv hu1 hlt,
    Multiset.count_eq_zero] at hcount
  exact hcount hs

/-- **The unit-root part of a contraction is its finite-slope part at `0`.** Let `u` be
`(Pr)`-compact with `‖u‖ ≤ 1`, let `H_u = Q * S` be the normalised entire preparation at the
radius `b ^ 0` in the degree `N_0 = ∑ᶠ s ∈ Set.Iic 0, H_u.newtonSlopeMultiplicity v s`, and let
`E` be a Riesz–Coleman projection of `u` for `Q`, so that `range E = M_(≤0)`. If `g ∣ Q` has
degree the multiplicity of the slope `0`, as the slope-`0` factor of
`ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_pureSlope` does, then every
Riesz–Coleman projection of `u` for `g` is `E`. In particular the unit-root summand `M_(=0)` is
`M_(≤0)`. -/
theorem IsPrCompact.eq_of_dvd_of_norm_le_one (hu : u.IsPrCompact) (hu1 : ‖u‖ ≤ 1) {Q g : K[X]}
    {S : K⟦X⟧} {E E' : M →L[K] M}
    (hQS : IsEntirePreparation (b ^ (0 : ℝ))
      (∑ᶠ s ∈ Set.Iic (0 : ℝ), u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries
      Q S)
    (hE : IsRieszColemanProjection u Q E)
    (hgdeg : g.natDegree = u.charPowerSeries.newtonSlopeMultiplicity v 0) (hgQ : g ∣ Q)
    (hE' : IsRieszColemanProjection u g E') :
    E' = E := by
  have hdeg : g.natDegree = Q.natDegree := by
    rw [hgdeg, hQS.natDegree_eq,
      hu.finsum_newtonSlopeMultiplicity_Iic_zero_of_norm_le_one v hb hv hu1]
  -- A factor of `Q` of the same degree is `Q` up to a nonzero scalar `a`, so `Q*(u) = a • g*(u)`.
  obtain ⟨c, hc⟩ := hgQ
  have hQ0 : Q ≠ 0 := fun h ↦ by simpa [h] using hQS.coeff_zero_eq_one
  have hc0 : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hQ0)
  have hcdeg : c.natDegree = 0 := by
    rw [hc, natDegree_mul (left_ne_zero_of_mul (hc ▸ hQ0)) hc0] at hdeg
    omega
  have ha : c.coeff 0 ≠ 0 := fun h ↦ hc0 (by rw [eq_C_of_natDegree_eq_zero hcdeg, h, map_zero])
  have hrev : Polynomial.aeval u Q.reverse = Units.mk0 _ ha • Polynomial.aeval u g.reverse := by
    rw [Units.smul_def, Units.val_mk0, hc]
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hcdeg]
    rw [reverse_mul_of_domain, reverse_C, map_mul, aeval_C, Algebra.smul_def]
    exact (Algebra.commutes _ _).symm
  have hE'' := hE'.toIsSpectralProjection.units_smul_spectral (Units.mk0 _ ha)
  rw [← hrev] at hE''
  exact hE''.unique hE.toIsSpectralProjection

end ContinuousLinearMap
