/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.PrModule
public import TauCeti.Analysis.Normed.Operator.Nonarchimedean.Splitting
public import TauCeti.NumberTheory.NewtonPolygon.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.Preparation
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse.Coprime
import TauCeti.Analysis.Normed.Operator.Nonarchimedean.PrModule.Coprime
import TauCeti.Analysis.Normed.Operator.Nonarchimedean.RieszColeman.Product
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Finite-slope decompositions of compact operators

Let `u` be a `(Pr)`-compact endomorphism of a Banach module `M` with property `(Pr)` over a
complete ultrametric norm-one Tate ring `R`, with Fredholm series `H_u = det (1 - T u)`.

**Over a coefficient ring.** If `H_u` is multiplicatively distinguished of degree `N` at a
radius `c > 0`, its normalised entire preparation `H_u = Q * S` at `c` has a polynomial factor `Q`
of degree `N` with unit leading coefficient, coprime to the entire factor `S`. The Riesz–Coleman
decomposition along this factorisation splits off the finite projective summand `ker Q*(u)`, of
constant rank `N` on `Spec R`, together with a closed `u`-stable complement on which `Q*(u)` is
invertible.

**Over a field.** Let `K` be a complete ultrametric nontrivially normed field whose norm comes
from a real additive valuation `v` with base `b > 1`. For every real cutoff `h`, the Fredholm series
is multiplicatively distinguished at the radius `b ^ h` in the degree
`N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s`, the number of slopes of the Fredholm
polygon at most `h`, counted with multiplicity. The normalised preparation at `b ^ h` is therefore
the slope factorisation `H_u = Q_(≤h) * S_(>h)`, where `Q_(≤h)` carries exactly the slopes at most
`h` and `S_(>h)` exactly those greater than `h`. The associated Riesz–Coleman summand

  `M_(≤h) = ker Q_(≤h)*(u)`

is the **finite-slope part** of `u` at the cutoff `h`: it has dimension `N_h`, `u` is invertible
on it, and it has a closed `u`-stable complement on which `Q_(≤h)*(u)` is invertible. These
subspaces are nested: `M_(≤h) ⊆ M_(≤h')` whenever `h ≤ h'`, because the polynomial factor at the
smaller radius divides the one at the larger radius. Each slope `σ ≤ h` also has its own summand
inside `M_(≤h)`: the slope-`σ` factor `g` of the pure slope factorisation of `Q_(≤h)` is coprime to
its cofactor in `H_u`, and the Riesz–Coleman summand `ker g*(u)` has dimension the multiplicity of
`σ`. These summands form a direct sum equal to `M_(≤h)`, and their projectors add up to the
finite-slope projector.

**Invariant summands.** Conversely, let `u` be upper triangular for a bounded splitting
`M = F ⊕ N` with `F` finite-dimensional, so that `H_u = Q * S` with `Q = det (1 - T u|_F)`
and `S` the Fredholm series of the complementary block. If every slope of `Q` is at most `h` and
`S` has no slopes at most `h`, then `Q = Q_(≤h)` and `S = S_(>h)`. If moreover `u` is invertible
on `F`, then `F = M_(≤h)`; when `N` is also `u`-stable, the finite-slope projector is the
projection onto `F` along `N`. More generally, for a `u`-stable splitting with `u` invertible on
`F`, the Riesz–Coleman projector for `Q` is the projection onto `F` along `N` as soon as `Q` is
coprime to `S`, whatever the slopes. Invertibility cannot be dropped: a summand on which `u` is
nilpotent does not change the Fredholm series.

## Main results

* `ContinuousLinearMap.IsPrCompact.isMulDistinguished_finsum_newtonSlopeMultiplicity`: over a
  field, the Fredholm series is multiplicatively distinguished at `b ^ h` in the degree `N_h`.
* `ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_of_isMulDistinguished`: the
  finite projective rank-`N` summand attached to a multiplicatively distinguished Fredholm series
  over a coefficient ring.
* `ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_finiteSlope`: over a field, the
  finite-slope decomposition at any cutoff `h`, with the slopes of both factors and
  `dim M_(≤h) = N_h`.
* `ContinuousLinearMap.IsPrCompact.range_le_range_of_le`: the finite-slope summands increase with
  the cutoff.
* `ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_of_isPureSlopeFactorization`:
  the pure-slope decomposition of the summand for any coprime polynomial factor of `H_u`.
* `ContinuousLinearMap.IsPrCompact.exists_isRieszColemanProjection_pureSlope`: the summand of a
  single slope `σ ≤ h`, of dimension its multiplicity, inside the finite-slope summand at `h`.
* `ContinuousLinearMap.IsPrCompact.isEntirePreparation_of_split`: a slope-separated invariant
  finite summand supplies the slope factorisation `H_u = Q_(≤h) * S_(>h)`.
* `ContinuousLinearMap.IsPrCompact.range_eq_range_of_split`: an invariant finite summand on which
  `u` is invertible, with slopes at most `h` while the complement has none, is `M_(≤h)`.
* `ContinuousLinearMap.IsPrCompact.range_eq_range_of_split_of_isCoprime`: an invariant finite
  summand on which `u` is invertible, whose factor is coprime to the complementary Fredholm series,
  is the range of the Riesz–Coleman projector for that factor.
* `ContinuousLinearMap.IsPrCompact.eq_comp_of_split`: for a `u`-stable splitting, the finite-slope
  projector is the projection onto that summand along its complement.
* `ContinuousLinearMap.IsPrCompact.eq_comp_of_split_of_isCoprime`: for a `u`-stable splitting whose
  finite factor is coprime to the complementary Fredholm series, the Riesz–Coleman projector for
  that factor is the projection onto the summand along its complement.

## References

* R. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. **127** (1997),
  417–479, Appendix A, A4–A5.
* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*,
  arXiv:1604.07739, §2.2.
* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §7.
-/

public section

open Polynomial
open PowerSeries (IsEntire)
open TauCeti.PowerSeries (IsEntirePreparation IsMulDistinguished)
open scoped PowerSeries

namespace ContinuousLinearMap

section Ring

variable {R M : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  [TauCeti.NormedRing.IsTate R] [SeminormedAddCommGroup M] [Module R M] [IsBoundedSMul R M]

/-- **The finite projective summand of a distinguished Fredholm series.** Let `u` be a
`(Pr)`-compact endomorphism whose Fredholm series `H_u` is multiplicatively distinguished of degree
`N` at a radius `c > 0`. Then `H_u` has a normalised entire preparation `H_u = Q * S` at `c` in
degree `N`, and `u` has a Riesz–Coleman projection `E` for `Q` whose range `ker Q*(u)` has rank `N`
at every prime of `R`. -/
theorem IsPrCompact.exists_isRieszColemanProjection_of_isMulDistinguished {u : M →L[R] M}
    (hu : u.IsPrCompact) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : IsMulDistinguished c N u.charPowerSeries) :
    ∃ (Q : R[X]) (S : R⟦X⟧) (E : M →L[R] M),
      IsEntirePreparation c N u.charPowerSeries Q S ∧ IsRieszColemanProjection u Q E ∧
        ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) E.range p = N := by
  obtain ⟨Q, S, hQS⟩ := hN.exists_isEntirePreparation hc hu.isEntire_charPowerSeries
    u.constantCoeff_charPowerSeries
  have hcop := hQS.isCoprime hN hc
  obtain ⟨E, hE⟩ := hu.exists_isRieszColemanProjection hQS.isUnit_leadingCoeff
    hQS.isEntire hQS.eq_mul hcop
  refine ⟨Q, S, E, hQS, hE, fun p ↦ ?_⟩
  rw [hE.rankAtStalk_range_of_isPrCompact hu hQS.isUnit_leadingCoeff
    hQS.isEntire hQS.eq_mul hcop p, hQS.natDegree_eq]

end Ring

section Field

variable {K M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
  [SeminormedAddCommGroup M] [Module K M] [IsBoundedSMul K M] {u : M →L[K] M}

/-- **Direct sum of the pure-slope summands.** Suppose `H_u = Q * S` with `Q` polynomial,
`S` entire and the two coprime among entire series. For a pure slope factorisation `g` of `Q`,
the Riesz–Coleman projectors for the factors are orthogonal. Their ranges form a direct sum in `M`,
of dimensions the multiplicities in `Q`. The sum over the distinct slopes of `Q` recovers
the projector for `Q` and the corresponding subspaces span its range.

At a cutoff `h`, take the preparation from
`IsPrCompact.exists_isRieszColemanProjection_finiteSlope` and the factors from
`Polynomial.exists_isPureSlopeFactorization`. Slopes absent from `Q` have factor `1`
and projector zero, including every slope when the cutoff space is zero.

This decomposition extends the cutoff case proposed by @jizhi-de-jichi in
[PR #46711](https://github.com/TauCetiProject/TauCeti/pull/46711). -/
theorem IsPrCompact.exists_isRieszColemanProjection_of_isPureSlopeFactorization
    (hu : u.IsPrCompact) {Q : K[X]} {S : K⟦X⟧} {g : ℝ → K[X]}
    (hS : S.IsEntire) (hQS : u.charPowerSeries = (Q : K⟦X⟧) * S)
    (hcop : IsCoprime (IsEntire.polynomialHom Q) ⟨S, IsEntire.mem_subring.mpr hS⟩)
    (hg : Q.IsPureSlopeFactorization v g) :
    ∃ e : ℝ → M →L[K] M,
      (∀ σ, IsRieszColemanProjection u (g σ) (e σ)) ∧
      (∀ σ, Module.finrank K (e σ).range = (Q.newtonSlopes v).count σ) ∧
      OrthogonalIdempotents e ∧ iSupIndep (fun σ ↦ (e σ).range) ∧
      ∀ E, IsRieszColemanProjection u Q E →
        (∑ σ ∈ (Q.newtonSlopes v).toFinset, e σ) = E ∧
        (⨆ σ ∈ (Q.newtonSlopes v).toFinset, (e σ).range) = E.range := by
  have hv₀ : ∀ x, v x = ⊤ → x = 0 := fun _ ↦ v.top_iff.mp
  have hex (σ : ℝ) : ∃ F, IsRieszColemanProjection u (g σ) F ∧
      Module.finrank K F.range = (Q.newtonSlopes v).count σ := by
    obtain ⟨a, hga, hgaQ⟩ := hg.exists_isCoprime_mul_eq σ
    have haS := (PowerSeries.isEntire_coe a).mul hS
    have hcopσ : IsCoprime (IsEntire.polynomialHom (g σ))
        ⟨a * S, IsEntire.mem_subring.mpr haS⟩ := by
      convert (hga.map IsEntire.polynomialHom).mul_right
        (hcop.of_isCoprime_of_dvd_left (map_dvd _ (hg.dvd σ))) using 1
      exact Subtype.ext (by simp)
    have hH : u.charPowerSeries = (g σ : K⟦X⟧) * ((a : K⟦X⟧) * S) := by
      rw [hQS, ← hgaQ, Polynomial.coe_mul, mul_assoc]
    obtain ⟨F, hF⟩ := hu.exists_isRieszColemanProjection
      (leadingCoeff_ne_zero.mpr (hg.apply_ne_zero σ)).isUnit haS hH hcopσ
    refine ⟨F, hF, ?_⟩
    rw [hF.finrank_range_of_isPrCompact hu haS hH hcopσ, hg.natDegree_apply hv₀]
  choose e he hdim using hex
  have hrev : Pairwise fun σ τ ↦ IsCoprime (g σ).reverse (g τ).reverse :=
    fun _ _ h ↦ (hg.pairwise_isCoprime h).isRelPrime.reverse.isCoprime
  have hprod : ∏ σ ∈ (Q.newtonSlopes v).toFinset, (g σ).reverse = Q.reverse := by
    rw [← Polynomial.reverse_prod_of_domain, hg.prod_toFinset_eq hv₀]
  refine ⟨e, he, hdim, ⟨fun σ ↦ (he σ).toIsSpectralProjection.isIdempotentElem, ?_⟩,
    IsRieszColemanProjection.iSupIndep_range he hrev, fun E hE ↦ ?_⟩
  · exact fun σ τ h ↦ (he σ).mul_eq_zero_of_isCoprime (he τ) (hrev h)
  · exact ⟨hE.sum_eq_of_prod_reverse_eq (fun σ _ ↦ he σ) (hrev.set_pairwise _) hprod,
      hE.iSup_range_eq_of_prod_reverse_eq (fun σ _ ↦ he σ) (hrev.set_pairwise _) hprod⟩

include hb hv

omit [IsBoundedSMul K M] in
/-- **The distinguished degree of a Fredholm series.** The Fredholm series `H_u` of a
`(Pr)`-compact endomorphism over a complete ultrametric field whose norm comes from `v` with base
`b` is multiplicatively distinguished at the radius `b ^ h` in the degree
`N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s`, the number of slopes of the Fredholm
polygon at most `h`, counted with multiplicity. -/
theorem IsPrCompact.isMulDistinguished_finsum_newtonSlopeMultiplicity (hu : u.IsPrCompact)
    (h : ℝ) :
    IsMulDistinguished (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries :=
  hu.isEntire_charPowerSeries.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv (by simp) h

/-- **The finite-slope decomposition at a cutoff.** Let `u` be a `(Pr)`-compact endomorphism over a
complete ultrametric field whose norm comes from `v` with base `b`, and let `h` be a real cutoff.
Write `N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s` for the number of slopes of the
Fredholm polygon at most `h`, with multiplicity. Then the normalised entire preparation
`H_u = Q * S` at the radius `b ^ h` has degree `N_h`, `Q` carries exactly the slopes of `H_u` at
most `h` and `S` exactly those greater than `h`, and `u` has a Riesz–Coleman projection `E` for `Q`
whose range `ker Q*(u)` has dimension `N_h`. -/
theorem IsPrCompact.exists_isRieszColemanProjection_finiteSlope (hu : u.IsPrCompact) (h : ℝ) :
    ∃ (Q : K[X]) (S : K⟦X⟧) (E : M →L[K] M),
      IsEntirePreparation (b ^ h)
        (∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries Q S ∧
      (∀ s, (Q : K⟦X⟧).newtonSlopeMultiplicity v s =
        if s ≤ h then u.charPowerSeries.newtonSlopeMultiplicity v s else 0) ∧
      (∀ s, S.newtonSlopeMultiplicity v s =
        if s ≤ h then 0 else u.charPowerSeries.newtonSlopeMultiplicity v s) ∧
      IsRieszColemanProjection u Q E ∧
      Module.finrank K E.range =
        ∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s := by
  have hN := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  have hc : 0 < b ^ h := Real.rpow_pos_of_pos (zero_lt_one.trans hb) h
  obtain ⟨Q, S, E, hQS, hE, -⟩ := hu.exists_isRieszColemanProjection_of_isMulDistinguished hc hN
  refine ⟨Q, S, E, hQS, hQS.newtonSlopeMultiplicity_left v hb hv hN.toIsDistinguished,
    hQS.newtonSlopeMultiplicity_right v hb hv hN.toIsDistinguished, hE, ?_⟩
  rw [hE.finrank_range_of_isPrCompact hu hQS.isEntire hQS.eq_mul (hQS.isCoprime hN hc),
    hQS.natDegree_eq]

/-- **The finite-slope summands increase with the cutoff.** Let `u` be `(Pr)`-compact, let
`h ≤ h'`, and let `H_u = Q * S` be the normalised entire preparation at `b ^ h` in degree
`N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s` and `H_u = Q' * S'` a normalised entire
preparation at `b ^ h'`. Then the range of any Riesz–Coleman projection of `u` for `Q` lies in the
range of any Riesz–Coleman projection of `u` for `Q'`. -/
theorem IsPrCompact.range_le_range_of_le (hu : u.IsPrCompact) {h h' : ℝ} (hhh' : h ≤ h')
    {Q Q' : K[X]} {S S' : K⟦X⟧} {d' : ℕ} {E E' : M →L[K] M}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries Q S)
    (hQS' : IsEntirePreparation (b ^ h') d' u.charPowerSeries Q' S')
    (hE : IsRieszColemanProjection u Q E) (hE' : IsRieszColemanProjection u Q' E') :
    E.range ≤ E'.range := by
  have hN := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  have hb0 : 0 < b := zero_lt_one.trans hb
  exact hE.range_le_range_of_dvd hE' hQS.isUnit_leadingCoeff <|
    hQS.dvd_of_le hQS' hN.toIsDistinguished (Real.rpow_pos_of_pos hb0 h)
      (Real.rpow_le_rpow_of_exponent_le hb.le hhh')

/-- **Pure-slope summands.** Let `u` be `(Pr)`-compact, and let `H_u = Q * S` be the normalised
entire preparation at `b ^ h` in degree `N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s`.
For every slope `σ ≤ h` there are a factor `g` of `Q` with `g(0) = 1`, all of whose finite slopes
equal `σ`, of degree the multiplicity of `σ`, and a Riesz–Coleman projection `E` of `u` for `g`.
Its range `ker g*(u)` has dimension the multiplicity of `σ` and lies in the finite-slope summand
`ker Q*(u)`. -/
theorem IsPrCompact.exists_isRieszColemanProjection_pureSlope (hu : u.IsPrCompact) {h σ : ℝ}
    (hσh : σ ≤ h) {Q : K[X]} {S : K⟦X⟧}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ s ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v s) u.charPowerSeries Q S) :
    ∃ (g : K[X]) (E : M →L[K] M), g.coeff 0 = 1 ∧ (∀ s ∈ g.newtonSlopes v, s = σ) ∧
      g.natDegree = u.charPowerSeries.newtonSlopeMultiplicity v σ ∧ g ∣ Q ∧
      IsRieszColemanProjection u g E ∧
      Module.finrank K E.range = u.charPowerSeries.newtonSlopeMultiplicity v σ ∧
      ∀ E' : M →L[K] M, IsRieszColemanProjection u Q E' → E.range ≤ E'.range := by
  have hN := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  have hc : 0 < b ^ h := Real.rpow_pos_of_pos (zero_lt_one.trans hb) h
  obtain ⟨g, hg⟩ := Polynomial.exists_isPureSlopeFactorization v hb hv hQS.coeff_zero_eq_one
  obtain ⟨e, he, hdim, -⟩ :=
    hu.exists_isRieszColemanProjection_of_isPureSlopeFactorization v hQS.isEntire hQS.eq_mul
      (hQS.isCoprime hN hc) hg
  have hcount : (Q.newtonSlopes v).count σ = u.charPowerSeries.newtonSlopeMultiplicity v σ := by
    rw [← Polynomial.newtonSlopeMultiplicity_coe,
      hQS.newtonSlopeMultiplicity_left v hb hv hN.toIsDistinguished, ite_eq_left hσh]
  refine ⟨g σ, e σ, hg.coeff_zero σ, hg.newtonSlopes_eq σ,
    (hg.natDegree_apply (fun _ ↦ v.top_iff.mp) σ).trans hcount, hg.dvd σ, he σ,
    (hdim σ).trans hcount, fun E' hE' ↦ ?_⟩
  exact (he σ).range_le_range_of_dvd hE' (leadingCoeff_ne_zero.mpr (hg.apply_ne_zero σ)).isUnit
    (hg.dvd σ)

section Summand

variable {F N : Type*} [NormedAddCommGroup F] [Module K F] [IsBoundedSMul K F]
  [FiniteDimensional K F] [SeminormedAddCommGroup N] [Module K N]

omit [IsBoundedSMul K M] in
/-- **A slope-separated invariant summand gives the finite-slope factorisation.** Let `u` be
`(Pr)`-compact, upper triangular for a bounded splitting `i r + j s = id` through a
finite-dimensional `F` and a complement `N`, so that `H_u = Q * S` for the finite factor
`Q = det (1 - T (r u i))` and the complementary Fredholm series `S = det (1 - T (s u j))`. If
every finite slope of `Q` is at most `h` and `S` has no slopes at most `h`, then this is the
normalised entire preparation of `H_u` at `b ^ h` in the degree
`N_h = ∑ᶠ s ∈ Set.Iic h, H_u.newtonSlopeMultiplicity v s`, that is, `Q = Q_(≤h)` and
`S = S_(>h)`. -/
theorem IsPrCompact.isEntirePreparation_of_split (hu : u.IsPrCompact) (hF : TauCeti.HasPr K F)
    (hN : TauCeti.HasPr K N) (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0) {h : ℝ}
    (hQ : ∀ σ ∈ (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev.newtonSlopes v, σ ≤ h)
    (hS : ∀ σ ≤ h, (s.comp (u.comp j)).charPowerSeries.newtonSlopeMultiplicity v σ = 0) :
    IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v σ) u.charPowerSeries
      (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev
      (s.comp (u.comp j)).charPowerSeries := by
  rw [TauCeti.charPowerSeries_eq_projectiveCharpolyRev_mul_of_split hu hF hN i r j s hsplit htri]
  exact ((hu.comp_clm j hN).clm_comp s hN).isEntire_charPowerSeries
    |>.isEntirePreparation_finsum_newtonSlopeMultiplicity v hb hv
      (constantCoeff_charPowerSeries _) (LinearMap.coeff_projectiveCharpolyRev_zero _) hQ hS

omit [IsBoundedSMul K M] in
/-- Under the hypotheses of `IsPrCompact.isEntirePreparation_of_split`, any normalised entire
preparation of `H_u` at `b ^ h` in the degree `N_h` has factors `det (1 - T (r u i))` and
`det (1 - T (s u j))`. -/
private theorem IsPrCompact.eq_of_split (hu : u.IsPrCompact) (hF : TauCeti.HasPr K F)
    (hN : TauCeti.HasPr K N) (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0) {h : ℝ}
    (hQ : ∀ σ ∈ (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev.newtonSlopes v, σ ≤ h)
    (hS : ∀ σ ≤ h, (s.comp (u.comp j)).charPowerSeries.newtonSlopeMultiplicity v σ = 0)
    {Q : K[X]} {S : K⟦X⟧}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v σ) u.charPowerSeries Q S) :
    Q = (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev ∧
      S = (s.comp (u.comp j)).charPowerSeries :=
  hQS.unique (hu.isEntirePreparation_of_split v hb hv hF hN i r j s hsplit htri hQ hS)
    (hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) h)

omit hb hv in
/-- **An invertible invariant summand coprime to its complement.** Let `u` be `(Pr)`-compact, upper
triangular for a bounded splitting `i r + j s = id` through a finite-dimensional `F` and a
complement `N`, with `u` invertible on `F`. If `Q = det (1 - T (r u i))` is coprime among entire
series to the complementary Fredholm series `det (1 - T (s u j))`, then the range of a
Riesz–Coleman projection of `u` for `Q` is the image of `F`. -/
theorem IsPrCompact.range_eq_range_of_split_of_isCoprime (hu : u.IsPrCompact)
    (hF : TauCeti.HasPr K F) (hN : TauCeti.HasPr K N)
    (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0)
    (hunit : IsUnit (r.comp (u.comp i) : F →ₗ[K] F))
    (hcop : IsCoprime
      (IsEntire.polynomialHom (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev)
      ⟨(s.comp (u.comp j)).charPowerSeries,
        IsEntire.mem_subring.mpr ((hu.comp_clm j hN).clm_comp s hN).isEntire_charPowerSeries⟩)
    {E : M →L[K] M}
    (hE : IsRieszColemanProjection u (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev E) :
    E.range = i.range := by
  set Q := (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev
  have hQS : u.charPowerSeries = (Q : K⟦X⟧) * (s.comp (u.comp j)).charPowerSeries :=
    TauCeti.charPowerSeries_eq_projectiveCharpolyRev_mul_of_split hu hF hN i r j s hsplit htri
  have hdeg := LinearMap.natDegree_projectiveCharpolyRev_eq_finrank_of_isUnit hunit
  have hQ0 : Q ≠ 0 := LinearMap.projectiveCharpolyRev_ne_zero _
  -- `i` intertwines `r u i` with `u`, and Cayley–Hamilton kills `Q*(r u i)`, so the image of `F`
  -- lies in `range E = ker Q*(u)`; the two have the same dimension `deg Q`.
  have hsemi := semiconj_of_split i r j s hsplit htri
  have hCH : Polynomial.aeval (r.comp (u.comp i)) Q.reverse = 0 := by
    refine ContinuousLinearMap.coe_injective ?_
    rw [toLinearMap_aeval, toLinearMap_zero]
    exact LinearMap.aeval_reverse_projectiveCharpolyRev_eq_zero_of_rankAtStalk_le fun _ ↦ by
      rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, hdeg]
  have hle : i.range ≤ E.range := by
    rintro _ ⟨x, rfl⟩
    rw [hE.toIsSpectralProjection.range_eq_ker_spectral, LinearMap.mem_ker, coe_coe,
      ← hsemi.aeval _ x, hCH, zero_apply, map_zero]
  have hinj : Function.Injective i := fun x y hxy ↦
    ((Module.End.isUnit_iff _).mp hunit).injective (by simp [hxy])
  have : FiniteDimensional K E.range :=
    hE.finite_range_of_isPrCompact (leadingCoeff_ne_zero.mpr hQ0).isUnit hu
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [LinearMap.finrank_range_of_inj hinj, hE.finrank_range_of_isPrCompact hu
    ((hu.comp_clm j hN).clm_comp s hN).isEntire_charPowerSeries hQS hcop, hdeg]

/-- **An invertible slope-separated invariant summand is the finite-slope part.** Let `u` be
`(Pr)`-compact, upper triangular for a bounded splitting `i r + j s = id` through a
finite-dimensional `F` and a complement `N`. Suppose that `u` is invertible on `F`, that every
finite slope of `Q = det (1 - T (r u i))` is at most `h`, and that the complementary Fredholm series
`det (1 - T (s u j))` has no slopes at most `h`. Then the finite-slope summand
`M_(≤h) = ker Q_(≤h)*(u)`, the range of a Riesz–Coleman projection of `u` for the polynomial factor
of the normalised entire preparation of `H_u` at `b ^ h`, is the image of `F`. Invertibility is
needed: a summand on which `u` is nilpotent is invisible to the Fredholm series. -/
theorem IsPrCompact.range_eq_range_of_split (hu : u.IsPrCompact) (hF : TauCeti.HasPr K F)
    (hN : TauCeti.HasPr K N) (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0)
    (hunit : IsUnit (r.comp (u.comp i) : F →ₗ[K] F)) {h : ℝ}
    (hQ : ∀ σ ∈ (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev.newtonSlopes v, σ ≤ h)
    (hS : ∀ σ ≤ h, (s.comp (u.comp j)).charPowerSeries.newtonSlopeMultiplicity v σ = 0)
    {Q : K[X]} {S : K⟦X⟧} {E : M →L[K] M}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v σ) u.charPowerSeries Q S)
    (hE : IsRieszColemanProjection u Q E) :
    E.range = i.range := by
  have hc : 0 < b ^ h := Real.rpow_pos_of_pos (zero_lt_one.trans hb) h
  have hdist := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  obtain ⟨rfl, rfl⟩ := hu.eq_of_split v hb hv hF hN i r j s hsplit htri hQ hS hQS
  exact hu.range_eq_range_of_split_of_isCoprime hF hN i r j s hsplit htri hunit
    (hQS.isCoprime hdist hc) hE

omit hb hv in
/-- **The Riesz–Coleman projector of a coprime invariant splitting.** Let `u` be `(Pr)`-compact and
block diagonal for a bounded splitting `i r + j s = id` through a finite-dimensional `F` and a
complement `N`, with `u` invertible on `F`. If `Q = det (1 - T (r u i))` is coprime among entire
series to the complementary Fredholm series `det (1 - T (s u j))`, then the Riesz–Coleman
projection of `u` for `Q` is the projection `i r` onto `F` along `N`. -/
theorem IsPrCompact.eq_comp_of_split_of_isCoprime [ContinuousConstSMul K N] (hu : u.IsPrCompact)
    (hF : TauCeti.HasPr K F) (hN : TauCeti.HasPr K N)
    (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0)
    (hrj : r.comp (u.comp j) = 0) (hunit : IsUnit (r.comp (u.comp i) : F →ₗ[K] F))
    (hcop : IsCoprime
      (IsEntire.polynomialHom (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev)
      ⟨(s.comp (u.comp j)).charPowerSeries,
        IsEntire.mem_subring.mpr ((hu.comp_clm j hN).clm_comp s hN).isEntire_charPowerSeries⟩)
    {E : M →L[K] M}
    (hE : IsRieszColemanProjection u (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev E) :
    E = i.comp r := by
  set Q := (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev
  have hlc : IsUnit Q.leadingCoeff :=
    (leadingCoeff_ne_zero.mpr (LinearMap.projectiveCharpolyRev_ne_zero _)).isUnit
  have hrange := hu.range_eq_range_of_split_of_isCoprime hF hN i r j s hsplit htri hunit hcop hE
  -- `E` fixes the image of `F`.
  have hEi (x : F) : E (i x) = i x := by
    obtain ⟨y, hy⟩ : i x ∈ E.range := hrange ▸ LinearMap.mem_range_self _ x
    rw [← hy]
    simpa only [mul_apply_eq_comp, coe_coe] using
      congr($(hE.toIsSpectralProjection.isIdempotentElem.eq) y)
  -- `E` kills the image of `N`: there `j` intertwines `s u j` with `u`, and `Q*(s u j)` is
  -- invertible because `Q` is coprime to `det (1 - T (s u j))`.
  have hEj (y : N) : E (j y) = 0 := by
    have hsemi := semiconj_of_split j s i r ((add_comm _ _).trans hsplit) hrj
    obtain ⟨w, hw⟩ := ((((hu.comp_clm j hN).clm_comp s hN).isUnit_aeval_reverse_iff
      hlc).mpr hcop).exists_right_inv
    have hy : j y ∈ LinearMap.ker (E : M →ₗ[K] M) := by
      rw [← hE.toIsSpectralProjection.range_spectral_eq_ker]
      have hjw := hsemi.aeval Q.reverse (w y)
      simp only [coe_coe] at hjw
      exact ⟨j (w y), by rw [coe_coe, ← hjw, ← mul_apply_eq_comp, hw, one_apply_eq_self]⟩
    simpa only [LinearMap.mem_ker, coe_coe] using hy
  ext x
  simpa [hEi, hEj] using (congr(E $(congr($hsplit x)))).symm

/-- **The finite-slope projector of a slope-separated invariant splitting.** Let `u` be
`(Pr)`-compact and block diagonal for a bounded splitting `i r + j s = id` through a
finite-dimensional `F` and a complement `N`. Suppose that `u` is invertible on `F`, that every
finite slope of `Q = det (1 - T (r u i))` is at most `h`, and that the complementary Fredholm series
`det (1 - T (s u j))` has no slopes at most `h`. Then the Riesz–Coleman projection of `u` for the
polynomial factor of the normalised entire preparation of `H_u` at `b ^ h` is the projection
`i r` onto `F` along `N`. -/
theorem IsPrCompact.eq_comp_of_split [ContinuousConstSMul K N] (hu : u.IsPrCompact)
    (hF : TauCeti.HasPr K F) (hN : TauCeti.HasPr K N)
    (i : F →L[K] M) (r : M →L[K] F) (j : N →L[K] M) (s : M →L[K] N)
    (hsplit : i.comp r + j.comp s = .id K M) (htri : s.comp (u.comp i) = 0)
    (hrj : r.comp (u.comp j) = 0) (hunit : IsUnit (r.comp (u.comp i) : F →ₗ[K] F)) {h : ℝ}
    (hQ : ∀ σ ∈ (r.comp (u.comp i) : F →ₗ[K] F).projectiveCharpolyRev.newtonSlopes v, σ ≤ h)
    (hS : ∀ σ ≤ h, (s.comp (u.comp j)).charPowerSeries.newtonSlopeMultiplicity v σ = 0)
    {Q : K[X]} {S : K⟦X⟧} {E : M →L[K] M}
    (hQS : IsEntirePreparation (b ^ h)
      (∑ᶠ σ ∈ Set.Iic h, u.charPowerSeries.newtonSlopeMultiplicity v σ) u.charPowerSeries Q S)
    (hE : IsRieszColemanProjection u Q E) :
    E = i.comp r := by
  have hc : 0 < b ^ h := Real.rpow_pos_of_pos (zero_lt_one.trans hb) h
  have hdist := hu.isMulDistinguished_finsum_newtonSlopeMultiplicity v hb hv h
  obtain ⟨rfl, rfl⟩ := hu.eq_of_split v hb hv hF hN i r j s hsplit htri hQ hS hQS
  exact hu.eq_comp_of_split_of_isCoprime hF hN i r j s hsplit htri hrj hunit
    (hQS.isCoprime hdist hc) hE

end Summand

end Field

end ContinuousLinearMap
