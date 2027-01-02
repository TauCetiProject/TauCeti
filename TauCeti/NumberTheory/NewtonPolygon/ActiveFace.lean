/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import TauCeti.NumberTheory.NewtonPolygon.GaussNorm
public import TauCeti.Analysis.Convex.Sequence.Derivative
public import TauCeti.Analysis.Convex.Sequence.Vertex

/-!
# Active coefficients and finite Newton faces

If the weighted coefficient norms of a nonzero series are bounded at `b ^ τ`, then at every
smaller radius `b ^ σ` its Newton polygon has a finite face. Its absolute endpoints are the
first and last indices attaining the Gauss norm. The extra radius is essential: at a
convergence boundary a finite set of active coefficients can lie on an infinite polygon ray.

`PowerSeries.isFiniteFace_newtonPolygon_iff` identifies finite faces with the existing
`IsLowestDominant` and `IsDistinguished` predicates, without introducing new active-index
definitions. The one-sided derivatives of the real supporting value are the negatives of
these indices; a positive-width face gives a corner. Boundedness at the larger radius
suffices, so restrictedness there is more than is needed. Completeness is not required.

For a polynomial `f` of degree `d` with leading coefficient `a_d`, the face of the greatest finite
slope `m` ends at the leading point, so at the radius `b ^ m` the leading term attains the Gauss
norm. Hence `b ^ m` is the spectral value of the monic polynomial `a_d⁻¹ f`,
`max_{i < d} (‖aᵢ‖ / ‖a_d‖) ^ (1 / (d - i))`
(`Polynomial.rpow_eq_spectralValue_of_mem_newtonSlopes`). Without finite slopes, the spectral
value of `f` is `0` (`Polynomial.spectralValue_eq_zero_of_newtonSlopes_eq_zero`).

## References

* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Chapter IV §§3–4.
-/

public section

open TauCeti Set

namespace PowerSeries

variable {K : Type*} [NormedDivisionRing K] (f : PowerSeries K)
  (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
  (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
  {σ τ : ℝ}

include hb hv

/-- Below a radius with bounded weighted coefficients, the Newton polygon of a nonzero
series has a finite nonempty face. -/
theorem exists_isFiniteFace_newtonPolygon_of_hasGaussNorm
    (hf : f.HasGaussNorm norm (b ^ τ)) (hf0 : f ≠ 0) (hστ : σ < τ) :
    ∃ l u : ℕ, IsFiniteFace (f.newtonPolygon v) σ l u := by
  have hr := hf.isRestricted_of_abs_lt
    ((abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hb hστ))
  obtain ⟨d, hd⟩ := supportingValue_ne_bot_iff.mp
    ((hasGaussNorm_iff_supportingValue_ne_bot f v hb hv τ).mp hf)
  have he := f.isLowerConvexEnvelope_newtonPolygon
    (isAdmissible_iff.mpr ⟨d, τ, hd⟩)
  obtain ⟨c, i, hc, hi⟩ :=
    exists_isSupportingLine_mem_supportingFace_of_isRestricted f v hb hv hr hf0
  exact (f.isConvexSeq_newtonPolygon v).exists_isFiniteFace_of_finite_supportingFace
    (he.isSupportingLine_iff.mpr hc)
    ((he.isSupportingLine_iff.mpr (isSupportingLine_iff_forall.mpr hd)).finite_supportingFace hστ c)
    ⟨i, he.supportingFace_subset hc hi⟩

/-- A finite Newton face of slope `σ` makes the weighted coefficient norms bounded at some radius
strictly larger than `b ^ σ`. -/
theorem exists_lt_hasGaussNorm_of_isFiniteFace_newtonPolygon {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l u) :
    ∃ τ, σ < τ ∧ f.HasGaussNorm norm (b ^ τ) := by
  have hadm : IsAdmissible fun n ↦ v (coeff n f) :=
    isAdmissible_of_lowerConvexEnvelope_ne_top (f.newtonPolygon_def v ▸ hface.left_ne_top)
  obtain ⟨ε, hε, heq⟩ :=
    hface.exists_pos_supportingValue_eq_right (f.isConvexSeq_newtonPolygon v)
  have hd : IsSupportingLine (f.newtonPolygon v) (σ + ε)
      ((f.newtonPolygon v u).untop₀ - (σ + ε) * u) :=
    TauCeti.isSupportingLine_iff.mpr (heq _ ⟨by linarith, le_rfl⟩).ge
  exact ⟨σ + ε, by linarith,
    (hasGaussNorm_iff_supportingValue_ne_bot f v hb hv _).mpr <| ne_bot_of_le_ne_bot
      (EReal.coe_ne_bot _) (TauCeti.isSupportingLine_iff.mp
        ((f.isLowerConvexEnvelope_newtonPolygon hadm).isSupportingLine_iff.mp hd))⟩

/-- A finite Newton face makes the series restricted at its slope radius. -/
theorem isRestricted_of_isFiniteFace_newtonPolygon {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l u) : f.IsRestricted (b ^ σ) := by
  obtain ⟨τ, hστ, hG⟩ := exists_lt_hasGaussNorm_of_isFiniteFace_newtonPolygon f v hb hv hface
  exact hG.isRestricted_of_abs_lt
    ((abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt hb hστ))

/-- A finite Newton face of slope `σ` identifies its endpoints as the first and last active
coefficients at `b ^ σ`. No boundedness hypothesis is needed: the face makes the weighted
coefficients bounded at a strictly larger radius, so `f` is restricted at `b ^ σ`. -/
theorem isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon
    {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l u) :
    TauCeti.PowerSeries.IsLowestDominant (b ^ σ) l f ∧
      TauCeti.PowerSeries.IsDistinguished (b ^ σ) u f := by
  have hG := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
    (isRestricted_of_isFiniteFace_newtonPolygon f v hb hv hface)
  have hf0 : f ≠ 0 := by
    intro hf
    have hl := hface.left_ne_top
    simp [hf, newtonPolygon_zero] at hl
  have he := f.isLowerConvexEnvelope_newtonPolygon
    (isAdmissible_iff_exists_supportingValue_ne_bot.mpr
      ⟨σ, (hasGaussNorm_iff_supportingValue_ne_bot f v hb hv σ).mp hG⟩)
  obtain ⟨c, hc, hcf⟩ := hface.exists_intercept
  have hcval : c = -Real.logb b (f.gaussNorm norm (b ^ σ)) := EReal.coe_injective
    ((supportingValue_eq_coe_of_mem_supportingFace hc
      (hcf.symm.subset ⟨le_rfl, hface.left_le_right⟩)).symm.trans
      (supportingValue_newtonPolygon_eq_neg_logb_gaussNorm f v hb hv hG hf0))
  have hc' := he.isSupportingLine_iff.mp hc
  have hl : IsLeast (supportingFace (fun n => v (f.coeff n)) σ c) l :=
    (he.isLeast_supportingFace_iff hc').mp
      ⟨hcf.symm.subset ⟨le_rfl, hface.left_le_right⟩, fun n hn => (hcf.subset hn).1⟩
  have hu : IsGreatest (supportingFace (fun n => v (f.coeff n)) σ c) u := by
    refine ⟨?_, fun n hn => (hcf.subset (he.supportingFace_subset hc' hn)).2⟩
    rw [mem_supportingFace, ← he.eq_right_of_isFiniteFace hface]
    exact mem_supportingFace.mp (hcf.symm.subset ⟨hface.left_le_right, le_rfl⟩)
  rw [hcval] at hl hu
  exact ⟨(isLowestDominant_iff_isLeast_supportingFace f v hb hv hG l).mpr hl,
    (isDistinguished_iff_isGreatest_supportingFace f v hb hv hG u).mpr hu⟩

/-- At a radius `b ^ σ` strictly below a radius `b ^ τ` with bounded weighted coefficients,
the finite Newton face has endpoints `l, u` exactly when these are the first and last active
coefficients. -/
theorem isFiniteFace_newtonPolygon_iff (hf : f.HasGaussNorm norm (b ^ τ))
    (hστ : σ < τ) {l u : ℕ} :
    IsFiniteFace (f.newtonPolygon v) σ l u ↔
      TauCeti.PowerSeries.IsLowestDominant (b ^ σ) l f ∧
      TauCeti.PowerSeries.IsDistinguished (b ^ σ) u f := by
  have hactive {i j : ℕ} (hface : IsFiniteFace (f.newtonPolygon v) σ i j) :=
    isLowestDominant_and_isDistinguished_of_isFiniteFace_newtonPolygon f v hb hv hface
  refine ⟨hactive, fun ⟨hl, hu⟩ => ?_⟩
  obtain ⟨l', u', hface⟩ :=
    exists_isFiniteFace_newtonPolygon_of_hasGaussNorm f v hb hv hf hl.ne_zero hστ
  obtain ⟨hl', hu'⟩ := hactive hface
  obtain rfl := hl.unique hl'
  obtain rfl := hu.unique hu'
  exact hface

/-- The left derivative of the real Newton supporting value is minus the first active
coefficient index. The radius `b ^ σ` lies strictly below a radius `b ^ τ` with bounded
weighted coefficients. -/
theorem hasDerivWithinAt_supportingValue_newtonPolygon_toReal_left
    (hf : f.HasGaussNorm norm (b ^ τ)) (hστ : σ < τ) {l : ℕ}
    (hl : TauCeti.PowerSeries.IsLowestDominant (b ^ σ) l f) :
    HasDerivWithinAt (fun s => (supportingValue (f.newtonPolygon v) s).toReal)
      (-(l : ℝ)) (Iic σ) σ := by
  obtain ⟨i, j, hface⟩ :=
    exists_isFiniteFace_newtonPolygon_of_hasGaussNorm f v hb hv hf hl.ne_zero hστ
  have hi := ((isFiniteFace_newtonPolygon_iff f v hb hv hf hστ).mp hface).1
  obtain rfl := hl.unique hi
  exact hface.hasDerivWithinAt_supportingValue_toReal_left (f.isConvexSeq_newtonPolygon v)

/-- The right derivative of the real Newton supporting value is minus the last active
coefficient index. The radius `b ^ σ` lies strictly below a radius `b ^ τ` with bounded
weighted coefficients. -/
theorem hasDerivWithinAt_supportingValue_newtonPolygon_toReal_right
    (hf : f.HasGaussNorm norm (b ^ τ)) (hστ : σ < τ) {u : ℕ}
    (hu : TauCeti.PowerSeries.IsDistinguished (b ^ σ) u f) :
    HasDerivWithinAt (fun s => (supportingValue (f.newtonPolygon v) s).toReal)
      (-(u : ℝ)) (Ici σ) σ := by
  obtain ⟨i, j, hface⟩ :=
    exists_isFiniteFace_newtonPolygon_of_hasGaussNorm f v hb hv hf hu.ne_zero hστ
  have hj := ((isFiniteFace_newtonPolygon_iff f v hb hv hf hστ).mp hface).2
  obtain rfl := hu.unique hj
  exact hface.hasDerivWithinAt_supportingValue_toReal_right (f.isConvexSeq_newtonPolygon v)

/-- In the interior of the boundedness range, the real Newton supporting value is
differentiable exactly when its first and last active coefficients coincide. -/
theorem differentiableAt_supportingValue_newtonPolygon_toReal_iff
    (hf : f.HasGaussNorm norm (b ^ τ)) (hστ : σ < τ) {l u : ℕ}
    (hl : TauCeti.PowerSeries.IsLowestDominant (b ^ σ) l f)
    (hu : TauCeti.PowerSeries.IsDistinguished (b ^ σ) u f) :
    DifferentiableAt ℝ (fun s => (supportingValue (f.newtonPolygon v) s).toReal) σ ↔ l = u := by
  have hface := (isFiniteFace_newtonPolygon_iff f v hb hv hf hστ).mpr ⟨hl, hu⟩
  exact hface.differentiableAt_supportingValue_toReal_iff (f.isConvexSeq_newtonPolygon v)

end PowerSeries

namespace Polynomial

/-- At every radius, the endpoints of a polynomial's finite Newton face are exactly the
first and last indices attaining its Gauss norm. -/
theorem isFiniteFace_newtonPolygon_iff {K : Type*} [NormedDivisionRing K] (p : K[X])
    (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (σ : ℝ) {l u : ℕ} :
    IsFiniteFace (p.newtonPolygon v) σ l u ↔
      TauCeti.PowerSeries.IsLowestDominant (b ^ σ) l (p : PowerSeries K) ∧
      TauCeti.PowerSeries.IsDistinguished (b ^ σ) u (p : PowerSeries K) := by
  rw [← p.newtonPolygon_coe v]
  exact PowerSeries.isFiniteFace_newtonPolygon_iff (p : PowerSeries K) v hb hv
    (τ := σ + 1) (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
      (TauCeti.PowerSeries.isRestricted_polynomial p))
    (by linarith)

section GreatestSlope

variable {K : Type*} [NormedDivisionRing K] {v : AddValuation K (WithTop ℝ)} {b : ℝ}

/-- `Polynomial.rpow_eq_spectralValue_of_mem_newtonSlopes` for a monic polynomial. -/
private theorem rpow_eq_spectralValue_of_monic (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K[X]} (hmon : f.Monic) {m : ℝ}
    (hm : m ∈ f.newtonSlopes v) (hle : ∀ s ∈ f.newtonSlopes v, s ≤ m) :
    b ^ m = spectralValue f := by
  have hv0 (x : K) (hx : v x = ⊤) : x = 0 := v.top_iff.mp hx
  -- the face of slope `m` ends at the leading point and has positive width
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon
    (newtonPolygon_ne_top_of_ne_zero hv0 hmon.ne_zero) m
  have hu : u = f.natDegree := by
    rw [right_eq_natTrailingDegree_add_card_filter_newtonSlopes_le hv0 hface,
      Multiset.filter_eq_self.mpr hle, card_newtonSlopes f v hv0]
    have := natTrailingDegree_le_natDegree f
    omega
  have hlu : l < f.natDegree := by
    have := Multiset.count_pos.mpr hm
    rw [count_newtonSlopes_of_isFiniteFace hface] at this
    omega
  -- its endpoints are the first and last indices attaining the Gauss norm at `b ^ m`
  obtain ⟨hl, hu'⟩ := (isFiniteFace_newtonPolygon_iff f v hb hv m).mp hface
  have hbm : 0 < b ^ m := Real.rpow_pos_of_pos (zero_lt_one.trans hb) m
  have hG : (f : PowerSeries K).gaussNorm norm (b ^ m) = (b ^ m) ^ f.natDegree := by
    rw [← hu'.norm_coeff_mul_pow_eq, Polynomial.coeff_coe, hu, coeff_natDegree, hmon.leadingCoeff,
      norm_one, one_mul]
  have hsplit {i : ℕ} (hi : i ≤ f.natDegree) :
      (b ^ m) ^ f.natDegree = (b ^ m) ^ (f.natDegree - i) * (b ^ m) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  refine le_antisymm (le_ciSup_of_le (spectralValueTerms_bddAbove f) l (le_of_eq ?_))
    (ciSup_le fun i ↦ ?_)
  · -- the term at `l` is `b ^ m`
    have hl' : ‖f.coeff l‖ = (b ^ m) ^ (f.natDegree - l) := by
      refine mul_right_cancel₀ (pow_pos hbm l).ne' ?_
      rw [← hsplit hlu.le, ← hG, ← hl.norm_coeff_mul_pow_eq, Polynomial.coeff_coe]
    rw [spectralValueTerms_of_lt_natDegree _ hlu, hl', one_div, ← Nat.cast_sub hlu.le,
      Real.pow_rpow_inv_natCast hbm.le (by omega)]
  · -- every term is at most `b ^ m`
    rcases lt_or_ge i f.natDegree with hi | hi
    · rw [spectralValueTerms_of_lt_natDegree _ hi, one_div, ← Nat.cast_sub hi.le,
        Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hbm.le
          (by exact_mod_cast Nat.sub_pos_of_lt hi), Real.rpow_natCast,
        ← mul_le_mul_iff_left₀ (pow_pos hbm i), ← hsplit hi.le, ← hG]
      simpa using PowerSeries.le_gaussNorm norm (b ^ m) (f : PowerSeries K) hl.hasGaussNorm i
    · rw [spectralValueTerms_of_natDegree_le _ hi]
      exact hbm.le

/-- **The greatest finite slope as a spectral value.** Let the norm be `‖x‖ = b ^ (-v x)` for
`x ≠ 0`, with `1 < b`. If `m` is the greatest finite slope of a polynomial `f` of degree `d` with
leading coefficient `a_d`, then `b ^ m` is the spectral value of the monic polynomial `a_d⁻¹ f`,
that is `b ^ m = max_{i < d} (‖aᵢ‖ / ‖a_d‖) ^ (1 / (d - i))`: the line of slope `m` through the
leading point is the one of smallest slope lying on or below every coefficient point. -/
theorem rpow_eq_spectralValue_of_mem_newtonSlopes (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {f : K[X]} {m : ℝ} (hm : m ∈ f.newtonSlopes v)
    (hle : ∀ s ∈ f.newtonSlopes v, s ≤ m) :
    b ^ m = spectralValue (C f.leadingCoeff⁻¹ * f) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hm
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hs := newtonSlopes_C_mul f v (c := f.leadingCoeff⁻¹) fun h ↦ inv_ne_zero ha (v.top_iff.mp h)
  exact rpow_eq_spectralValue_of_monic hb hv (monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ ha)) (hs ▸ hm) (hs ▸ hle)

end GreatestSlope

/-- If a polynomial `f` has no finite slopes, then all of its coefficients below the degree
vanish, so its spectral value is `0`. -/
theorem spectralValue_eq_zero_of_newtonSlopes_eq_zero {R : Type*} [SeminormedRing R]
    {v : AddValuation R (WithTop ℝ)} (hv : ∀ x, v x = ⊤ → x = 0) {f : R[X]}
    (h : f.newtonSlopes v = 0) : spectralValue f = 0 := by
  have hcard := card_newtonSlopes f v hv
  rw [h, Multiset.card_zero] at hcard
  refine le_antisymm (ciSup_le fun i ↦ ?_) (spectralValue_nonneg f)
  rcases lt_or_ge i f.natDegree with hi | hi
  · rw [spectralValueTerms_of_lt_natDegree _ hi,
      coeff_eq_zero_of_lt_natTrailingDegree (by omega), norm_zero, one_div, ← Nat.cast_sub hi.le,
      Real.zero_rpow (inv_ne_zero (by exact_mod_cast (Nat.sub_pos_of_lt hi).ne'))]
  · rw [spectralValueTerms_of_natDegree_le _ hi]

end Polynomial
