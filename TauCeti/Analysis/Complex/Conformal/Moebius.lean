/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.Deriv.Mobius

/-!
# Unit-disc Moebius factors

This file packages the standard Moebius factor
`z ↦ (z - a) / (1 - conj a * z)` as a bundled self-map of the complex unit disc.  It is
the elementary automorphism API used by the Schwarz--Pick lemma and the classification of the
disc automorphisms: the map sends `a` to `0`, its norm is the
pseudo-hyperbolic expression from `z` to `a`, and the inverse is the factor with center
`-a`.  The same map is also bundled as an equivalence and as a homeomorphism of the
unit disc.

Composed with the Moebius formula of a centre `a` with `‖a‖ ≤ 1`, a Hölder function with values in
a closed disc of radius `R < 1` stays Hölder, with the same exponent
(`TauCeti.holderOnWith_unitDiscMoebiusFormula_comp`): the formula is Lipschitz on that disc.

Precomposition with `w ↦ (w + z) / (1 + conj z * w)` preserves holomorphy and injectivity on the
unit disc (`DifferentiableOn.comp_unitDiscMoebiusFormula`,
`Set.InjOn.comp_unitDiscMoebiusFormula`). The derivatives at `0` of
`w ↦ f ((w + z) / (1 + conj z * w))` are recorded in
`DifferentiableAt.deriv_comp_unitDiscMoebiusFormula_zero` and
`Filter.Eventually.iteratedDeriv_two_comp_unitDiscMoebiusFormula_zero`: they are the first- and
second-order chain rules through the unit-disc Moebius formula centred at `-z`.
-/

public section

namespace TauCeti

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-- The standard Moebius factor of the unit disc sending `a` to `0`. -/
noncomputable def unitDiscMoebius (a z : Complex.UnitDisc) : Complex.UnitDisc :=
  Complex.UnitDisc.mk
    (((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)))
    (by
      have h := pseudoHyperbolicExpr_lt_one_unitDisc z a
      rw [pseudoHyperbolicExpr_def] at h
      simpa using h)

/-- The defining formula for the unit-disc Moebius factor. -/
@[simp, norm_cast]
lemma coe_unitDiscMoebius (a z : Complex.UnitDisc) :
    (unitDiscMoebius a z : ℂ) =
      ((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)) :=
  by simp [unitDiscMoebius]

/-- The unit-disc Moebius factor centered at zero is the identity. -/
@[simp]
lemma unitDiscMoebius_zero (z : Complex.UnitDisc) :
    unitDiscMoebius 0 z = z := by
  ext
  simp

/-- The unit-disc Moebius factor sends its center to zero. -/
@[simp]
lemma unitDiscMoebius_self (a : Complex.UnitDisc) :
    unitDiscMoebius a a = 0 := by
  ext
  simp

/-- The unit-disc Moebius factor sends zero to the negative of its center. -/
@[simp]
lemma unitDiscMoebius_apply_zero (a : Complex.UnitDisc) :
    unitDiscMoebius a 0 = -a := by
  ext
  simp

/-- The norm of the Moebius factor is the pseudo-hyperbolic expression. -/
lemma norm_unitDiscMoebius (a z : Complex.UnitDisc) :
    ‖(unitDiscMoebius a z : ℂ)‖ = pseudoHyperbolicExpr (z : ℂ) (a : ℂ) :=
  (pseudoHyperbolicExpr_def (z : ℂ) (a : ℂ)).symm

/-- A unit-disc Moebius factor vanishes exactly at its center. -/
@[simp]
lemma unitDiscMoebius_eq_zero_iff (a z : Complex.UnitDisc) :
    unitDiscMoebius a z = 0 ↔ z = a := by
  rw [← Complex.UnitDisc.coe_inj, Complex.UnitDisc.coe_zero, norm_eq_zero.symm,
    norm_unitDiscMoebius]
  exact pseudoHyperbolicExpr_eq_zero_iff_unitDisc z a

/-- The scalar unit-disc Moebius formula maps the open unit disc to itself. -/
lemma mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff, ← pseudoHyperbolicExpr_def]
  exact
    pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (by simpa only [mem_ball_zero_iff] using hz) ha

/-- The scalar formula of a unit-disc Moebius factor maps the open unit disc to itself. -/
lemma mapsTo_ball_unitDiscMoebiusFormula (a : Complex.UnitDisc) :
    MapsTo
      (fun z : ℂ => (z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z))
      (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one a.norm_lt_one

/-- The scalar Moebius formula with center of norm less than one is holomorphic on the unit disc. -/
lemma differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hden :
      1 - (starRingEnd ℂ) a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le ha
  have hnum :
      DifferentiableWithinAt ℂ (fun z : ℂ => z - a) (ball (0 : ℂ) 1) z :=
    differentiableWithinAt_id.sub (differentiableWithinAt_const (c := a))
  have hden_diff :
      DifferentiableWithinAt ℂ
        (fun z : ℂ => 1 - (starRingEnd ℂ) a * z) (ball (0 : ℂ) 1) z :=
    (differentiableWithinAt_const (c := (1 : ℂ))).sub
      ((differentiableWithinAt_const (c := (starRingEnd ℂ) a)).mul
        differentiableWithinAt_id)
  exact hnum.div hden_diff hden

/-- The complex derivative of the scalar unit-disc Moebius factor
`z ↦ (z - a) / (1 - conj a * z)` at a point `p` where the denominator is nonzero.  Its value at
`p = 0` (with center `-z`) is `1 - ‖z‖ ^ 2`, and at `p = a` it is `1 / (1 - ‖a‖ ^ 2)`, the two
factors that appear in the infinitesimal Schwarz--Pick estimate. -/
lemma hasDerivAt_unitDiscMoebiusFormula (a p : ℂ)
    (hp : 1 - (starRingEnd ℂ) a * p ≠ 0) :
    HasDerivAt (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * p) ^ 2) p := by
  -- The factor is the fractional-linear map with `k = n = 1`, `l = -a`, `m = -conj a`.
  have hfun : (fun z : ℂ => (1 * z + -a) / (-(starRingEnd ℂ) a * z + 1)) =
      fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z) := by
    funext z
    ring
  have h := hasDerivAt_mul_add_div_mul_add (k := 1) (l := -a) (m := -(starRingEnd ℂ) a) (n := 1)
    (z := p) (by rwa [neg_mul, neg_add_eq_sub])
  rw [hfun] at h
  exact h.congr_deriv (by ring)

/-- The scalar unit-disc Moebius factor `z ↦ (z - a) / (1 - conj a * z)` has the difference
quotient `(1 - conj a * a) / ((1 - conj a * s) * (1 - conj a * t))`. -/
lemma unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (a : ℂ) {s t : ℂ}
    (hs : 1 - (starRingEnd ℂ) a * s ≠ 0) (ht : 1 - (starRingEnd ℂ) a * t ≠ 0) :
    (s - a) / (1 - (starRingEnd ℂ) a * s) - (t - a) / (1 - (starRingEnd ℂ) a * t) =
      (1 - (starRingEnd ℂ) a * a) * (s - t) /
        ((1 - (starRingEnd ℂ) a * s) * (1 - (starRingEnd ℂ) a * t)) := by
  rw [div_sub_div _ _ hs ht]
  ring

/-- On the closed disc of radius `R < 1`, the scalar Moebius factor
`z ↦ (z - a) / (1 - conj a * z)` with center of norm at most one is Lipschitz with constant
`(1 - R)⁻²`: its difference quotient has numerator `1 - ‖a‖ ^ 2 ≤ 1` and denominators of norm at
least `1 - R`. -/
lemma lipschitzOnWith_unitDiscMoebiusFormula_of_norm_le_one {a : ℂ} (ha : ‖a‖ ≤ 1) {R : ℝ}
    (hR : R < 1) :
    LipschitzOnWith ((1 - R) ^ 2)⁻¹.toNNReal
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z)) (closedBall (0 : ℂ) R) := by
  have hR' : 0 < 1 - R := by linarith
  have hden (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) : 1 - R ≤ ‖1 - (starRingEnd ℂ) a * u‖ := by
    have : ‖(starRingEnd ℂ) a * u‖ ≤ R := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg u) ha).trans (mem_closedBall_zero_iff.mp hu)
    have := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) a * u)
    rw [norm_one] at this
    linarith
  have hnum : ‖1 - (starRingEnd ℂ) a * a‖ ≤ 1 := by
    rw [norm_one_sub_conj_mul_self_of_norm_le_one ha]
    exact sub_le_self _ (by positivity)
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have hs0 := hden s hs
  have ht0 := hden t ht
  rw [dist_eq_norm, dist_eq_norm, unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula a
    (norm_pos_iff.mp (hR'.trans_le hs0)) (norm_pos_iff.mp (hR'.trans_le ht0)), norm_div,
    norm_mul, norm_mul, Real.coe_toNNReal _ (by positivity), sq]
  calc ‖1 - (starRingEnd ℂ) a * a‖ * ‖s - t‖ /
        (‖1 - (starRingEnd ℂ) a * s‖ * ‖1 - (starRingEnd ℂ) a * t‖)
      ≤ 1 * ‖s - t‖ / ((1 - R) * (1 - R)) := by gcongr
    _ = ((1 - R) * (1 - R))⁻¹ * ‖s - t‖ := by rw [one_mul, div_eq_inv_mul]

/-- If `g` is `α`-Hölder with constant `C` on `s` and bounded there by `R < 1`, then for `‖a‖ ≤ 1`
the map `x ↦ (g x - a) / (1 - conj a * g x)` is `α`-Hölder on `s`, with constant `(1 - R)⁻² C`:
the Moebius formula is Lipschitz with constant `(1 - R)⁻²` on the closed disc of radius `R`. -/
lemma holderOnWith_unitDiscMoebiusFormula_comp {X : Type*} [PseudoEMetricSpace X] {g : X → ℂ}
    {C α : NNReal} {s : Set X} {a : ℂ} {R : ℝ} (hg : HolderOnWith C α g s) (hR : R < 1)
    (ha : ‖a‖ ≤ 1) (hgR : ∀ x ∈ s, ‖g x‖ ≤ R) :
    HolderOnWith (((1 - R) ^ 2)⁻¹.toNNReal * C) α
      (fun x ↦ (g x - a) / (1 - (starRingEnd ℂ) a * g x)) s := by
  have h := (holderOnWith_one.mpr (lipschitzOnWith_unitDiscMoebiusFormula_of_norm_le_one ha
    hR)).comp hg fun x hx ↦ mem_closedBall_zero_iff.mpr (hgR x hx)
  rw [NNReal.coe_one, NNReal.rpow_one, one_mul] at h
  exact h

/-- The scalar formula of the unit-disc Moebius factor is holomorphic on the unit disc. -/
lemma differentiableOn_unitDiscMoebiusFormula (a : Complex.UnitDisc) :
    DifferentiableOn ℂ
      (fun z : ℂ => (z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z))
      (ball (0 : ℂ) 1) :=
  differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one a.norm_lt_one

/-- The scalar Moebius formula centred at `-a` inverts the one centred at `a` at every point `z`
where the denominators `1 - conj a * z` and `1 - conj a * a` do not vanish. -/
lemma unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula {a z : ℂ}
    (hden : 1 - (starRingEnd ℂ) a * z ≠ 0)
    (hnorm : 1 - (starRingEnd ℂ) a * a ≠ 0) :
    (((z - a) / (1 - (starRingEnd ℂ) a * z) + a) /
        (1 + (starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z)))) = z := by
  have hden₂_eq :
      1 + (starRingEnd ℂ) a * ((z - a) / (1 - (starRingEnd ℂ) a * z)) =
        (1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) := by
    field_simp [hden]
    ring
  have hden_comm : 1 - z * (starRingEnd ℂ) a ≠ 0 := by
    simpa [mul_comm] using hden
  have hnorm_comm : 1 - a * (starRingEnd ℂ) a ≠ 0 := by
    simpa [mul_comm] using hnorm
  rw [hden₂_eq]
  field_simp [hden_comm, hnorm_comm]
  ring_nf

/-- For the scalar Moebius formula `φ(x) = (x - c) / (1 - conj c * x)`, the defect
`1 - φ(x) * conj (φ(y))` equals `(1 - c * conj c) * (1 - x * conj y)` divided by
`(1 - conj c * x) * conj (1 - conj c * y)`, where these denominators do not vanish. -/
lemma one_sub_unitDiscMoebiusFormula_mul_conj_unitDiscMoebiusFormula {c x y : ℂ}
    (hx : 1 - (starRingEnd ℂ) c * x ≠ 0) (hy : 1 - (starRingEnd ℂ) c * y ≠ 0) :
    1 - (x - c) / (1 - (starRingEnd ℂ) c * x) *
        (starRingEnd ℂ) ((y - c) / (1 - (starRingEnd ℂ) c * y)) =
      (1 - c * (starRingEnd ℂ) c) * (1 - x * (starRingEnd ℂ) y) /
        ((1 - (starRingEnd ℂ) c * x) * (starRingEnd ℂ) (1 - (starRingEnd ℂ) c * y)) := by
  have hy' : (starRingEnd ℂ) (1 - (starRingEnd ℂ) c * y) ≠ 0 := (map_ne_zero _).mpr hy
  simp only [map_div₀, map_sub, map_mul, map_one, Complex.conj_conj] at hy' ⊢
  have hx' : 1 - x * (starRingEnd ℂ) c ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

private lemma unitDiscMoebius_neg_apply_unitDiscMoebius_apply (a z : Complex.UnitDisc) :
    unitDiscMoebius (-a) (unitDiscMoebius a z) = z := by
  ext
  have hden₁ :
      1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc z a
  have hnorm :
      1 - (starRingEnd ℂ) (a : ℂ) * (a : ℂ) ≠ 0 :=
    one_sub_conj_mul_ne_zero_unitDisc a a
  simp only [coe_unitDiscMoebius, Complex.UnitDisc.coe_neg, map_neg]
  simpa [sub_neg_eq_add] using
    unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula hden₁ hnorm

/-- The inverse of the unit-disc Moebius factor centered at `a` is the factor centered at `-a`. -/
@[simp]
lemma unitDiscMoebius_neg_comp_unitDiscMoebius (a : Complex.UnitDisc) :
    unitDiscMoebius (-a) ∘ unitDiscMoebius a = id := by
  funext z
  exact unitDiscMoebius_neg_apply_unitDiscMoebius_apply a z

/-- The unit-disc Moebius factors centered at `a` and `-a` compose in the other order too. -/
@[simp]
lemma unitDiscMoebius_comp_unitDiscMoebius_neg (a : Complex.UnitDisc) :
    unitDiscMoebius a ∘ unitDiscMoebius (-a) = id := by
  simpa using unitDiscMoebius_neg_comp_unitDiscMoebius (-a)

/-- The scalar unit-disc Moebius formula centered at `-a` is a left inverse for the scalar
formula centered at `a` on the open unit disc. -/
lemma leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn
      (fun z : ℂ => (z - (-a)) / (1 - (starRingEnd ℂ) (-a) * z))
      (fun z : ℂ => (z - a) / (1 - (starRingEnd ℂ) a * z))
      (ball (0 : ℂ) 1) := by
  intro z hz
  have hz_norm : ‖z‖ < 1 := by
    simpa [mem_ball_zero_iff] using hz
  have h := congrArg (fun u : Complex.UnitDisc => (u : ℂ))
    (congr_fun (unitDiscMoebius_neg_comp_unitDiscMoebius (Complex.UnitDisc.mk a ha))
      (Complex.UnitDisc.mk z hz_norm))
  simpa [coe_unitDiscMoebius, Complex.UnitDisc.coe_neg, Complex.UnitDisc.coe_mk, map_neg,
    neg_mul, sub_neg_eq_add] using h

/-- For `z` in the unit disc, precomposition with the disc automorphism
`w ↦ (w + z) / (1 + conj z * w)` preserves holomorphy on the disc. -/
theorem _root_.DifferentiableOn.comp_unitDiscMoebiusFormula {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {z : ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun w : ℂ => f ((w + z) / (1 + conj z * w))) (Metric.ball 0 1) := by
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hna : ‖-z‖ < 1 := by simpa using hz_norm
  let M : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) := by
    simpa [M, map_neg] using differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_maps : MapsTo M (Metric.ball 0 1) (Metric.ball 0 1) := by
    simpa [M, map_neg] using mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  simpa [M, Function.comp_def] using hf.comp hM_diff hM_maps

/-- For `z` in the unit disc, precomposition with the disc automorphism
`w ↦ (w + z) / (1 + conj z * w)` preserves injectivity on the disc. -/
theorem _root_.Set.InjOn.comp_unitDiscMoebiusFormula {α : Type*} {f : ℂ → α} {z : ℂ}
    (hinj : Set.InjOn f (Metric.ball 0 1)) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Set.InjOn (fun w : ℂ => f ((w + z) / (1 + conj z * w))) (Metric.ball 0 1) := by
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hna : ‖-z‖ < 1 := by simpa using hz_norm
  let M : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have hM_maps : MapsTo M (Metric.ball 0 1) (Metric.ball 0 1) := by
    simpa [M, map_neg] using mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna
  have hM_inj : Set.InjOn M (Metric.ball 0 1) := by
    simpa [M, map_neg] using
      (leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) hna).injOn
  simpa [M, Function.comp_def] using hinj.comp hM_inj hM_maps

/-- The standard Moebius self-equivalence of the unit disc sending `a` to `0`. -/
noncomputable def unitDiscMoebiusEquiv (a : Complex.UnitDisc) :
    Complex.UnitDisc ≃ Complex.UnitDisc where
  toFun := unitDiscMoebius a
  invFun := unitDiscMoebius (-a)
  left_inv z := by
    exact congr_fun (unitDiscMoebius_neg_comp_unitDiscMoebius a) z
  right_inv z := by
    exact congr_fun (unitDiscMoebius_comp_unitDiscMoebius_neg a) z

/-- The equivalence applies by the unit-disc Moebius formula. -/
@[simp]
lemma unitDiscMoebiusEquiv_apply (a z : Complex.UnitDisc) :
    unitDiscMoebiusEquiv a z = unitDiscMoebius a z :=
  by simp [unitDiscMoebiusEquiv]

/-- The inverse equivalence is the Moebius equivalence centered at `-a`. -/
@[simp]
lemma unitDiscMoebiusEquiv_symm (a : Complex.UnitDisc) :
    (unitDiscMoebiusEquiv a).symm = unitDiscMoebiusEquiv (-a) :=
  Equiv.ext fun _ => rfl

/-- The unit-disc Moebius factor is continuous as a map of the bundled open disc. -/
lemma continuous_unitDiscMoebius (a : Complex.UnitDisc) :
    Continuous (unitDiscMoebius a) := by
  rw [Complex.UnitDisc.isEmbedding_coe.continuous_iff]
  simpa only [Function.comp_def, coe_unitDiscMoebius] using
    (differentiableOn_unitDiscMoebiusFormula a).continuousOn.comp_continuous
      Complex.UnitDisc.continuous_coe
      (fun z => by simpa [mem_ball_zero_iff] using Complex.UnitDisc.norm_lt_one z)

/-- The standard Moebius self-map of the unit disc, bundled as a homeomorphism. -/
noncomputable def unitDiscMoebiusHomeomorph (a : Complex.UnitDisc) :
    Complex.UnitDisc ≃ₜ Complex.UnitDisc where
  toEquiv := unitDiscMoebiusEquiv a
  continuous_toFun := by
    exact (continuous_unitDiscMoebius a).congr fun z => by
      calc
        unitDiscMoebius a z = unitDiscMoebiusEquiv a z :=
          (unitDiscMoebiusEquiv_apply a z).symm
        _ = (unitDiscMoebiusEquiv a).toFun z := rfl
  continuous_invFun := by
    exact (continuous_unitDiscMoebius (-a)).congr fun z => by
      calc
        unitDiscMoebius (-a) z = unitDiscMoebiusEquiv (-a) z :=
          (unitDiscMoebiusEquiv_apply (-a) z).symm
        _ = (unitDiscMoebiusEquiv a).symm z := by
          rw [unitDiscMoebiusEquiv_symm]
        _ = (unitDiscMoebiusEquiv a).invFun z := rfl

/-- The Moebius homeomorphism applies by the existing Moebius factor. -/
@[simp]
lemma unitDiscMoebiusHomeomorph_apply (a z : Complex.UnitDisc) :
    unitDiscMoebiusHomeomorph a z = unitDiscMoebius a z :=
  unitDiscMoebiusEquiv_apply a z

/-- The underlying equivalence of the Moebius homeomorphism is the existing equivalence. -/
@[simp]
lemma unitDiscMoebiusHomeomorph_toEquiv (a : Complex.UnitDisc) :
    (unitDiscMoebiusHomeomorph a).toEquiv = unitDiscMoebiusEquiv a :=
  by
    ext z
    calc
      ((unitDiscMoebiusHomeomorph a).toEquiv z : ℂ)
          = (unitDiscMoebiusHomeomorph a z : ℂ) := rfl
      _ = (unitDiscMoebiusEquiv a z : ℂ) := by
        rw [unitDiscMoebiusHomeomorph_apply, unitDiscMoebiusEquiv_apply]

/-- The inverse Moebius homeomorphism is the Moebius homeomorphism centered at `-a`. -/
@[simp]
lemma unitDiscMoebiusHomeomorph_symm (a : Complex.UnitDisc) :
    (unitDiscMoebiusHomeomorph a).symm = unitDiscMoebiusHomeomorph (-a) := by
  ext z
  calc
    ((unitDiscMoebiusHomeomorph a).symm z : ℂ)
        = ((unitDiscMoebiusEquiv a).symm z : ℂ) := rfl
    _ = (unitDiscMoebiusHomeomorph (-a) z : ℂ) := by
      rw [unitDiscMoebiusEquiv_symm, unitDiscMoebiusEquiv_apply,
        unitDiscMoebiusHomeomorph_apply]

/-- The scalar formula for the Moebius homeomorphism. -/
@[norm_cast]
lemma coe_unitDiscMoebiusHomeomorph_apply (a z : Complex.UnitDisc) :
    (unitDiscMoebiusHomeomorph a z : ℂ) =
      ((z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (z : ℂ)) :=
  by
    rw [unitDiscMoebiusHomeomorph_apply]
    exact coe_unitDiscMoebius a z

/-- Reassociate the unit-disc Moebius formula `w ↦ (w + z) / (1 + conj z * w)` centred at `-z`
with the fractional-linear normal form `(1 * w + z) / (conj z * w + 1)`. -/
private lemma unitDiscMoebiusFormula_comp_eq (f : ℂ → ℂ) (z : ℂ) :
    (fun w : ℂ => f ((w + z) / (1 + conj z * w))) =
      fun w : ℂ => f ((1 * w + z) / (conj z * w + 1)) := by
  funext w
  simp only [one_mul, add_comm (conj z * w)]

/-- The derivative at `0` of `w ↦ f ((w + z) / (1 + conj z * w))` is
`deriv f z * (1 - z * conj z)`. -/
theorem _root_.DifferentiableAt.deriv_comp_unitDiscMoebiusFormula_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    deriv (fun w : ℂ => f ((w + z) / (1 + conj z * w))) 0 =
      deriv f z * (1 - z * conj z) := by
  rw [unitDiscMoebiusFormula_comp_eq]
  have h0 : (1 * (0 : ℂ) + z) / (conj z * 0 + 1) = z := by simp
  have h := deriv_comp_mul_add_div_mul_add (f := f) (k := (1 : ℂ)) (l := z) (m := conj z)
    (n := 1) (z := 0) (by norm_num) (by simpa [h0] using hf)
  simpa [h0] using h

/-- **Second derivative through the disc automorphism.** If `f` is differentiable near `z`, then
the second derivative at `0` of
`w ↦ f ((w + z) / (1 + conj z * w))` is
`deriv (deriv f) z * (1 - z * conj z) ^ 2 + deriv f z * (-2 * conj z * (1 - z * conj z))`. -/
theorem _root_.Filter.Eventually.iteratedDeriv_two_comp_unitDiscMoebiusFormula_zero {f : ℂ → ℂ}
    {z : ℂ} (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    iteratedDeriv 2 (fun w : ℂ => f ((w + z) / (1 + conj z * w))) 0 =
      deriv (deriv f) z * (1 - z * conj z) ^ 2 +
        deriv f z * (-2 * conj z * (1 - z * conj z)) := by
  have hf' : DifferentiableAt ℂ (deriv f) z :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr hf).deriv.differentiableAt
  have h0 : (1 * (0 : ℂ) + z) / (conj z * 0 + 1) = z := by simp
  have hev : ∀ᶠ w in 𝓝 ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)), DifferentiableAt ℂ f w := by
    rw [h0]
    exact hf
  have hf_deriv_at : DifferentiableAt ℂ (deriv f) ((1 * (0 : ℂ) + z) / (conj z * 0 + 1)) := by
    rw [h0]
    exact hf'
  have hder := hasDerivAt_deriv_comp_mul_add_div_mul_add (f := f) (k := (1 : ℂ)) (l := z)
    (m := conj z) (n := 1) (z := 0) (by norm_num) hev hf_deriv_at
  rw [← unitDiscMoebiusFormula_comp_eq] at hder
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder.deriv]
  simp

end TauCeti
