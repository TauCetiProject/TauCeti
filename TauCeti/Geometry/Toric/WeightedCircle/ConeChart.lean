/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.WeightedCircle.Slice
import TauCeti.Analysis.Complex.RootsOfUnity.Quotient

/-!
# Cone charts of the weighted ellipsoid quotient

Let `a, b` be coprime positive integers and `ε : ℝ`. The circle acts on `ℂ²` by the weighted
rotations `u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)` (`TauCeti.Toric.weightedRotation`) and preserves
the ellipsoid `E : a |z₁|² + b |z₂|² = 2 ε` (`TauCeti.Toric.weightedEllipsoid`). The orbit space
`E / S¹` has two slice charts (`TauCeti.Toric.weightedSliceChartFst`,
`TauCeti.Toric.weightedSliceChartSnd`): over `z₁ ≠ 0` the disc `b |w|² < 2 ε`, whose point `w` goes
to the orbit of `(√((2 ε - b |w|²) / a), w)`, and over `z₂ ≠ 0` the disc `a |u|² < 2 ε`. Two points
of the first disc go to the same orbit exactly when they differ by the residual action
`w ↦ exp(-2π i b k / a) w` of `ℤ / a`.

For coprime weights, `k ↦ b k` is a bijection of `ℤ / a`, so the residual group acts through all
the `a`-th roots of unity, exactly as in the standard cone of angle `2π / a`: two points `w, w'`
of the disc go to the same orbit exactly when `w ^ a = w' ^ a`
(`TauCeti.Toric.weightedSliceChartFst_eq_iff_pow_eq`). The quotient of a disc by the `a`-th roots
of unity is again a disc, with coordinate `w ↦ w ^ a`. So the open set of orbits with `z₁ ≠ 0` is
homeomorphic to the disc of radius `√(2 ε / b) ^ a`, by the **cone chart**
(`TauCeti.Toric.weightedConeChartFst`)

`[z₁, z₂] ↦ z₂ ^ a (conj z₁ / |z₁|) ^ b`

(`TauCeti.Toric.coe_weightedConeChartFst_mk`). The expression on the right is invariant under the
weighted rotations, and on the slice point over `w`, whose first coordinate is real and positive,
it is `w ^ a`: the slice chart followed by the cone chart is the power map `w ↦ w ^ a`
(`TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`), the quotient map of the standard
cone of angle `2π / a`. Its inverse sends `t` to the orbit of the slice point over any `a`-th root
of `t` (`TauCeti.Toric.weightedConeChartFst_symm_apply`). Over `z₂ ≠ 0` the cone chart
`[z₁, z₂] ↦ z₁ ^ b (conj z₂ / |z₂|) ^ a` (`TauCeti.Toric.weightedConeChartSnd`) identifies the open
set of orbits with `z₂ ≠ 0` with the disc of radius `√(2 ε / a) ^ b`, the cone of angle `2π / b`.

For `ε > 0` no point of `E` has both coordinates zero, so the two cone charts cover `E / S¹`. The
centres of the two discs are the orbits of the axes `z₂ = 0` and `z₁ = 0`, whose stabilizers are
the cyclic groups of orders `a` and `b`
(`TauCeti.Toric.natCard_stabilizer_weightedEllipsoid_of_snd_eq_zero`,
`TauCeti.Toric.natCard_stabilizer_weightedEllipsoid_of_fst_eq_zero`), matching the cone angles
`2π / a` and `2π / b`. On the overlap, where both
coordinates are nonzero, the two coordinates `t₁ = z₂ ^ a (conj z₁ / |z₁|) ^ b` and
`t₂ = z₁ ^ b (conj z₂ / |z₂|) ^ a` have conjugate phases, `t₁ t₂ = |t₁| |t₂|`, and their norms
`|t₁| = |z₂| ^ a`, `|t₂| = |z₁| ^ b` are tied by the equation of the ellipsoid
(`TauCeti.Toric.weightedConeChartFst_mul_weightedConeChartSnd`,
`TauCeti.Toric.norm_weightedConeChartFst`, `TauCeti.Toric.norm_weightedConeChartSnd`).

## Main definitions

* `TauCeti.Toric.weightedConeChartFst`: the open set of orbits with `z₁ ≠ 0` is homeomorphic to
  the disc of radius `√(2 ε / b) ^ a`.
* `TauCeti.Toric.weightedConeChartSnd`: the open set of orbits with `z₂ ≠ 0` is homeomorphic to
  the disc of radius `√(2 ε / a) ^ b`.

## Main results

* `TauCeti.Toric.weightedSliceChartFst_eq_iff_pow_eq`,
  `TauCeti.Toric.weightedSliceChartSnd_eq_iff_pow_eq`: for coprime weights, the residual actions
  have the orbits of the standard rotation actions of the `a`-th and `b`-th roots of unity.
* `TauCeti.Toric.coe_weightedConeChartFst_mk`, `TauCeti.Toric.coe_weightedConeChartSnd_mk`: the
  cone charts in the coordinates of `ℂ²`.
* `TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`,
  `TauCeti.Toric.coe_weightedConeChartSnd_weightedSliceChartSnd`: each slice chart followed by its
  cone chart is the power map of the standard cone.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. **349** (1997), 4201–4230, Section 1 (weighted projective
  spaces as symplectic orbifold quotients).
* W. Thurston, *The Geometry and Topology of Three-Manifolds*, Chapter 13 (orbifolds and cone
  points).
-/

public section

noncomputable section

open Set Topology ComplexConjugate

namespace TauCeti.Toric

variable {a b : ℕ} {ε : ℝ}

/-! ### The orbits of the residual actions -/

/-- For `b > 0`, the disc `b |w|² < 2 ε` of the slice over `z₁ ≠ 0` is the disc of radius
`√(2 ε / b)`. -/
private theorem norm_lt_sqrt_iff (hb : 0 < b) {w : ℂ} :
    ‖w‖ < √(2 * ε / b) ↔ b * ‖w‖ ^ 2 < 2 * ε := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Real.lt_sqrt (norm_nonneg w), lt_div_iff₀ hb', mul_comm]

/-- The expression `z₂ ^ a (conj z₁ / |z₁|) ^ b` is invariant under the weighted rotations. -/
private theorem coneCoord_weightedRotation (u : Circle) (z : ℂ × ℂ) :
    (weightedRotation a b u z).2 ^ a *
        (conj (weightedRotation a b u z).1 / ‖(weightedRotation a b u z).1‖) ^ b =
      z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b := by
  have hu : (u : ℂ) * conj (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  simp only [weightedRotation_fst, weightedRotation_snd, map_mul, map_pow, norm_mul, norm_pow,
    Circle.norm_coe, one_pow, one_mul]
  calc ((u : ℂ) ^ b * z.2) ^ a * (conj (u : ℂ) ^ a * conj z.1 / ‖z.1‖) ^ b
      = ((u : ℂ) * conj (u : ℂ)) ^ (a * b) * (z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b) := by ring
    _ = z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b := by rw [hu, one_pow, one_mul]

/-- On the slice point over `w`, whose first coordinate is real and positive, the expression
`z₂ ^ a (conj z₁ / |z₁|) ^ b` is `w ^ a`. -/
private theorem coneCoord_weightedSliceFst (ha : 0 < a) {w : ℂ} (hw : b * ‖w‖ ^ 2 < 2 * ε) :
    (weightedSliceFst a b ε w).2 ^ a *
        (conj (weightedSliceFst a b ε w).1 / ‖(weightedSliceFst a b ε w).1‖) ^ b = w ^ a := by
  have hne := weightedSliceFst_fst_ne_zero ha hw
  rw [weightedSliceFst_fst] at hne ⊢
  rw [Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_self hne, one_pow, mul_one, weightedSliceFst_snd]

/-- **The residual action over `z₁ ≠ 0` has the orbits of the standard cone.** For coprime weights,
two points `w, w'` of the disc `b |w|² < 2 ε` go to the same orbit under the slice chart over
`z₁ ≠ 0` exactly when `w ^ a = w' ^ a`, that is, when they differ by an `a`-th root of unity. -/
theorem weightedSliceChartFst_eq_iff_pow_eq [NeZero a] (hab : a.Coprime b)
    {w w' : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}} :
    weightedSliceChartFst a b ε w = weightedSliceChartFst a b ε w' ↔
      (w : ℂ) ^ a = (w' : ℂ) ^ a := by
  have ha := NeZero.pos a
  rw [weightedSliceChartFst_eq_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    have h := congrArg (fun z : ℂ × ℂ ↦ z.2 ^ a * (conj z.1 / ‖z.1‖) ^ b) hu
    simp only [coneCoord_weightedRotation] at h
    rwa [coneCoord_weightedSliceFst ha w.property, coneCoord_weightedSliceFst ha w'.property] at h
  · intro h
    rcases eq_or_ne (w : ℂ) 0 with hw | hw
    · have hw' : (w' : ℂ) = 0 := by
        rwa [hw, zero_pow ha.ne', eq_comm, pow_eq_zero_iff ha.ne'] at h
      exact ⟨1, by rw [weightedRotation_one, hw, hw']⟩
    -- The quotient `ξ = w' / w` is an `a`-th root of unity. By Bézout, `x a + y b = 1`, and the
    -- circle element `ξ ^ y` is an `a`-th root of unity whose `b`-th power is `ξ`.
    have hn : ‖(w' : ℂ)‖ = ‖(w : ℂ)‖ := by
      have := congrArg norm h
      rw [norm_pow, norm_pow] at this
      exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) ha.ne').1 this).symm
    set ξ : Circle := ⟨(w' : ℂ) / w, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, hn, div_self (norm_ne_zero_iff.2 hw)])⟩
    have hξ : (ξ : ℂ) = (w' : ℂ) / w := (rfl)
    have hξa : ξ ^ a = 1 := by
      rw [← Circle.coe_eq_one, Circle.coe_pow, hξ, div_pow, ← h, div_self (pow_ne_zero _ hw)]
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hab
    refine ⟨ξ ^ y, ?_⟩
    have hua : (ξ ^ y) ^ a = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hξa, one_zpow]
    have hub : (ξ ^ y) ^ b = ξ := by
      rw [← zpow_natCast, ← zpow_mul, show y * (b : ℤ) = 1 - a * x by linarith, zpow_sub,
        zpow_one, zpow_mul, zpow_natCast, hξa, one_zpow, inv_one, mul_one]
    rw [weightedRotation_weightedSliceFst hua, ← Circle.coe_pow, hub, hξ,
      div_mul_cancel₀ _ hw]

/-- **The residual action over `z₂ ≠ 0` has the orbits of the standard cone.** For coprime weights,
two points `u, u'` of the disc `a |u|² < 2 ε` go to the same orbit under the slice chart over
`z₂ ≠ 0` exactly when `u ^ b = u' ^ b`. -/
theorem weightedSliceChartSnd_eq_iff_pow_eq [NeZero b] (hab : a.Coprime b)
    {u u' : {u : ℂ // a * ‖u‖ ^ 2 < 2 * ε}} :
    weightedSliceChartSnd a b ε u = weightedSliceChartSnd a b ε u' ↔
      (u : ℂ) ^ b = (u' : ℂ) ^ b := by
  rw [weightedSliceChartSnd_eq_swapOrbitHomeomorph, weightedSliceChartSnd_eq_swapOrbitHomeomorph,
    (swapOrbitHomeomorph a b ε).injective.eq_iff]
  exact weightedSliceChartFst_eq_iff_pow_eq hab.symm

/-! ### The cone chart over `z₁ ≠ 0` -/

/-- The slice chart over `z₁ ≠ 0`, with codomain the open set of orbits with `z₁ ≠ 0`. -/
private def sliceChartFstCod [NeZero a] :
    C({w : ℂ // b * ‖w‖ ^ 2 < 2 * ε},
      (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
        Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)))) where
  toFun w := ⟨weightedSliceChartFst a b ε w,
    range_weightedSliceChartFst (a := a) (b := b) (ε := ε) ▸ mem_range_self w⟩
  continuous_toFun := continuous_weightedSliceChartFst.subtype_mk _

private theorem coe_sliceChartFstCod [NeZero a] (w : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}) :
    (sliceChartFstCod (a := a) w : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartFst a b ε w :=
  (rfl)

private theorem isQuotientMap_sliceChartFstCod [NeZero a] :
    IsQuotientMap (sliceChartFstCod (a := a) (b := b) (ε := ε)) := by
  refine IsOpenMap.isQuotientMap ?_ (map_continuous _) ?_
  · exact isOpenMap_weightedSliceChartFst.codRestrict _
  · rintro ⟨q, hq⟩
    rw [← range_weightedSliceChartFst] at hq
    obtain ⟨w, rfl⟩ := hq
    exact ⟨w, rfl⟩

/-- The power map `w ↦ w ^ a` sends the disc `b |w|² < 2 ε` into the disc of radius
`√(2 ε / b) ^ a`. -/
private theorem pow_mem_ball [NeZero a] [NeZero b] (w : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}) :
    (w : ℂ) ^ a ∈ Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a) := by
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_pow_left₀ ((norm_lt_sqrt_iff (NeZero.pos b)).2 w.property) (norm_nonneg _)
    (NeZero.ne a)

/-- The power map `w ↦ w ^ a` from the disc `b |w|² < 2 ε` onto the disc of radius
`√(2 ε / b) ^ a`. -/
private def slicePowFst [NeZero a] [NeZero b] :
    C({w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}, Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a)) :=
  ⟨fun w ↦ ⟨(w : ℂ) ^ a, pow_mem_ball w⟩, (continuous_subtypeVal.pow a).subtype_mk _⟩

private theorem coe_slicePowFst [NeZero a] [NeZero b] (w : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}) :
    (slicePowFst (a := a) w : ℂ) = (w : ℂ) ^ a :=
  (rfl)

private theorem isQuotientMap_slicePowFst [NeZero a] [NeZero b] :
    IsQuotientMap (slicePowFst (a := a) (b := b) (ε := ε)) := by
  have hD : IsOpen {w : ℂ | b * ‖w‖ ^ 2 < 2 * ε} :=
    isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  refine IsOpenMap.isQuotientMap ?_ (map_continuous _) ?_
  · exact ((Complex.isOpenQuotientMap_pow a).isOpenMap.comp hD.isOpenMap_subtypeVal).codRestrict _
  · rintro ⟨t, ht⟩
    rw [← image_pow_ball (Real.sqrt_nonneg _)] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    exact ⟨⟨w, (norm_lt_sqrt_iff (NeZero.pos b)).1 (mem_ball_zero_iff.1 hw)⟩, rfl⟩

variable (a b ε) in
/-- **The cone chart over `z₁ ≠ 0`** of the orbit space of the weighted ellipsoid
`E : a |z₁|² + b |z₂|² = 2 ε`, for coprime weights: the open set of orbits with `z₁ ≠ 0` is
homeomorphic to the disc of radius `√(2 ε / b) ^ a`, by `[z₁, z₂] ↦ z₂ ^ a (conj z₁ / |z₁|) ^ b`
(`TauCeti.Toric.coe_weightedConeChartFst_mk`). The slice chart over `z₁ ≠ 0` followed by it is the
power map `w ↦ w ^ a` (`TauCeti.Toric.coe_weightedConeChartFst_weightedSliceChartFst`), the quotient
map of the standard cone of angle `2π / a`. -/
def weightedConeChartFst [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
      Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) ≃ₜ
      Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a) :=
  ((isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm.trans
    (Homeomorph.Quotient.congrRight (r := Setoid.ker (sliceChartFstCod (a := a) (b := b) (ε := ε)))
      (r' := Setoid.ker (slicePowFst (a := a) (b := b) (ε := ε))) fun w w' ↦ by
      rw [Setoid.ker_def, Setoid.ker_def, ← Subtype.coe_inj, ← Subtype.coe_inj,
        coe_sliceChartFstCod, coe_sliceChartFstCod, coe_slicePowFst, coe_slicePowFst]
      exact weightedSliceChartFst_eq_iff_pow_eq hab)).trans
    (isQuotientMap_slicePowFst (a := a) (b := b) (ε := ε)).homeomorph

/-- **The slice chart followed by the cone chart is the power map.** The cone chart over `z₁ ≠ 0`
sends the orbit of the slice point over `w` to `w ^ a`. -/
@[simp]
theorem coe_weightedConeChartFst_weightedSliceChartFst [NeZero a] [NeZero b] (hab : a.Coprime b)
    (w : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε})
    (hw : weightedSliceChartFst a b ε w ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0}) :
    (weightedConeChartFst a b ε hab ⟨weightedSliceChartFst a b ε w, hw⟩ : ℂ) = (w : ℂ) ^ a := by
  have h : (isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm
      (⟨weightedSliceChartFst a b ε w, hw⟩ :
        (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :
          Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)))) =
      Quotient.mk _ w :=
    (isQuotientMap_sliceChartFstCod (a := a) (b := b) (ε := ε)).homeomorph.symm_apply_eq.2
      (Subtype.ext (by rw [IsQuotientMap.homeomorph_apply, Setoid.kerLift_mk,
        coe_sliceChartFstCod]))
  rw [weightedConeChartFst, Homeomorph.trans_apply, Homeomorph.trans_apply, h,
    Homeomorph.Quotient.congrRight_mk, IsQuotientMap.homeomorph_apply, Setoid.kerLift_mk,
    coe_slicePowFst]

/-- **The cone chart over `z₁ ≠ 0` in coordinates.** For a point `z` of the ellipsoid with
`z₁ ≠ 0`, the cone chart sends its orbit to `z₂ ^ a (conj z₁ / |z₁|) ^ b`. -/
theorem coe_weightedConeChartFst_mk [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).1 ≠ 0) :
    (weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ) =
      (z : ℂ × ℂ).2 ^ a * (conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b := by
  have ha := NeZero.pos a
  obtain ⟨u, hu⟩ := exists_weightedRotation_eq_weightedSliceFst (ε := ε) ha z.property
  have hw : b * ‖(u : ℂ) ^ b * (z : ℂ × ℂ).2‖ ^ 2 < 2 * ε := by
    simpa [norm_pow] using (fst_ne_zero_iff_of_mem_weightedEllipsoid ha z.property).1 hz
  have hq : Quotient.mk _ z = weightedSliceChartFst a b ε ⟨_, hw⟩ := by
    rw [weightedSliceChartFst_apply, Quotient.eq, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    refine ⟨u⁻¹, Subtype.ext ?_⟩
    simp only [coe_smul_weightedEllipsoid]
    rw [← hu, ← weightedRotation_mul, inv_mul_cancel, weightedRotation_one]
  have h := coe_weightedConeChartFst_weightedSliceChartFst hab ⟨_, hw⟩ (hq ▸ mem_image_of_mem _ hz)
  simp only [← hq] at h
  rw [h, ← coneCoord_weightedRotation u, hu, coneCoord_weightedSliceFst ha hw]

/-- **The inverse of the cone chart over `z₁ ≠ 0`** sends `t` to the orbit of the slice point over
any `a`-th root `w` of `t`. -/
theorem weightedConeChartFst_symm_apply [NeZero a] [NeZero b] (hab : a.Coprime b)
    {t : Metric.ball (0 : ℂ) (√(2 * ε / b) ^ a)} {w : {w : ℂ // b * ‖w‖ ^ 2 < 2 * ε}}
    (hw : (w : ℂ) ^ a = t) :
    ((weightedConeChartFst a b ε hab).symm t :
        MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartFst a b ε w := by
  have hw' : weightedSliceChartFst a b ε w ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).1 ≠ 0} :=
    range_weightedSliceChartFst (a := a) (b := b) (ε := ε) ▸ mem_range_self w
  have h : (weightedConeChartFst a b ε hab).symm t = ⟨weightedSliceChartFst a b ε w, hw'⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (by rw [coe_weightedConeChartFst_weightedSliceChartFst, hw])
  rw [h]

/-! ### The cone chart over `z₂ ≠ 0` -/

/-- The exchange of coordinates carries the orbits with `z₁ ≠ 0` for the weights `(b, a)` onto the
orbits with `z₂ ≠ 0` for the weights `(a, b)`. -/
private theorem swapOrbitHomeomorph_mem_image_snd_ne_zero_iff [NeZero b]
    (q : MulAction.orbitRel.Quotient Circle (weightedEllipsoid b a ε)) :
    swapOrbitHomeomorph a b ε q ∈
        Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} ↔
      q ∈ Quotient.mk _ '' {z : weightedEllipsoid b a ε | (z : ℂ × ℂ).1 ≠ 0} := by
  rw [← range_weightedSliceChartSnd, ← range_weightedSliceChartFst,
    show weightedSliceChartSnd a b ε = swapOrbitHomeomorph a b ε ∘ weightedSliceChartFst b a ε from
      funext weightedSliceChartSnd_eq_swapOrbitHomeomorph,
    range_comp, (swapOrbitHomeomorph a b ε).injective.mem_set_image]

variable (a b ε) in
/-- **The cone chart over `z₂ ≠ 0`** of the orbit space of the weighted ellipsoid
`E : a |z₁|² + b |z₂|² = 2 ε`, for coprime weights: the open set of orbits with `z₂ ≠ 0` is
homeomorphic to the disc of radius `√(2 ε / a) ^ b`, by `[z₁, z₂] ↦ z₁ ^ b (conj z₂ / |z₂|) ^ a`
(`TauCeti.Toric.coe_weightedConeChartSnd_mk`). It is the cone chart over `z₁ ≠ 0` for the exchanged
weights, read through the exchange of coordinates. -/
def weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} :
      Set (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε))) ≃ₜ
      Metric.ball (0 : ℂ) (√(2 * ε / a) ^ b) :=
  ((swapOrbitHomeomorph a b ε).symm.subtype fun q ↦ by
      rw [← swapOrbitHomeomorph_mem_image_snd_ne_zero_iff, Homeomorph.apply_symm_apply]).trans
    (weightedConeChartFst b a ε hab.symm)

/-- **The cone chart over `z₂ ≠ 0` in coordinates.** For a point `z` of the ellipsoid with
`z₂ ≠ 0`, the cone chart sends its orbit to `z₁ ^ b (conj z₂ / |z₂|) ^ a`. -/
theorem coe_weightedConeChartSnd_mk [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).2 ≠ 0) :
    (weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ) =
      (z : ℂ × ℂ).1 ^ b * (conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a := by
  set z' : weightedEllipsoid b a ε := ⟨(z : ℂ × ℂ).swap, swap_mem_weightedEllipsoid.2 z.property⟩
  have h : (swapOrbitHomeomorph a b ε).symm (Quotient.mk _ z) = Quotient.mk _ z' := by
    rw [Homeomorph.symm_apply_eq, swapOrbitHomeomorph_mk]
    rfl
  have h' := coe_weightedConeChartFst_mk (ε := ε) hab.symm (z := z') hz
  simp only [← h] at h'
  exact h'

/-- **The slice chart followed by the cone chart is the power map.** The cone chart over `z₂ ≠ 0`
sends the orbit of the slice point over `u` to `u ^ b`. -/
@[simp]
theorem coe_weightedConeChartSnd_weightedSliceChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    (u : {u : ℂ // a * ‖u‖ ^ 2 < 2 * ε})
    (hu : weightedSliceChartSnd a b ε u ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0}) :
    (weightedConeChartSnd a b ε hab ⟨weightedSliceChartSnd a b ε u, hu⟩ : ℂ) = (u : ℂ) ^ b := by
  have hne : (weightedSliceSnd a b ε u).2 ≠ 0 := by
    rw [weightedSliceSnd_eq_swap, Prod.snd_swap]
    exact weightedSliceFst_fst_ne_zero (NeZero.pos b) u.property
  have h := coe_weightedConeChartSnd_mk (ε := ε) hab
    (z := ⟨weightedSliceSnd a b ε u, weightedSliceSnd_mem_weightedEllipsoid (NeZero.pos b)
      u.property.le⟩) hne
  simp only [← weightedSliceChartSnd_apply] at h
  rw [h]
  have := coneCoord_weightedSliceFst (a := b) (b := a) (NeZero.pos b) u.property
  rwa [weightedSliceSnd_eq_swap]

/-- **The inverse of the cone chart over `z₂ ≠ 0`** sends `t` to the orbit of the slice point over
any `b`-th root `u` of `t`. -/
theorem weightedConeChartSnd_symm_apply [NeZero a] [NeZero b] (hab : a.Coprime b)
    {t : Metric.ball (0 : ℂ) (√(2 * ε / a) ^ b)} {u : {u : ℂ // a * ‖u‖ ^ 2 < 2 * ε}}
    (hu : (u : ℂ) ^ b = t) :
    ((weightedConeChartSnd a b ε hab).symm t :
        MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) =
      weightedSliceChartSnd a b ε u := by
  have hu' : weightedSliceChartSnd a b ε u ∈
      Quotient.mk _ '' {z : weightedEllipsoid a b ε | (z : ℂ × ℂ).2 ≠ 0} :=
    range_weightedSliceChartSnd (a := a) (b := b) (ε := ε) ▸ mem_range_self u
  have h : (weightedConeChartSnd a b ε hab).symm t = ⟨weightedSliceChartSnd a b ε u, hu'⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (by rw [coe_weightedConeChartSnd_weightedSliceChartSnd, hu])
  rw [h]

/-! ### The overlap of the cone charts -/

/-- On the cone chart over `z₁ ≠ 0`, the norm of the coordinate of the orbit of `z` is
`|z₂| ^ a`. -/
theorem norm_weightedConeChartFst [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).1 ≠ 0) :
    ‖(weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ)‖ =
      ‖(z : ℂ × ℂ).2‖ ^ a := by
  rw [coe_weightedConeChartFst_mk hab hz, norm_mul, norm_pow, norm_pow, norm_div, RCLike.norm_conj,
    Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz), one_pow, mul_one]

/-- On the cone chart over `z₂ ≠ 0`, the norm of the coordinate of the orbit of `z` is
`|z₁| ^ b`. -/
theorem norm_weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz : (z : ℂ × ℂ).2 ≠ 0) :
    ‖(weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz⟩ : ℂ)‖ =
      ‖(z : ℂ × ℂ).1‖ ^ b := by
  rw [coe_weightedConeChartSnd_mk hab hz, norm_mul, norm_pow, norm_pow, norm_div, RCLike.norm_conj,
    Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz), one_pow, mul_one]

/-- **The two cone coordinates have conjugate phases.** On the overlap of the cone charts, where
both coordinates of `z` are nonzero, the product of the two cone coordinates of the orbit of `z` is
the positive real number `|z₂| ^ a |z₁| ^ b`, the product of their norms. -/
theorem weightedConeChartFst_mul_weightedConeChartSnd [NeZero a] [NeZero b] (hab : a.Coprime b)
    {z : weightedEllipsoid a b ε} (hz₁ : (z : ℂ × ℂ).1 ≠ 0) (hz₂ : (z : ℂ × ℂ).2 ≠ 0) :
    (weightedConeChartFst a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz₁⟩ : ℂ) *
        (weightedConeChartSnd a b ε hab ⟨Quotient.mk _ z, mem_image_of_mem _ hz₂⟩ : ℂ) =
      ((‖(z : ℂ × ℂ).2‖ ^ a * ‖(z : ℂ × ℂ).1‖ ^ b : ℝ) : ℂ) := by
  rw [coe_weightedConeChartFst_mk hab hz₁, coe_weightedConeChartSnd_mk hab hz₂]
  have h₁ : (z : ℂ × ℂ).1 * conj (z : ℂ × ℂ).1 = (‖(z : ℂ × ℂ).1‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h₂ : (z : ℂ × ℂ).2 * conj (z : ℂ × ℂ).2 = (‖(z : ℂ × ℂ).2‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hn₁ : (‖(z : ℂ × ℂ).1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₁)
  have hn₂ : (‖(z : ℂ × ℂ).2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₂)
  calc (z : ℂ × ℂ).2 ^ a * (conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b *
        ((z : ℂ × ℂ).1 ^ b * (conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a)
      = ((z : ℂ × ℂ).2 * conj (z : ℂ × ℂ).2 / ‖(z : ℂ × ℂ).2‖) ^ a *
          ((z : ℂ × ℂ).1 * conj (z : ℂ × ℂ).1 / ‖(z : ℂ × ℂ).1‖) ^ b := by ring
    _ = _ := by
      rw [h₁, h₂, sq, sq, mul_div_assoc, mul_div_assoc, div_self hn₁, div_self hn₂, mul_one,
        mul_one]
      push_cast
      ring

end TauCeti.Toric
