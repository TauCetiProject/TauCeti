/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-!
# The quotient of the round circle by a cyclic group of rotations

Let `d ≥ 1`. The `d`-th roots of unity form the kernel of `z ↦ z ^ d` on the unit circle `S¹`,
a group of order `d` (`TauCeti.natCard_powMonoidHom_ker`) acting freely on `S¹` by
rotations. Rotations are isometries of the round metric (`Circle.inner_mfderiv_mul_left`), so
the round metric descends to the orbit space; the quotient `TauCeti.CircleQuotient d` is this
orbit space with the descended metric. The projection `TauCeti.CircleQuotient.mk d` from `S¹` to
the quotient is a quotient covering map for the rotation group
(`TauCeti.CircleQuotient.isQuotientCoveringMap_mk`) and a local Riemannian isometry
(`TauCeti.CircleQuotient.isLocalRiemannianIsometry_mk`).

This is the simplest instance of the finite Riemannian coverings `X → X / H` along which
eigenfunctions of the Laplacian are transplanted, and it calibrates the normalizations used
there:

* the projection pushes the volume of `S¹` forward to `d` times the volume of the quotient
  (`TauCeti.CircleQuotient.map_riemannianVolume_mk`), so the quotient has length `2π / d`
  (`TauCeti.CircleQuotient.riemannianVolume_univ`); for `d = 1` the projection preserves the
  volume (`TauCeti.CircleQuotient.map_riemannianVolume_mk_one`);
* the constant function `1` has squared `L²` norm `2π` on `S¹`
  (`TauCeti.CircleQuotient.norm_const_one_circle_sq`) and `2π / d` on the quotient
  (`TauCeti.CircleQuotient.norm_const_one_sq`);
* the normalized pullback `d ^ (-1/2) q^*`, the unitary map from `L²` of the quotient onto the
  rotation-invariant part of `L²(S¹)`, sends `1` to the constant `d ^ (-1/2)`
  (`TauCeti.CircleQuotient.normalizedPullbackLp_const_one`), of squared norm
  `d⁻¹ · 2π = 2π / d`; for `d = 4` the factor is `1 / 2`, not `1 / 4`
  (`TauCeti.CircleQuotient.normalizedPullbackLp_const_one_four`);
* the Fourier mode `z ↦ z ^ k`, that is `x ↦ e^(ikx)` at `z = e^(ix)`, is invariant under the
  rotations exactly when `d ∣ k` (`TauCeti.CircleQuotient.forall_coe_smul_zpow_eq_iff`), and
  exactly then it is the pullback of a function on the quotient
  (`TauCeti.CircleQuotient.exists_comp_mk_eq_zpow_iff`); for `d > 1` the mode `z ↦ z` is not
  (`TauCeti.CircleQuotient.not_exists_comp_mk_eq_coe`).

## References

* P. Bérard, *Transplantation et isospectralité I*, Séminaire de Théorie spectrale et
  géométrie **9** (1990–1991), §II.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Real Set
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti.RoundCircle

namespace Circle

/-- The group of `d`-th roots of unity in the circle is finite. -/
instance (d : ℕ) [NeZero d] : Finite (powMonoidHom (α := Circle) d).ker :=
  Nat.finite_of_card_ne_zero (by rw [TauCeti.natCard_powMonoidHom_ker]; exact NeZero.ne d)

/-- Read in `ℂ`, the differential of the rotation `z ↦ a z` of the circle is multiplication by
`a`. -/
theorem mfderiv_coe_mul_left (a x : Circle) (v : TangentSpace (𝓡 1) x) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (a * x)
        (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ a * z) x v) =
      rotation a (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x v) := by
  have hcoe (y : Circle) :
      MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) y :=
    (contMDiff_coe_sphere (n := 1) y).mdifferentiableAt one_ne_zero
  have hmul : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle ↦ a * z) x :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1)) x).mdifferentiableAt one_ne_zero
  -- The inclusion into `ℂ` turns the rotation of the circle into the rotation of `ℂ`.
  have hcomp : ((fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ a * z) =
      (rotation a : ℂ →L[ℝ] ℂ) ∘ fun z : Circle ↦ (z : ℂ) := by
    ext z
    simp [rotation_apply]
  have h₂ := mfderiv_comp_apply x
    ((rotation a : ℂ →L[ℝ] ℂ).mdifferentiableAt (x := (x : ℂ))) (hcoe x) v
  rw [← hcomp, ContinuousLinearMap.mfderiv_eq] at h₂
  exact (mfderiv_comp_apply x (hcoe (a * x)) hmul v).symm.trans h₂

/-- **Rotations are isometries of the round circle.** -/
theorem inner_mfderiv_mul_left (a x : Circle) (v w : TangentSpace (𝓡 1) x) :
    ⟪mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ a * z) x v,
        mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ a * z) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
  rw [roundMetricCircle_inner, roundMetricCircle_inner, mfderiv_coe_mul_left,
    mfderiv_coe_mul_left]
  exact (rotation a).inner_map_map _ _

end Circle

namespace TauCeti

variable (d : ℕ) [NeZero d]

namespace CircleQuotient

/-- The round metric of the unit circle, as a smooth Riemannian metric. -/
private def roundMetric : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
  (sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top

/-- The smooth round metric has the inner products of `TauCeti.roundMetricCircle`. -/
private theorem roundMetric_inner (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    roundMetric.inner x v w = ⟪v, w⟫_ℝ := by
  rw [Circle.roundMetricCircle_inner, ← mvfderiv_apply_eq_mfderiv_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, roundMetric, ContMDiffRiemannianMetric.ofLE_inner]
  exact sphereRoundMetric_inner (E := ℂ) (n := 1) x v w

/-- The round metric descended to the orbit space of the rotations by the `d`-th roots of
unity. -/
def metric : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun x : MulAction.orbitRel.Quotient (powMonoidHom (α := Circle) d).ker Circle ↦
      TangentSpace (𝓡 1) x) :=
  roundMetric.quotient fun a x v w ↦ by
    rw [roundMetric_inner, roundMetric_inner]
    exact Circle.inner_mfderiv_mul_left (a : Circle) x v w

end CircleQuotient

/-- The **quotient of the round circle by the rotations of order `d`**: the orbit space of the
action of the `d`-th roots of unity on the unit circle by multiplication, with the round metric
descended to it. It is a circle of length `2π / d`
(`TauCeti.CircleQuotient.riemannianVolume_univ`). -/
abbrev CircleQuotient : Type :=
  WithMetric (CircleQuotient.metric d)

namespace CircleQuotient

/-- The projection from the unit circle to its quotient by the rotations of order `d`. -/
def mk (z : Circle) : CircleQuotient d :=
  WithMetric.toWithMetric _ (Quotient.mk _ z)

/-- The projection is the orbit projection followed by the inclusion into the copy of the orbit
space carrying the descended metric. -/
theorem mk_eq_comp : mk d = WithMetric.toWithMetric (metric d) ∘ Quotient.mk _ :=
  (rfl)

/-- Every point of the quotient is the image of a point of the circle. -/
theorem mk_surjective : Surjective (mk d) := by
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  exact ⟨z, rfl⟩

/-- Two points of the circle have the same image exactly when they differ by a rotation of
order `d`. -/
@[simp]
theorem mk_eq_mk_iff {z w : Circle} :
    mk d z = mk d w ↔ ∃ a : (powMonoidHom (α := Circle) d).ker, a • w = z := by
  rw [mk, mk, WithMetric.toWithMetric_inj, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

/-- The projection is invariant under the rotations of order `d`. -/
@[simp]
theorem mk_smul (a : (powMonoidHom (α := Circle) d).ker) (z : Circle) :
    mk d (a • z) = mk d z :=
  (mk_eq_mk_iff d).2 ⟨a, rfl⟩

/-- The projection is a quotient covering map for the rotations of order `d`. -/
theorem isQuotientCoveringMap_mk :
    IsQuotientCoveringMap (mk d) (powMonoidHom (α := Circle) d).ker := by
  rw [mk_eq_comp, ← WithMetric.coe_homeomorph_symm]
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.homeomorph_comp _

/-- The projection is continuous. -/
theorem continuous_mk : Continuous (mk d) :=
  (isQuotientCoveringMap_mk d).continuous

/-- The quotient is compact. -/
instance instCompactSpace : CompactSpace (CircleQuotient d) :=
  ⟨by simpa [(mk_surjective d).range_eq] using isCompact_univ.image (continuous_mk d)⟩

/-- The projection is smooth of every order. -/
theorem contMDiff_mk {k : ℕ∞ω} : ContMDiff (𝓡 1) (𝓡 1) k (mk d) := by
  rw [mk_eq_comp]
  exact WithMetric.contMDiff_toWithMetric.comp isLocalDiffeomorph_quotientMk.contMDiff

/-- The projection is a local diffeomorphism of every order. -/
theorem isLocalDiffeomorph_mk {k : ℕ∞ω} : IsLocalDiffeomorph (𝓡 1) (𝓡 1) k (mk d) := by
  rw [mk_eq_comp, ← WithMetric.coe_diffeomorph_symm (g := metric d) k]
  intro z
  exact (isLocalDiffeomorph_quotientMk z).comp (𝓡 1) (CircleQuotient d)
    ((WithMetric.diffeomorph (metric d) k).symm.isLocalDiffeomorph _)

/-- The differential of the projection is the differential of the orbit projection. -/
theorem mfderiv_mk_apply (x : Circle) (v : TangentSpace (𝓡 1) x) :
    mfderiv (𝓡 1) (𝓡 1) (mk d) x v =
      mfderiv (𝓡 1) (𝓡 1) (Quotient.mk (MulAction.orbitRel
        (powMonoidHom (α := Circle) d).ker Circle)) x v := by
  rw [mk_eq_comp, mfderiv_comp_apply x
    (WithMetric.contMDiff_toWithMetric (k := 1) _ |>.mdifferentiableAt one_ne_zero)
    ((isLocalDiffeomorph_quotientMk (n := 1) x).mdifferentiableAt one_ne_zero),
    WithMetric.mfderiv_toWithMetric_apply]

/-- The projection is a local Riemannian isometry from the round circle to the quotient. -/
theorem isLocalRiemannianIsometry_mk : IsLocalRiemannianIsometry (𝓡 1) (𝓡 1) (mk d) where
  contMDiff := contMDiff_mk d
  isInvertible_mfderiv x := (isLocalDiffeomorph_mk d (k := 1)).isInvertible_mfderiv one_ne_zero x
  inner_mfderiv x v w := by
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply, mfderiv_mk_apply, mfderiv_mk_apply]
    exact (roundMetric.quotient_inner_mfderiv _ x v w).trans (roundMetric_inner x v w)

/-! ### Volume and `L²` normalizations -/

/-- **The volume descends with the covering degree**: the projection pushes the volume of the round
circle forward to `d` times the volume of the quotient. -/
theorem map_riemannianVolume_mk :
    (riemannianVolume (𝓡 1) Circle).map (mk d) =
      (d : ℝ≥0∞) • riemannianVolume (𝓡 1) (CircleQuotient d) := by
  rw [(isQuotientCoveringMap_mk d).map_riemannianVolume
    (isLocalRiemannianIsometry_mk d).inner_mfderiv, natCard_powMonoidHom_ker]

/-- For the trivial group of rotations, `d = 1`, the projection preserves the volume. -/
theorem map_riemannianVolume_mk_one :
    (riemannianVolume (𝓡 1) Circle).map (mk 1) =
      riemannianVolume (𝓡 1) (CircleQuotient 1) := by
  rw [map_riemannianVolume_mk, Nat.cast_one, one_smul]

/-- **The quotient of the circle of length `2π` by the rotations of order `d` has length
`2π / d`.** -/
theorem riemannianVolume_univ :
    riemannianVolume (𝓡 1) (CircleQuotient d) univ = ENNReal.ofReal (2 * π / d) := by
  have h := congrArg (· univ) (map_riemannianVolume_mk d)
  simp only [Measure.map_apply (continuous_mk d).measurable MeasurableSet.univ, preimage_univ,
    riemannianVolume_circle_univ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_neZero d)), ENNReal.ofReal_natCast,
    ENNReal.eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne d)) (ENNReal.natCast_ne_top d), h]

/-- The real volume of the quotient is `2π / d`. -/
theorem measureReal_univ :
    (riemannianVolume (𝓡 1) (CircleQuotient d)).real univ = 2 * π / d := by
  rw [measureReal_def, riemannianVolume_univ, ENNReal.toReal_ofReal (by positivity)]

instance : NeZero (riemannianVolume (𝓡 1) (CircleQuotient d)) :=
  ⟨Measure.measure_univ_ne_zero.1 (by
    rw [riemannianVolume_univ]
    simp [Real.pi_pos, Nat.pos_of_neZero d])⟩

/-- The constant function `1` on the round circle has squared `L²` norm `2π`. -/
theorem norm_const_one_circle_sq :
    ‖Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ)‖ ^ 2 = 2 * π := by
  have : NeZero (riemannianVolume (𝓡 1) Circle) :=
    ⟨Measure.measure_univ_ne_zero.1 (by rw [riemannianVolume_circle_univ]; simp [Real.pi_pos])⟩
  rw [Lp.norm_const _ _ _ two_ne_zero, measureReal_def, riemannianVolume_circle_univ,
    ENNReal.toReal_ofReal (by positivity), norm_one, one_mul, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- The constant function `1` on the quotient has squared `L²` norm `2π / d`. -/
theorem norm_const_one_sq :
    ‖Lp.const 2 (riemannianVolume (𝓡 1) (CircleQuotient d)) (1 : ℂ)‖ ^ 2 = 2 * π / d := by
  rw [Lp.norm_const _ _ _ two_ne_zero, measureReal_univ, norm_one, one_mul, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- **The normalized pullback of the constant function.** The normalized pullback
`d ^ (-1/2) q^*`, the unitary map from `L²` of the quotient onto the rotation-invariant part of
`L²` of the circle, sends the constant `1` to the constant `d ^ (-1/2)`. Its squared norm is
`d⁻¹ · 2π = 2π / d`, the squared norm of `1` on the quotient. -/
theorem normalizedPullbackLp_const_one :
    (isQuotientCoveringMap_mk d).normalizedPullbackLp ℂ 2
        (isLocalRiemannianIsometry_mk d).inner_mfderiv (Lp.const 2 _ (1 : ℂ)) =
      ((d : ℝ) ^ (-(1 / 2) : ℝ)) •
        Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ) := by
  have hq := isQuotientCoveringMap_mk d
  have hinner := (isLocalRiemannianIsometry_mk d).inner_mfderiv
  -- The representative of `1` on the quotient is `1` almost everywhere along the projection.
  have h₁ : ∀ᵐ x ∂riemannianVolume (𝓡 1) Circle,
      (Lp.const 2 (riemannianVolume (𝓡 1) (CircleQuotient d)) (1 : ℂ)) (mk d x) = 1 := by
    refine ae_of_ae_map (μ := riemannianVolume (𝓡 1) Circle)
      (p := fun y ↦ (Lp.const 2 (riemannianVolume (𝓡 1) (CircleQuotient d)) (1 : ℂ)) y = 1)
      hq.continuous.aemeasurable ?_
    rw [hq.map_riemannianVolume hinner]
    exact Measure.ae_smul_measure (Lp.coeFn_const ..) _
  refine Lp.ext ((hq.coeFn_normalizedPullbackLp hinner _).trans ?_)
  filter_upwards [h₁, Lp.coeFn_smul ((d : ℝ) ^ (-(1 / 2) : ℝ))
      (Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ)),
    Lp.coeFn_const (p := 2) (μ := riemannianVolume (𝓡 1) Circle) (1 : ℂ)]
    with x hx h₂ h₃
  rw [hx, h₂, Pi.smul_apply, h₃, natCard_powMonoidHom_ker, algebraMap_smul]
  norm_num

/-- For the rotations of order `4`, the normalized pullback multiplies the pullback of the constant
function by `4 ^ (-1/2) = 1 / 2`, not by `1 / 4`. -/
theorem normalizedPullbackLp_const_one_four :
    (isQuotientCoveringMap_mk 4).normalizedPullbackLp ℂ 2
        (isLocalRiemannianIsometry_mk 4).inner_mfderiv (Lp.const 2 _ (1 : ℂ)) =
      (1 / 2 : ℝ) • Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ) := by
  rw [normalizedPullbackLp_const_one, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    show Real.sqrt ((4 : ℕ) : ℝ) = 2 by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], one_div]

/-! ### Invariant Fourier modes -/

/-- **The invariant Fourier modes.** The mode `z ↦ z ^ k` on the unit circle, that is
`x ↦ e^(ikx)` at `z = e^(ix)`, is invariant under the rotations of order `d` exactly when `d`
divides `k`. -/
theorem forall_coe_smul_zpow_eq_iff (k : ℤ) :
    (∀ (a : (powMonoidHom (α := Circle) d).ker) (z : Circle),
        ((a • z : Circle) : ℂ) ^ k = (z : ℂ) ^ k) ↔ (d : ℤ) ∣ k := by
  -- Invariance means that `a ^ k = 1` for every rotation `a`.
  have hinv : (∀ (a : (powMonoidHom (α := Circle) d).ker) (z : Circle),
        ((a • z : Circle) : ℂ) ^ k = (z : ℂ) ^ k) ↔
      ∀ a : (powMonoidHom (α := Circle) d).ker, ((a : Circle) : ℂ) ^ k = 1 := by
    refine ⟨fun h a ↦ ?_, fun h a z ↦ ?_⟩
    · simpa [Subgroup.smul_def, smul_eq_mul] using h a 1
    rw [Subgroup.smul_def, smul_eq_mul, Circle.coe_mul, mul_zpow, h a, one_mul]
  rw [hinv]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Circle d
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ a ↦ ?_⟩
  · -- A primitive `d`-th root of unity `ζ` has `ζ ^ k = 1` only for `d ∣ k`.
    rw [← hζ.zpow_eq_one_iff_dvd, ← Circle.coe_inj, Circle.coe_zpow, Circle.coe_one]
    exact h ⟨ζ, hζ.pow_eq_one⟩
  · rw [hj, zpow_mul, zpow_natCast, ← Circle.coe_pow, ← powMonoidHom_apply, a.property,
      Circle.coe_one, one_zpow]

/-- **The invariant Fourier modes descend.** The mode `z ↦ z ^ k` is the pullback of a function on
the quotient by the rotations of order `d` exactly when `d` divides `k`. -/
theorem exists_comp_mk_eq_zpow_iff (k : ℤ) :
    (∃ f : CircleQuotient d → ℂ, ∀ z, f (mk d z) = (z : ℂ) ^ k) ↔ (d : ℤ) ∣ k := by
  rw [← forall_coe_smul_zpow_eq_iff]
  refine ⟨fun ⟨f, hf⟩ a z ↦ by rw [← hf, ← hf, mk_smul], fun h ↦ ?_⟩
  refine ⟨fun y ↦ ((surjInv (mk_surjective d) y : Circle) : ℂ) ^ k, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff d).1 (surjInv_eq (mk_surjective d) (mk d z))
  simp only [← ha, h]

/-- For `d > 1` the first Fourier mode `z ↦ z` is not invariant under the rotations of order `d`,
so it does not descend to the quotient. -/
theorem not_exists_comp_mk_eq_coe (hd : 1 < d) :
    ¬∃ f : CircleQuotient d → ℂ, ∀ z, f (mk d z) = (z : ℂ) := by
  have h := exists_comp_mk_eq_zpow_iff d 1
  simp only [zpow_one] at h
  rw [h, Int.natCast_dvd_ofNat]
  exact Nat.not_dvd_of_pos_of_lt one_pos hd

end CircleQuotient


end TauCeti
