/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Covering
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# The quotient of the round circle by a cyclic group of rotations

Let `d ≥ 1`. The `d`-th roots of unity form the kernel of `z ↦ z ^ d` on the unit circle `S¹`,
a group of order `d` (`TauCeti.natCard_powMonoidHom_ker`) acting freely on `S¹` by
rotations. Rotations are isometries of the round metric, being restrictions of linear isometries
of `ℂ` (`TauCeti.roundMetricCircleSmooth_inner_mfderiv_mul_left`), so the round metric
(`TauCeti.roundMetricCircleSmooth`) descends to the orbit space; the quotient
`TauCeti.CircleQuotient d` is this orbit space with the descended metric. The projection
`TauCeti.CircleQuotient.mk d` from `S¹` to the quotient is a quotient covering map for the
rotation group (`TauCeti.CircleQuotient.isQuotientCoveringMap_mk`) and a local Riemannian
isometry (`TauCeti.CircleQuotient.isLocalRiemannianIsometry_mk`).

This is the simplest instance of the finite Riemannian coverings `X → X / H` along which
eigenfunctions of the Laplacian are transplanted, and it calibrates the normalizations used
there:

* the projection pushes the volume of `S¹` forward to `d` times the volume of the quotient
  (`TauCeti.CircleQuotient.map_riemannianVolume_mk`), so the quotient has length `2π / d`
  (`TauCeti.CircleQuotient.riemannianVolume_univ`); for `d = 1` the projection preserves the
  volume (`TauCeti.CircleQuotient.map_riemannianVolume_mk_one`);
* the constant function `1` has squared `L²` norm `2π` on `S¹`
  (`TauCeti.norm_const_one_circle_sq`) and `2π / d` on the quotient
  (`TauCeti.CircleQuotient.norm_const_one_sq`);
* the normalized pullback `d ^ (-1/2) q^*`, the unitary map from `L²` of the quotient onto the
  rotation-invariant part of `L²(S¹)`, sends `1` to the constant `d ^ (-1/2)`
  (`TauCeti.CircleQuotient.normalizedPullbackLp_const_one`), of squared norm
  `d⁻¹ · 2π = 2π / d` (`TauCeti.CircleQuotient.norm_normalizedPullbackLp_const_one_sq`); for
  `d = 4` the factor is `1 / 2`, not `1 / 4`
  (`TauCeti.CircleQuotient.normalizedPullbackLp_const_one_four`);
* the Fourier mode `z ↦ z ^ k`, that is `x ↦ e^(ikx)` at `z = e^(ix)`, is invariant under the
  rotations by `d`-th roots of unity exactly when `d ∣ k`
  (`TauCeti.CircleQuotient.forall_coe_smul_zpow_eq_iff`), and exactly then it is the pullback of
  a function on the quotient (`TauCeti.CircleQuotient.exists_comp_mk_eq_zpow_iff`); for `d > 1`
  the mode `z ↦ z` is not (`TauCeti.CircleQuotient.not_exists_comp_mk_eq_coe`);
* an invariant mode has frequency `k = d j`, and the function it descends to is an eigenfunction
  of the Laplacian of the quotient with the eigenvalue `-d² j²` of the mode on `S¹`
  (`TauCeti.CircleQuotient.laplaceBeltrami_eq_of_comp_mk_eq`,
  `TauCeti.CircleQuotient.exists_comp_mk_eq_and_laplaceBeltrami_eq`), because the projection is a
  local Riemannian isometry and so intertwines the two Laplacians.

## References

* P. Bérard, *Transplantation et isospectralité I*, Séminaire de Théorie spectrale et
  géométrie **9** (1990–1991), §II.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Real Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti.RoundCircle

namespace TauCeti

variable (d : ℕ) [NeZero d]

namespace CircleQuotient

/-- The round metric descended to the orbit space of the rotations by the `d`-th roots of
unity. -/
def metric : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
    (fun x : MulAction.orbitRel.Quotient (powMonoidHom (α := Circle) d).ker Circle ↦
      TangentSpace (𝓡 1) x) :=
  roundMetricCircleSmooth.quotient fun a ↦ roundMetricCircleSmooth_inner_mfderiv_mul_left a

/-- The descended metric pairs the images of two tangent vectors of the circle under the orbit
projection by their round inner product. -/
@[simp]
theorem metric_inner_mfderiv (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    (metric d).inner (Quotient.mk _ x)
        (mfderiv (𝓡 1) (𝓡 1)
          (Quotient.mk (MulAction.orbitRel (powMonoidHom (α := Circle) d).ker Circle)) x v)
        (mfderiv (𝓡 1) (𝓡 1)
          (Quotient.mk (MulAction.orbitRel (powMonoidHom (α := Circle) d).ker Circle)) x w) =
      ⟪v, w⟫_ℝ :=
  (roundMetricCircleSmooth.quotient_inner_mfderiv _ x v w).trans
    (roundMetricCircleSmooth_inner x v w)

end CircleQuotient

/-- The **quotient of the round circle by the rotations by `d`-th roots of unity**: the orbit
space of the action of the `d`-th roots of unity on the unit circle by multiplication, with the
round metric descended to it. It is a circle of length `2π / d`
(`TauCeti.CircleQuotient.riemannianVolume_univ`). -/
abbrev CircleQuotient : Type :=
  WithMetric (CircleQuotient.metric d)

namespace CircleQuotient

/-- The projection from the unit circle to its quotient by the rotations by `d`-th roots of
unity. -/
def mk (z : Circle) : CircleQuotient d :=
  WithMetric.toWithMetric _ (Quotient.mk _ z)

/-- The projection is the orbit projection followed by the inclusion into the copy of the orbit
space carrying the descended metric. -/
theorem mk_eq_comp : mk d = WithMetric.toWithMetric (metric d) ∘ Quotient.mk _ :=
  (rfl)

/-- Forgetting the descended metric recovers the orbit projection. -/
@[simp]
theorem ofWithMetric_mk (z : Circle) :
    WithMetric.ofWithMetric (mk d z) =
      Quotient.mk (MulAction.orbitRel (powMonoidHom (α := Circle) d).ker Circle) z :=
  (rfl)

/-- Every point of the quotient is the image of a point of the circle. -/
theorem mk_surjective : Surjective (mk d) := by
  rintro ⟨x⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  exact ⟨z, rfl⟩

/-- Two points of the circle have the same image exactly when they differ by a rotation by a
`d`-th root of unity. -/
@[simp]
theorem mk_eq_mk_iff {z w : Circle} :
    mk d z = mk d w ↔ ∃ a : (powMonoidHom (α := Circle) d).ker, a • w = z := by
  rw [mk, mk, WithMetric.toWithMetric_inj, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

/-- The projection is invariant under the rotations by `d`-th roots of unity. -/
@[simp]
theorem mk_smul (a : (powMonoidHom (α := Circle) d).ker) (z : Circle) :
    mk d (a • z) = mk d z :=
  (mk_eq_mk_iff d).2 ⟨a, rfl⟩

/-- The projection is a quotient covering map for the rotations by `d`-th roots of unity. -/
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
    exact metric_inner_mfderiv d x v w

/-! ### Volume and `L²` normalizations -/

/-- **The volume descends with the covering degree**: the projection pushes the volume of the round
circle forward to `d` times the volume of the quotient. -/
theorem map_riemannianVolume_mk :
    (riemannianVolume (𝓡 1) Circle).map (mk d) =
      (d : ℝ≥0∞) • riemannianVolume (𝓡 1) (CircleQuotient d) := by
  rw [(isQuotientCoveringMap_mk d).map_riemannianVolume
    (isLocalRiemannianIsometry_mk d).inner_mfderiv rfl, natCard_powMonoidHom_ker]

/-- For the trivial group of rotations, `d = 1`, the projection preserves the volume. -/
theorem map_riemannianVolume_mk_one :
    (riemannianVolume (𝓡 1) Circle).map (mk 1) =
      riemannianVolume (𝓡 1) (CircleQuotient 1) := by
  rw [map_riemannianVolume_mk, Nat.cast_one, one_smul]

/-- **The quotient of the circle of length `2π` by the rotations by `d`-th roots of unity has
length `2π / d`.** -/
@[simp]
theorem riemannianVolume_univ :
    riemannianVolume (𝓡 1) (CircleQuotient d) univ = ENNReal.ofReal (2 * π / d) := by
  have h := congrArg (· univ) (map_riemannianVolume_mk d)
  simp only [Measure.map_apply (continuous_mk d).measurable MeasurableSet.univ, preimage_univ,
    riemannianVolume_circle_univ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (Nat.pos_of_neZero d)), ENNReal.ofReal_natCast,
    ENNReal.eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne d)) (ENNReal.natCast_ne_top d), h]

/-- The real volume of the quotient is `2π / d`. -/
@[simp]
theorem measureReal_univ :
    (riemannianVolume (𝓡 1) (CircleQuotient d)).real univ = 2 * π / d := by
  rw [measureReal_def, riemannianVolume_univ, ENNReal.toReal_ofReal (by positivity)]

/-- The constant function `1` on the quotient has squared `L²` norm `2π / d`. -/
theorem norm_const_one_sq :
    ‖Lp.const 2 (riemannianVolume (𝓡 1) (CircleQuotient d)) (1 : ℂ)‖ ^ 2 = 2 * π / d := by
  rw [Lp.norm_const_two_sq, measureReal_univ, norm_one, one_pow, one_mul]

/-- **The normalized pullback of the constant function.** The normalized pullback
`d ^ (-1/2) q^*`, the unitary map from `L²` of the quotient onto the rotation-invariant part of
`L²` of the circle, sends the constant `1` to the constant `d ^ (-1/2)`. Its squared norm is
`d⁻¹ · 2π = 2π / d`, the squared norm of `1` on the quotient
(`TauCeti.CircleQuotient.norm_normalizedPullbackLp_const_one_sq`). -/
theorem normalizedPullbackLp_const_one :
    (isQuotientCoveringMap_mk d).normalizedPullbackLp ℂ 2
        (isLocalRiemannianIsometry_mk d).inner_mfderiv (Lp.const 2 _ (1 : ℂ)) =
      ((d : ℝ) ^ (-(1 / 2) : ℝ)) •
        Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ) := by
  rw [IsQuotientCoveringMap.normalizedPullbackLp_const, natCard_powMonoidHom_ker, algebraMap_smul]
  norm_num

/-- The normalized pullback of the constant function `1` has squared `L²` norm `2π / d`, the
squared norm of `1` on the quotient. -/
theorem norm_normalizedPullbackLp_const_one_sq :
    ‖(isQuotientCoveringMap_mk d).normalizedPullbackLp ℂ 2
        (isLocalRiemannianIsometry_mk d).inner_mfderiv (Lp.const 2 _ (1 : ℂ))‖ ^ 2 =
      2 * π / d := by
  rw [LinearIsometry.norm_map, norm_const_one_sq]

/-- For the rotations by fourth roots of unity, the normalized pullback multiplies the pullback of
the constant function by `4 ^ (-1/2) = 1 / 2`, not by `1 / 4`. -/
theorem normalizedPullbackLp_const_one_four :
    (isQuotientCoveringMap_mk 4).normalizedPullbackLp ℂ 2
        (isLocalRiemannianIsometry_mk 4).inner_mfderiv (Lp.const 2 _ (1 : ℂ)) =
      (1 / 2 : ℝ) • Lp.const 2 (riemannianVolume (𝓡 1) Circle) (1 : ℂ) := by
  rw [normalizedPullbackLp_const_one]
  congr 1
  rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  norm_num

/-! ### Invariant Fourier modes -/

/-- **The invariant Fourier modes.** The mode `z ↦ z ^ k` on the unit circle, that is
`x ↦ e^(ikx)` at `z = e^(ix)`, is invariant under the rotations by `d`-th roots of unity exactly
when `d` divides `k`. -/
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
  simp only [hinv, ← forall_powMonoidHom_ker_zpow_eq_one_iff Circle d k, ← Circle.coe_inj,
    Circle.coe_zpow, Circle.coe_one]

/-- **The invariant Fourier modes descend.** The mode `z ↦ z ^ k` is the pullback of a function on
the quotient by the rotations by `d`-th roots of unity exactly when `d` divides `k`. -/
theorem exists_comp_mk_eq_zpow_iff (k : ℤ) :
    (∃ f : CircleQuotient d → ℂ, ∀ z, f (mk d z) = (z : ℂ) ^ k) ↔ (d : ℤ) ∣ k := by
  rw [← forall_coe_smul_zpow_eq_iff]
  refine ⟨fun ⟨f, hf⟩ a z ↦ by rw [← hf, ← hf, mk_smul], fun h ↦ ?_⟩
  refine ⟨fun y ↦ ((surjInv (mk_surjective d) y : Circle) : ℂ) ^ k, fun z ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff d).1 (surjInv_eq (mk_surjective d) (mk d z))
  simp only [← ha, h]

/-- For `d > 1` the first Fourier mode `z ↦ z` is not invariant under the rotations by `d`-th roots
of unity, so it does not descend to the quotient. -/
theorem not_exists_comp_mk_eq_coe (hd : 1 < d) :
    ¬∃ f : CircleQuotient d → ℂ, ∀ z, f (mk d z) = (z : ℂ) := by
  have h := exists_comp_mk_eq_zpow_iff d 1
  simp only [zpow_one] at h
  rw [h, Int.natCast_dvd_ofNat]
  exact Nat.not_dvd_of_pos_of_lt one_pos hd

/-! ### Eigenvalues of the descended modes -/

/-- **The descended Fourier modes are eigenfunctions of the Laplacian of the quotient.** If a
function `f` on the quotient by the rotations by `d`-th roots of unity pulls back to the invariant
mode `z ↦ L (z ^ (d j))`, read through a real-linear form `L` on `ℂ`, then
`Δ f = -d² j² f`: the eigenvalue of the mode `e^(i d j x)` on the circle
(`TauCeti.laplaceBeltrami_clm_zpow_coe_circle`). -/
theorem laplaceBeltrami_eq_of_comp_mk_eq (L : ℂ →L[ℝ] ℝ) (j : ℤ) {f : CircleQuotient d → ℝ}
    (hf : ∀ z, f (mk d z) = L ((z : ℂ) ^ (d * j))) (y : CircleQuotient d) :
    laplaceBeltrami (𝓡 1) f y = -((d : ℝ) ^ 2 * j ^ 2) * f y := by
  obtain ⟨z, rfl⟩ := mk_surjective d y
  have hcomp : f ∘ mk d = fun q : Circle ↦ L ((q : ℂ) ^ ((d : ℤ) * j)) := funext hf
  -- `Circle` is the unit sphere of `ℂ` with its round metric (`TauCeti.roundMetricCircle` unfolds
  -- to the sphere's), so the eigenvalue computation on the sphere applies to the pullback.
  have hcircle : laplaceBeltrami (𝓡 1) (f ∘ mk d) z =
      -((((d : ℤ) * j : ℤ) : ℝ) ^ 2) * f (mk d z) := by
    rw [hcomp, hf]
    exact laplaceBeltrami_clm_zpow_coe_circle L _ z
  have hsmooth : ContMDiffAt (𝓡 1) 𝓘(ℝ) 2 f (mk d z) :=
    ((isLocalDiffeomorph_mk d (k := 2) z).contMDiffAt_comp_iff le_rfl).1
      (hcomp ▸ ((contMDiff_clm_zpow_coe_circle L _).of_le (by simp)).contMDiffAt)
  rw [← (isLocalRiemannianIsometry_mk d).laplaceBeltrami_comp hsmooth, hcircle]
  push_cast
  ring

/-- **The invariant modes descend to eigenfunctions.** For every `j : ℤ` and real-linear form `L`
on `ℂ`, the invariant mode `z ↦ L (z ^ (d j))` on the circle is the pullback of a function on the
quotient by the rotations by `d`-th roots of unity, and that function satisfies `Δ f = -d² j² f`,
with the same eigenvalue as the mode on the circle. -/
theorem exists_comp_mk_eq_and_laplaceBeltrami_eq (L : ℂ →L[ℝ] ℝ) (j : ℤ) :
    ∃ f : CircleQuotient d → ℝ, (∀ z, f (mk d z) = L ((z : ℂ) ^ (d * j))) ∧
      ∀ y, laplaceBeltrami (𝓡 1) f y = -((d : ℝ) ^ 2 * j ^ 2) * f y := by
  obtain ⟨g, hg⟩ := (exists_comp_mk_eq_zpow_iff d (d * j)).2 (dvd_mul_right _ _)
  have hf : ∀ z, (L ∘ g) (mk d z) = L ((z : ℂ) ^ (d * j)) := fun z ↦ by
    rw [Function.comp_apply, hg]
  exact ⟨L ∘ g, hf, laplaceBeltrami_eq_of_comp_mk_eq d L j hf⟩

end CircleQuotient

end TauCeti
