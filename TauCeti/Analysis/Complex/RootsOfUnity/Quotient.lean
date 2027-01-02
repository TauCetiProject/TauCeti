/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.LocalAtTarget
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.RingTheory.RootsOfUnity.PowFiber
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
public import TauCeti.Topology.Homeomorph.Quotient
public import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Basic

/-!
# The quotient of a disc by a finite rotation group

The group `rootsOfUnity m ℂ` of the `m`-th roots of unity acts on `ℂ` by rotations. This file
proves that `u ↦ u ^ m` is the orbit map of that action, topologically: for every invariant set
`s ⊆ ℂ`, the orbit space of `s` is homeomorphic to the image of `s` under `u ↦ u ^ m`. For the
open disc of radius `r` about `0` the image is the disc of radius `r ^ m`, so the quotient of a
disc by a cyclic rotation group of order `m` is again a disc, with coordinate `u ^ m`.

This is the local model of a quotient Riemann surface at a point whose stabilizer is cyclic of
order `m`: in a coordinate centred at the fixed point in which a generator acts by a primitive
`m`-th root of unity, the orbit space near the point is a disc, and the quotient map is
`u ↦ u ^ m`. For `m ≥ 2`, the only point of the disc with a nontrivial stabilizer is its centre
(`TauCeti.freeLocus_rootsOfUnity`); on the complementary free locus the orbit projection is a
covering map by `TauCeti.isCoveringMap_quotientMk_freeLocus`, and `u ↦ u ^ m` itself is a
covering map of the punctured plane with nonvanishing derivative (Mathlib's
`isCoveringMapOn_npow`). At the centre, `u ↦ u ^ m` vanishes to order exactly `m`
(Mathlib's `analyticOrderAt_centeredMonomial`).

On the disc itself, viewed as a type with the restricted action, the rotations fix the centre and
are free away from it (`TauCeti.smul_rootsOfUnityBall_of_coe_eq_zero`,
`TauCeti.stabilizer_rootsOfUnityBall_of_coe_ne_zero`), and they act faithfully when the radius is
positive (`TauCeti.faithfulSMul_rootsOfUnityBall`).

The homeomorphism is built from Mathlib's theorem that `u ↦ u ^ m` is an open quotient map of
`ℂ` (`Complex.isOpenQuotientMap_pow`, a consequence of the open mapping theorem), restricted to
the saturated set `s`, together with the identification of its fibres with the orbits of the
roots of unity (`TauCeti.orbitRel_rootsOfUnity_apply`). Both steps are Mathlib's generic
quotient API: `Homeomorph.Quotient.congrRight` replaces the orbit relation by the fibre
relation, and `Topology.IsQuotientMap.homeomorph` identifies the quotient by the fibres of the
restricted power map with its image.

## Main declarations

* `SubMulAction.rootsOfUnityQuotientHomeomorph`: the orbit space of an invariant set `s` is
  homeomorphic to `(· ^ m) '' s`, sending the class of `u` to `u ^ m`.
* `TauCeti.rootsOfUnityBall`: the open disc of radius `r` about `0`, as an invariant set.
* `TauCeti.isOpen_rootsOfUnityBall`: the disc is open in `ℂ`, hence locally compact
  (`TauCeti.rootsOfUnityBall.instLocallyCompactSpace`).
* `TauCeti.image_pow_ball`: `u ↦ u ^ m` maps the disc of radius `r` onto the disc of radius
  `r ^ m`.
* `TauCeti.rootsOfUnityBall.powMap`, `TauCeti.rootsOfUnityBall.rootMap`: the power map from the
  disc of radius `r` to the disc of radius `r ^ m`, and its principal-root section.
* `TauCeti.rootsOfUnityBall.powMap_smul`,
  `TauCeti.rootsOfUnityBall.powMap_eq_powMap_of_eq_exp_mul`: the power map is invariant under the
  rotations, given as roots of unity or as `exp (2πik / m)`.
* `TauCeti.rootsOfUnityBall.scale`: the radial contraction `z ↦ s z` of the disc, which commutes
  with the rotations.
* `TauCeti.exp_log_add_inv_mul_log_div_pow_mem_rootsOfUnityBall`: the branch
  `t ↦ exp (log z₀ + (1 / m) log (t / z₀ ^ m))` of the `m`-th root, for a nonzero `z₀` in the
  disc of radius `r`, maps the disc of radius `r ^ m` into the disc of radius `r`.
* `TauCeti.rootsOfUnityBallQuotientHomeomorph`: the orbit space of the disc of radius `r` is
  homeomorphic to the disc of radius `r ^ m`.
* `TauCeti.freeLocus_rootsOfUnity`: for `m ≥ 2`, the action is free exactly off `0`.
* `TauCeti.stabilizer_rootsOfUnityBall_of_coe_ne_zero`,
  `TauCeti.smul_rootsOfUnityBall_of_coe_eq_zero`: on the disc of radius `r`, the rotations are
  free away from the centre and fix the centre.
* `TauCeti.faithfulSMul_rootsOfUnityBall`: the rotations act faithfully on a disc of positive
  radius.

## References

* Hershel M. Farkas and Irwin Kra, *Riemann Surfaces*, second edition, Chapter I §4.
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Chapter III §3.
-/

public section

open Filter MulAction Set Topology

namespace SubMulAction

variable {m : ℕ}

/-- The `m`-th power map from an invariant set `s ⊆ ℂ` to its image, as a continuous map. -/
private def powRestrict (s : SubMulAction (rootsOfUnity m ℂ) ℂ) : C(s, (· ^ m) '' (s : Set ℂ)) :=
  ⟨fun u ↦ ⟨(u : ℂ) ^ m, mem_image_of_mem _ u.property⟩, by fun_prop⟩

@[simp]
private theorem coe_powRestrict (s : SubMulAction (rootsOfUnity m ℂ) ℂ) (u : s) :
    (powRestrict s u : ℂ) = (u : ℂ) ^ m :=
  rfl

variable [NeZero m]

/-- The `m`-th power map from an invariant set `s ⊆ ℂ` onto its image, as a quotient map: it is
continuous, surjective by construction, and open because `u ↦ u ^ m` is an open map of `ℂ` and
`s` is saturated (`TauCeti.preimage_image_pow_eq`). -/
private theorem isQuotientMap_powRestrict (s : SubMulAction (rootsOfUnity m ℂ) ℂ) :
    Topology.IsQuotientMap (powRestrict s) := by
  refine IsOpenMap.isQuotientMap ?_ (powRestrict s).continuous ?_
  · have hpre := (Complex.isOpenQuotientMap_pow m).isOpenMap.restrictPreimage
      ((· ^ m) '' (s : Set ℂ))
    exact hpre.comp (Homeomorph.setCongr
      (TauCeti.preimage_image_pow_eq (NeZero.ne m) s).symm).isOpenMap
  · rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- The orbit space of a set `s ⊆ ℂ` invariant under the `m`-th roots of unity is homeomorphic to
the image of `s` under `u ↦ u ^ m`, by sending the orbit of `u` to `u ^ m`. -/
noncomputable def rootsOfUnityQuotientHomeomorph (s : SubMulAction (rootsOfUnity m ℂ) ℂ) :
    orbitRel.Quotient (rootsOfUnity m ℂ) s ≃ₜ (· ^ m) '' (s : Set ℂ) :=
  (Homeomorph.Quotient.congrRight (r' := Setoid.ker (powRestrict s)) fun u v ↦ by
      rw [Setoid.ker_def, ← Subtype.coe_inj]
      exact mem_orbit_subMul_iff.trans
        (TauCeti.orbitRel_rootsOfUnity_apply (NeZero.ne m))).trans
    (isQuotientMap_powRestrict s).homeomorph

@[simp]
theorem coe_rootsOfUnityQuotientHomeomorph_mk (s : SubMulAction (rootsOfUnity m ℂ) ℂ) (u : s) :
    (rootsOfUnityQuotientHomeomorph s (Quotient.mk _ u) : ℂ) = (u : ℂ) ^ m := by
  simp only [rootsOfUnityQuotientHomeomorph, Homeomorph.trans_apply,
    Topology.IsQuotientMap.homeomorph_apply, Homeomorph.Quotient.congrRight_mk,
    Setoid.kerLift_mk, coe_powRestrict]

end SubMulAction

namespace TauCeti

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- Invariance under the `m`-th roots of unity on a punctured neighbourhood of `0` extends to a
neighbourhood of `0`, since every rotation fixes `0`. -/
theorem eventually_rootsOfUnity_invariant_nhds_of_nhdsNE {E : Type*} {f : ℂ → E}
    (hf : ∀ᶠ u in 𝓝[≠] 0, ∀ ζ : rootsOfUnity m ℂ, f (ζ • u) = f u) :
    ∀ᶠ u in 𝓝 0, ∀ ζ : rootsOfUnity m ℂ, f (ζ • u) = f u := by
  refine (eventually_nhdsWithin_iff.mp hf).mono fun u hu ζ ↦ ?_
  rcases eq_or_ne u 0 with rfl | h
  · rw [rootsOfUnity.smul_eq_mul, mul_zero]
  · exact hu h ζ

local instance instIsIsometricSMulRootsOfUnityComplex :
    IsIsometricSMul (rootsOfUnity m ℂ) ℂ where
  isometry_smul ζ := Isometry.of_dist_eq fun u v ↦ by
    rw [rootsOfUnity.smul_eq_mul, rootsOfUnity.smul_eq_mul, dist_mul_left₀,
      Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property, one_mul]

variable (m) in
/-- The open disc of radius `r` about `0`, as a set invariant under the `m`-th roots of
unity. -/
noncomputable def rootsOfUnityBall (r : ℝ) : SubMulAction (rootsOfUnity m ℂ) ℂ :=
  ballOfFixedPoint (rootsOfUnity m ℂ) 0 r fun ζ ↦ by rw [rootsOfUnity.smul_eq_mul, mul_zero]

@[simp]
theorem coe_rootsOfUnityBall (r : ℝ) :
    (rootsOfUnityBall m r : Set ℂ) = Metric.ball 0 r := by
  rw [rootsOfUnityBall, coe_ballOfFixedPoint]

@[simp]
theorem mem_rootsOfUnityBall {r : ℝ} {u : ℂ} : u ∈ rootsOfUnityBall m r ↔ ‖u‖ < r := by
  rw [rootsOfUnityBall, mem_ballOfFixedPoint, dist_zero_right]

/-- The disc of radius `r` is open in `ℂ`. -/
theorem isOpen_rootsOfUnityBall {r : ℝ} : IsOpen (rootsOfUnityBall m r : Set ℂ) := by
  simp [Metric.isOpen_ball]

/-- The disc of radius `r` is locally compact, as an open subset of `ℂ`. -/
instance rootsOfUnityBall.instLocallyCompactSpace {r : ℝ} :
    LocallyCompactSpace (rootsOfUnityBall m r) :=
  isOpen_rootsOfUnityBall.locallyCompactSpace
/-- The rotations do not change the coordinate `u ↦ u ^ m` of a point of the disc. -/
theorem coe_smul_rootsOfUnityBall_pow {r : ℝ} (ζ : rootsOfUnity m ℂ) (u : rootsOfUnityBall m r) :
    ((ζ • u : rootsOfUnityBall m r) : ℂ) ^ m = (u : ℂ) ^ m := by
  rw [SubMulAction.val_smul, rootsOfUnity.smul_pow]

/-- For `0 ≤ r`, the map `u ↦ u ^ m` sends the disc of radius `r` about `0` onto the disc of
radius `r ^ m`. -/
theorem image_pow_ball {r : ℝ} (hr : 0 ≤ r) :
    (· ^ m) '' Metric.ball (0 : ℂ) r = Metric.ball 0 (r ^ m) := by
  ext w
  simp only [mem_image, Metric.mem_ball, dist_zero_right]
  have hlt {u : ℂ} : ‖u‖ ^ m < r ^ m ↔ ‖u‖ < r :=
    pow_lt_pow_iff_left₀ (norm_nonneg u) hr (NeZero.ne m)
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [norm_pow, hlt]
  · intro hw
    obtain ⟨u, rfl⟩ := (Complex.isOpenQuotientMap_pow m).surjective w
    exact ⟨u, hlt.mp (by rwa [← norm_pow]), rfl⟩

/-- For `0 ≤ r ≤ 1` and `m ≤ n`, every point of the disc of radius `r ^ n` about `0` is the
`m`-th power of a point of the disc of radius `r`. -/
theorem ball_subset_image_pow_ball {r : ℝ} {n : ℕ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hmn : m ≤ n) :
    Metric.ball (0 : ℂ) (r ^ n) ⊆ (· ^ m) '' Metric.ball (0 : ℂ) r := by
  rw [image_pow_ball hr]
  exact Metric.ball_subset_ball (pow_le_pow_of_le_one hr hr1 hmn)

namespace rootsOfUnityBall

variable {r : ℝ}

/-- A disc with a point has positive radius. -/
theorem radius_pos (u : rootsOfUnityBall m r) : 0 < r :=
  (norm_nonneg _).trans_lt (mem_rootsOfUnityBall.1 u.property)

variable (m r) in
/-- The power map `u ↦ u ^ m` from the disc of radius `r` about `0` to the disc of radius
`r ^ m`. It is invariant under the rotations (`TauCeti.rootsOfUnityBall.powMap_smul`) and, for
`0 ≤ r`, surjective, with section `TauCeti.rootsOfUnityBall.rootMap`. -/
noncomputable def powMap (u : rootsOfUnityBall m r) : Metric.ball (0 : ℂ) (r ^ m) :=
  ⟨(u : ℂ) ^ m, by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_pow_left₀ (mem_rootsOfUnityBall.1 u.property) (norm_nonneg _) (NeZero.ne m)⟩

@[simp]
theorem coe_powMap (u : rootsOfUnityBall m r) : (powMap m r u : ℂ) = (u : ℂ) ^ m :=
  (rfl)

/-- The power map is invariant under the rotations. -/
@[simp]
theorem powMap_smul (ζ : rootsOfUnity m ℂ) (u : rootsOfUnityBall m r) :
    powMap m r (ζ • u) = powMap m r u :=
  Subtype.ext (coe_smul_rootsOfUnityBall_pow ζ u)

/-- Multiplying by `exp (2πik / m)`, for an integer `k`, does not change the image under the power
map. -/
theorem powMap_eq_powMap_of_eq_exp_mul {k : ℤ} {z z' : rootsOfUnityBall m r}
    (h : (z' : ℂ) = Complex.exp (k * (2 * Real.pi * Complex.I / m)) * z) :
    powMap m r z' = powMap m r z := by
  rw [← coe_toRootsOfUnity_exp_zpow, ← rootsOfUnity.smul_eq_mul, ← SubMulAction.val_smul] at h
  rw [Subtype.ext h, powMap_smul]

/-- The power map is continuous. -/
theorem continuous_powMap : Continuous (powMap m r) :=
  ((continuous_subtypeVal.pow m)).subtype_mk _

/-- For `0 ≤ r`, the principal `m`-th root `t ↦ t ^ (1 / m)` from the disc of radius `r ^ m`
to the disc of radius `r`. It is a section of `TauCeti.rootsOfUnityBall.powMap`
(`TauCeti.rootsOfUnityBall.powMap_rootMap`). For `m = 1` it is the identity; for `m > 1` it is
not continuous at the strictly negative real points of its domain. -/
noncomputable def rootMap (hr : 0 ≤ r) (t : Metric.ball (0 : ℂ) (r ^ m)) : rootsOfUnityBall m r :=
  ⟨(t : ℂ) ^ ((m : ℂ)⁻¹), by
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
    rw [mem_rootsOfUnityBall, Complex.norm_cpow_inv_nat,
      Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) hr hm, Real.rpow_natCast]
    exact mem_ball_zero_iff.1 t.property⟩

@[simp]
theorem coe_rootMap (hr : 0 ≤ r) (t : Metric.ball (0 : ℂ) (r ^ m)) :
    (rootMap hr t : ℂ) = (t : ℂ) ^ ((m : ℂ)⁻¹) :=
  (rfl)

/-- The principal root is a section of the power map. -/
@[simp]
theorem powMap_rootMap (hr : 0 ≤ r) (t : Metric.ball (0 : ℂ) (r ^ m)) :
    powMap m r (rootMap hr t) = t :=
  Subtype.ext (Complex.cpow_nat_inv_pow _ (NeZero.ne m))

/-- The radial contraction `z ↦ s z` of the disc of radius `r` about `0`, for `s ∈ [0, 1]`. It
commutes with the rotations (`TauCeti.rootsOfUnityBall.scale_smul`), so it is an equivariant
contraction of the disc to its centre. -/
def scale (s : unitInterval) (z : rootsOfUnityBall m r) : rootsOfUnityBall m r :=
  ⟨((s : ℝ) : ℂ) * z, by
    rw [mem_rootsOfUnityBall, norm_mul, Complex.norm_of_nonneg s.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt
      (mem_rootsOfUnityBall.1 z.property)⟩

@[simp]
theorem coe_scale (s : unitInterval) (z : rootsOfUnityBall m r) :
    (scale s z : ℂ) = ((s : ℝ) : ℂ) * z :=
  (rfl)

@[simp]
theorem scale_one (z : rootsOfUnityBall m r) : scale 1 z = z :=
  Subtype.ext (by simp)

/-- The radial contraction commutes with the rotations. -/
@[simp]
theorem scale_smul (s : unitInterval) (ζ : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) :
    scale s (ζ • z) = ζ • scale s z :=
  Subtype.ext (by simp [rootsOfUnity.smul_eq_mul, mul_left_comm])

/-- The radial contraction is jointly continuous in the scaling factor and the point. -/
theorem continuous_scale :
    Continuous fun p : unitInterval × rootsOfUnityBall m r ↦ scale p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

end rootsOfUnityBall

open Complex in
/-- **A holomorphic branch of the `m`-th root.** For a nonzero point `z₀` of the disc of
radius `r`, the branch `t ↦ exp (log z₀ + (1 / m) log (t / z₀ ^ m))` of the `m`-th root
(`Complex.exp_log_add_inv_mul_log_div_pow`) maps the disc of radius `r ^ m` into the disc of
radius `r`; at `t = 0` it takes the value `z₀`. -/
theorem exp_log_add_inv_mul_log_div_pow_mem_rootsOfUnityBall {r : ℝ} {z₀ : rootsOfUnityBall m r}
    (hz₀ : (z₀ : ℂ) ≠ 0) (t : Metric.ball (0 : ℂ) (r ^ m)) :
    exp (log z₀ + (m : ℂ)⁻¹ * log (t / (z₀ : ℂ) ^ m)) ∈ rootsOfUnityBall m r := by
  have hr : 0 ≤ r := (rootsOfUnityBall.radius_pos z₀).le
  by_cases ht : (t : ℂ) = 0
  · simp only [ht, zero_div, log_zero, mul_zero, add_zero, exp_log hz₀]
    exact z₀.property
  · rw [mem_rootsOfUnityBall, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr (NeZero.ne m),
      ← norm_pow, exp_log_add_inv_mul_log_div_pow hz₀ ht, ← mem_ball_zero_iff]
    exact t.property

/-- For `0 ≤ r`, the orbit space of the disc of radius `r` about `0` under the `m`-th roots of
unity is homeomorphic to the disc of radius `r ^ m`, by sending the orbit of `u` to `u ^ m`. -/
noncomputable def rootsOfUnityBallQuotientHomeomorph {r : ℝ} (hr : 0 ≤ r) :
    orbitRel.Quotient (rootsOfUnity m ℂ) (rootsOfUnityBall m r) ≃ₜ Metric.ball (0 : ℂ) (r ^ m) :=
  (SubMulAction.rootsOfUnityQuotientHomeomorph (rootsOfUnityBall m r)).trans
    (Homeomorph.setCongr (by rw [coe_rootsOfUnityBall]; exact image_pow_ball hr))

@[simp]
theorem coe_rootsOfUnityBallQuotientHomeomorph_mk {r : ℝ} (hr : 0 ≤ r)
    (u : rootsOfUnityBall m r) :
    (rootsOfUnityBallQuotientHomeomorph hr (Quotient.mk _ u) : ℂ) = (u : ℂ) ^ m := by
  simp only [rootsOfUnityBallQuotientHomeomorph, Homeomorph.trans_apply,
    Homeomorph.setCongr_apply, SubMulAction.coe_rootsOfUnityQuotientHomeomorph_mk]

omit [NeZero m] in
/-- For `m ≥ 2`, the `m`-th roots of unity act freely exactly on the nonzero complex numbers:
the centre `0` is the only point with a nontrivial stabilizer. -/
theorem freeLocus_rootsOfUnity (hm : 1 < m) :
    (freeLocus (rootsOfUnity m ℂ) ℂ : Set ℂ) = {0}ᶜ := by
  ext u
  simp only [SetLike.mem_coe, mem_freeLocus, mem_compl_iff, mem_singleton_iff]
  refine ⟨fun hu h ↦ ?_, stabilizer_rootsOfUnity_of_ne_zero⟩
  have : NeZero m := ⟨by omega⟩
  have : Nontrivial (rootsOfUnity m ℂ) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rwa [Complex.card_rootsOfUnity])
  rw [h, stabilizer_rootsOfUnity_zero] at hu
  exact top_ne_bot hu

variable {r : ℝ}

/-- The rotations act freely on the disc away from its centre. -/
theorem stabilizer_rootsOfUnityBall_of_coe_ne_zero {u : rootsOfUnityBall m r} (hu : (u : ℂ) ≠ 0) :
    stabilizer (rootsOfUnity m ℂ) u = ⊥ := by
  rw [SubMulAction.stabilizer_of_subMul, stabilizer_rootsOfUnity_of_ne_zero hu]

/-- Every rotation fixes the centre of the disc. -/
theorem smul_rootsOfUnityBall_of_coe_eq_zero {u : rootsOfUnityBall m r} (hu : (u : ℂ) = 0)
    (ζ : rootsOfUnity m ℂ) : ζ • u = u := by
  ext
  rw [SubMulAction.val_smul, hu, rootsOfUnity.smul_eq_mul, mul_zero]

/-- The rotations act faithfully on a disc of positive radius: a rotation fixing the nonzero point
`r / 2` is the identity. -/
theorem faithfulSMul_rootsOfUnityBall (hr : 0 < r) :
    FaithfulSMul (rootsOfUnity m ℂ) (rootsOfUnityBall m r) := by
  refine faithfulSMul_iff.2 fun ζ hζ ↦ ?_
  let u : rootsOfUnityBall m r := ⟨(r / 2 : ℝ), by
    rw [mem_rootsOfUnityBall, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith⟩
  have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  simpa [stabilizer_rootsOfUnityBall_of_coe_ne_zero hu] using
    (mem_stabilizer_iff.2 (hζ u) : ζ ∈ stabilizer (rootsOfUnity m ℂ) u)

end TauCeti
