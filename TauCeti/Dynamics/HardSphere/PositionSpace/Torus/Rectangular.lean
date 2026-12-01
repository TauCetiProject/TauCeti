/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# The lattice torus of `2ℤ × ℤ`

The lattice `2ℤ × ℤ` of the Euclidean plane (`TauCeti.HardSphere.twoZTimesZ`) is the `ℤ`-span of
`(2, 0)` and `(0, 1)`. Its lattice torus is a flat torus that is not the unit torus:

* its covolume is `2`, so the torus has total mass `2`
  (`TauCeti.HardSphere.covolume_twoZTimesZ`, `TauCeti.HardSphere.volume_univ_twoZTimesZ`);
* its shortest nonzero vector is `(0, 1)`, so its first successive minimum is `1` and its
  injectivity radius is `1/2` (`TauCeti.HardSphere.successiveMin_twoZTimesZ`,
  `TauCeti.HardSphere.radius_twoZTimesZ`);
* the class of the ball `B(0, 1/4)` has the Lebesgue volume `π/16` of the ball, while the
  measure normalised to total mass `1` gives it `π/32`
  (`TauCeti.HardSphere.volume_image_mk_ball_twoZTimesZ`,
  `TauCeti.HardSphere.normalized_volume_image_mk_ball_twoZTimesZ`). So the normalised measure
  violates the local measure axiom `FlatPositionSpace.volume_image_cover` of a flat position space
  (`TauCeti.HardSphere.normalized_volume_image_mk_ball_twoZTimesZ_ne`): the torus measure is the
  lattice Haar measure, not a probability measure.
-/

public noncomputable section

open Metric Module Set MeasureTheory
open scoped ENNReal Real

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The basis `(2, 0)`, `(0, 1)` of the Euclidean plane. -/
def twoZTimesZBasis : Basis (Fin 2) ℝ E[2] :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul (w := ![2, 1])
    (by intro i; fin_cases i <;> simp)

/-- The lattice `2ℤ × ℤ` of the Euclidean plane: the `ℤ`-span of `(2, 0)` and `(0, 1)`. -/
def twoZTimesZ : Submodule ℤ E[2] :=
  Submodule.span ℤ (range twoZTimesZBasis)

instance instDiscreteTopologyTwoZTimesZ : DiscreteTopology twoZTimesZ :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (range twoZTimesZBasis)))

instance instIsZLatticeTwoZTimesZ : IsZLattice ℝ twoZTimesZ :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (range twoZTimesZBasis)))

/-- A vector of the plane lies in `2ℤ × ℤ` exactly when its first coordinate is an even integer
and its second coordinate is an integer. -/
theorem mem_twoZTimesZ_iff {x : E[2]} :
    x ∈ twoZTimesZ ↔ (∃ k : ℤ, x 0 = 2 * k) ∧ ∃ k : ℤ, x 1 = k := by
  rw [twoZTimesZ, Basis.mem_span_iff_repr_mem, Fin.forall_fin_two]
  simp only [twoZTimesZBasis, Basis.repr_isUnitSMul, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Units.smul_def,
    smul_eq_mul, Units.val_inv_eq_inv_val, IsUnit.unit_spec, inv_one, one_mul, algebraMap_int_eq,
    eq_intCast, Set.mem_range]
  refine and_congr ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  · rw [hk]
    ring
  · rw [hk]
    ring

/-- The lattice `2ℤ × ℤ` has covolume `2`. -/
@[simp]
theorem covolume_twoZTimesZ : ZLattice.covolume twoZTimesZ volume = 2 := by
  rw [twoZTimesZ, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain twoZTimesZBasis volume),
    ZSpan.measureReal_fundamentalDomain _ _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    OrthonormalBasis.volume_real_fundamentalDomain, twoZTimesZBasis, Basis.det_isUnitSMul]
  simp [Fin.prod_univ_two]

/-- The lattice torus of `2ℤ × ℤ` has total mass `2`. -/
@[simp]
theorem volume_univ_twoZTimesZ : volume (univ : Set (LatticeTorus twoZTimesZ)) = 2 := by
  rw [LatticeTorus.volume_univ, covolume_twoZTimesZ, ENNReal.ofReal_ofNat]

/-- The vector `(0, 1)` lies in `2ℤ × ℤ`. -/
theorem single_one_mem_twoZTimesZ : EuclideanSpace.single 1 (1 : ℝ) ∈ twoZTimesZ :=
  mem_twoZTimesZ_iff.2 ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- A nonzero vector of `2ℤ × ℤ` has norm at least one. -/
theorem one_le_norm_of_mem_twoZTimesZ {x : E[2]} (hx : x ∈ twoZTimesZ) (hx0 : x ≠ 0) :
    1 ≤ ‖x‖ := by
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := mem_twoZTimesZ_iff.1 hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx0 (PiLp.ext h)
  refine le_trans ?_ (PiLp.norm_apply_le x i)
  rw [Real.norm_eq_abs]
  fin_cases i
  · have hk0 : k ≠ 0 := by rintro rfl; exact hi (by simpa using hk)
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    simp only [Fin.zero_eta, Fin.isValue] at hk ⊢
    rw [hk, abs_mul]
    norm_num
    linarith
  · have hm0 : m ≠ 0 := by rintro rfl; exact hi (by simpa using hm)
    simp only [Fin.mk_one, Fin.isValue] at hm ⊢
    rw [hm]
    exact_mod_cast Int.one_le_abs hm0

/-- The first successive minimum of `2ℤ × ℤ` for the closed unit ball is `1`, attained at
`(0, 1)`. -/
theorem successiveMin_twoZTimesZ (h : 0 < finrank ℝ E[2]) :
    ZLattice.successiveMin twoZTimesZ (ConvexBody.closedUnitBall E[2]) ⟨0, h⟩ = 1 := by
  refine le_antisymm ?_ (ZLattice.le_firstMinimum_of_forall_le_norm twoZTimesZ h
    fun _ hx hx0 ↦ one_le_norm_of_mem_twoZTimesZ hx hx0)
  simpa using ZLattice.firstMinimum_le_norm twoZTimesZ h single_one_mem_twoZTimesZ
    (by simp)

/-- The injectivity radius of the lattice torus of `2ℤ × ℤ` is `1/2`. -/
theorem injectivityRadius_twoZTimesZ :
    LatticeTorus.injectivityRadius twoZTimesZ = ENNReal.ofReal (1 / 2) := by
  have h : 0 < finrank ℝ E[2] := by simp
  rw [LatticeTorus.injectivityRadius_eq_of_finrank_pos _ h, successiveMin_twoZTimesZ h]

/-- The position-space radius of the lattice torus of `2ℤ × ℤ` is `1/2`. -/
theorem radius_twoZTimesZ :
    FlatPositionSpace.radius 2 (LatticeTorus twoZTimesZ) = ENNReal.ofReal (1 / 2) := by
  rw [LatticeTorus.radius_eq, injectivityRadius_twoZTimesZ]

/-- The covering map of the lattice torus of `2ℤ × ℤ` is injective on the ball `B(0, 1/2)`. -/
theorem injOn_mk_ball_twoZTimesZ :
    InjOn (LatticeTorus.mk twoZTimesZ) (ball (0 : E[2]) (1 / 2)) := by
  refine (LatticeTorus.injOn_mk twoZTimesZ).mono fun a ha ↦ ?_
  rw [mem_ofPred_eq, injectivityRadius_twoZTimesZ]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (mem_ball_zero_iff.1 ha)

/-- In the lattice torus of `2ℤ × ℤ` the class of the ball `B(0, 1/4)` has the Lebesgue volume
`π/16` of the ball. -/
theorem volume_image_mk_ball_twoZTimesZ :
    volume (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) =
      ENNReal.ofReal (π / 16) := by
  rw [LatticeTorus.volume_image_mk _ measurableSet_ball
    (injOn_mk_ball_twoZTimesZ.mono (ball_subset_ball (by norm_num))),
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The measure of the lattice torus of `2ℤ × ℤ` normalised to total mass one gives the class of
the ball `B(0, 1/4)` the mass `π/32`. -/
theorem normalized_volume_image_mk_ball_twoZTimesZ :
    ((volume (univ : Set (LatticeTorus twoZTimesZ)))⁻¹ • volume)
        (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) =
      ENNReal.ofReal (π / 32) := by
  rw [smul_apply, volume_image_mk_ball_twoZTimesZ, volume_univ_twoZTimesZ, smul_eq_mul,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The measure of the lattice torus of `2ℤ × ℤ` normalised to total mass one violates the local
measure axiom of a flat position space: the class of the ball `B(0, 1/4)`, on which the covering
map is injective, does not get the Lebesgue volume of the ball. -/
theorem normalized_volume_image_mk_ball_twoZTimesZ_ne :
    ((volume (univ : Set (LatticeTorus twoZTimesZ)))⁻¹ • volume)
        (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) ≠
      volume (ball (0 : E[2]) (1 / 4)) := by
  rw [normalized_volume_image_mk_ball_twoZTimesZ, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity), Ne,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

end TauCeti.HardSphere
