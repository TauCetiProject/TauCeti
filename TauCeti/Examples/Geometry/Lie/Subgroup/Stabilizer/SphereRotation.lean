/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
public import TauCeti.Geometry.Lie.Subgroup.Stabilizer
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Checks: stabilizers and orbit maps of the rotations of `S²` about an axis

Let a Lie group `G` act smoothly on a manifold `M`. The stabilizer `G_x` of a point `x` is an
embedded Lie subgroup whose Lie algebra is the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`
(`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`), and the orbit map `g ↦ g • x` has constant
rank `dim 𝔤 - dim 𝔤_x` (`TauCeti.finrank_range_mfderiv_smul_const_add_finrank_isotropy`). This
file computes all of these for the simplest action with both fixed points and free orbits.

The circle `S¹ = ℝ / 2πℤ`, written multiplicatively as a Lie group, acts on the unit sphere
`S² ⊆ ℝ³` by rotating about the first coordinate axis: the angle `θ` fixes the coordinate `x₀`
and turns the point `x₁ + i x₂` of the plane `⟨e₁, e₂⟩` by `e^{iθ}`
(`TauCeti.Examples.SphereRotation.coe_smul`). The axis meets the sphere in the two **poles**
`±e₀` (`TauCeti.Examples.SphereRotation.poles`), the points with `x₁ = x₂ = 0`.

* **Stabilizers.** A rotation by `θ` fixes `x` exactly when `θ` is the identity angle or `x` is
  a pole (`TauCeti.Examples.SphereRotation.smul_eq_self_iff`). So the stabilizer of a pole is the
  whole circle, and every other point has trivial stabilizer
  (`TauCeti.Examples.SphereRotation.stabilizer_eq_top_iff`,
  `TauCeti.Examples.SphereRotation.stabilizer_eq_bot_iff`).
* **Isotropy algebras.** The Lie algebra of the circle is the line `ℝ`. At a pole the isotropy
  algebra is all of `ℝ`, and so is the Lie algebra of the stabilizer; elsewhere both are zero
  (`TauCeti.Examples.SphereRotation.isotropy_eq_top_iff`,
  `TauCeti.Examples.SphereRotation.isotropy_eq_bot_iff`,
  `TauCeti.Examples.SphereRotation.finrank_lieSubalgebraOfSubgroup_stabilizer_of_mem_poles`,
  `TauCeti.Examples.SphereRotation.finrank_lieSubalgebraOfSubgroup_stabilizer_of_notMem_poles`).
* **Orbit maps.** At every point `g` of the circle, the differential of the orbit map of a pole
  has rank `0`, and that of every other point has rank `1`
  (`TauCeti.Examples.SphereRotation.finrank_range_mfderiv_smul_const_of_mem_poles`,
  `TauCeti.Examples.SphereRotation.finrank_range_mfderiv_smul_const_of_notMem_poles`). So the
  rank is constant along each orbit but not on the sphere.
* **The global isotropy.** The kernel of the action is trivial
  (`TauCeti.Examples.SphereRotation.iInf_stabilizer_eq_bot`), and the intersection of all
  isotropy algebras, the Lie algebra `{ξ | ξ_M = 0 on all of S²}` of that kernel, is zero
  (`TauCeti.Examples.SphereRotation.iInf_isotropy_eq_bot`). It is strictly smaller than the
  isotropy algebra at a pole (`TauCeti.Examples.SphereRotation.iInf_isotropy_lt_isotropy`), so
  it cannot replace the pointwise isotropy algebras.

The rotation by a unit complex number `w` is the map
`TauCeti.Examples.SphereRotation.axisRotate w`, and the circle acts through
`AddCircle.toCircle : ℝ / 2πℤ → S¹ ⊆ ℂ`, which sends `θ` to `e^{iθ}`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 23.2 (stabilizers, isotropy algebras and orbits of a Lie group action).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in Mathematics
  218, Springer, 2013, Chapters 7 and 20 (the equivariant rank theorem and infinitesimal
  generators).
-/

public section

noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti.Examples.SphereRotation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField finrank_real_complex_fact'

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The circle `ℝ / 2πℤ`, written multiplicatively as a Lie group. -/
local notation "𝕋" => Multiplicative (AddCircle (2 * Real.pi))

local instance factFinrankEuclideanSpace : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩

/-! ### The rotations about the first axis -/

/-- The rotation of `ℝ³` about the first coordinate axis by the complex number `w`: it fixes the
coordinate `x₀` and multiplies the point `x₁ + i x₂` of the plane `⟨e₁, e₂⟩` by `w`. -/
def axisRotate (w : ℂ) (x : ℝ³) : ℝ³ :=
  !₂[x 0, w.re * x 1 - w.im * x 2, w.im * x 1 + w.re * x 2]

/-- The rotation fixes the coordinate `x₀`. -/
@[simp]
theorem axisRotate_apply_zero (w : ℂ) (x : ℝ³) : axisRotate w x 0 = x 0 := by
  simp [axisRotate]

/-- The coordinate `x₁` of a rotated point is the real part of `w (x₁ + i x₂)`. -/
@[simp]
theorem axisRotate_apply_one (w : ℂ) (x : ℝ³) :
    axisRotate w x 1 = w.re * x 1 - w.im * x 2 := by
  simp [axisRotate]

/-- The coordinate `x₂` of a rotated point is the imaginary part of `w (x₁ + i x₂)`. -/
@[simp]
theorem axisRotate_apply_two (w : ℂ) (x : ℝ³) :
    axisRotate w x 2 = w.im * x 1 + w.re * x 2 := by
  simp [axisRotate]

/-- The rotation by `1` is the identity. -/
@[simp]
theorem axisRotate_one (x : ℝ³) : axisRotate 1 x = x := by
  ext i
  fin_cases i <;> simp

/-- Rotations compose by multiplying their complex numbers. -/
theorem axisRotate_mul (w w' : ℂ) (x : ℝ³) :
    axisRotate (w * w') x = axisRotate w (axisRotate w' x) := by
  ext i
  fin_cases i <;> simp <;> ring

/-- A rotation by a unit complex number preserves the norm. -/
theorem norm_axisRotate {w : ℂ} (hw : ‖w‖ = 1) (x : ℝ³) : ‖axisRotate w x‖ = ‖x‖ := by
  have hw' : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq, hw, one_pow]
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    axisRotate_apply_zero, axisRotate_apply_one, axisRotate_apply_two]
  congr 1
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * hw'

/-- A rotation fixes `x` exactly when its complex number fixes the point `x₁ + i x₂`. -/
theorem axisRotate_eq_self_iff {w : ℂ} {x : ℝ³} :
    axisRotate w x = x ↔ w * ⟨x 1, x 2⟩ = ⟨x 1, x 2⟩ := by
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im]
  constructor
  · intro h
    exact ⟨(axisRotate_apply_one w x).symm.trans congr($h 1),
      by linarith [(axisRotate_apply_two w x).symm.trans congr($h 2)]⟩
  · rintro ⟨h₁, h₂⟩
    ext i
    fin_cases i <;> simp <;> linarith

/-- The rotation `(w, x) ↦ axisRotate w x` is jointly smooth. -/
theorem contDiff_axisRotate {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℂ × ℝ³ ↦ axisRotate p.1 p.2 := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hx (j : Fin 3) : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.2 j :=
    (contDiff_piLp_apply (p := 2)).comp contDiff_snd
  have hre : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ n fun p : ℂ × ℝ³ ↦ p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  fin_cases i
  · simpa using hx 0
  · simpa using (hre.mul (hx 1)).sub (him.mul (hx 2))
  · simpa using (him.mul (hx 1)).add (hre.mul (hx 2))

/-! ### The action of the circle on the sphere -/

/-- The circle `ℝ / 2πℤ` acts on the unit sphere of `ℝ³` by rotating about the first axis: the
angle `θ` acts as `axisRotate (e^{iθ})`. -/
local instance circleSMul : SMul 𝕋 (sphere (0 : ℝ³) 1) where
  smul θ x := ⟨axisRotate (AddCircle.toCircle θ.toAdd : ℂ) x, by
    rw [mem_sphere_zero_iff_norm, norm_axisRotate (Circle.norm_coe _),
      ← mem_sphere_zero_iff_norm]
    exact x.property⟩

/-- The angle `θ` acts on the sphere as the rotation by `e^{iθ}` about the first axis. -/
theorem coe_smul (θ : 𝕋) (x : sphere (0 : ℝ³) 1) :
    ((θ • x : sphere (0 : ℝ³) 1) : ℝ³) = axisRotate (AddCircle.toCircle θ.toAdd : ℂ) x :=
  (rfl)

/-- The rotations about the first axis form an action of the circle on the sphere. -/
local instance circleMulAction : MulAction 𝕋 (sphere (0 : ℝ³) 1) where
  one_smul x := Subtype.ext <| by
    rw [coe_smul, toAdd_one, AddCircle.toCircle_zero, Circle.coe_one, axisRotate_one]
  mul_smul θ θ' x := Subtype.ext <| by
    rw [coe_smul, coe_smul, coe_smul, toAdd_mul, AddCircle.toCircle_add, Circle.coe_mul,
      axisRotate_mul]

/-- The rotation `(θ, x) ↦ θ • x` of the sphere is jointly smooth. -/
local instance circleContMDiffSMul : ContMDiffSMul 𝓘(ℝ) (𝓡 2) ∞ 𝕋 (sphere (0 : ℝ³) 1) where
  contMDiff_smul := by
    have hθ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : 𝕋 ↦ (AddCircle.toCircle θ.toAdd : ℂ) :=
      contMDiff_coe_sphere.comp
        ((AddCircle.contMDiff_toCircle _ _).comp Multiplicative.contMDiff_toAdd)
    refine ((contDiff_axisRotate.contMDiff.comp ((hθ.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere fun p ↦ ?_).congr
        fun p ↦ Subtype.ext (coe_smul p.1 p.2)
    simp only [Function.comp_apply, ← coe_smul p.1 p.2]
    exact (p.1 • p.2).property

/-! ### The poles -/

/-- The **poles** `±e₀` of the sphere, where it meets the axis of rotation. -/
def poles : Set (sphere (0 : ℝ³) 1) :=
  {x | (x : ℝ³) = EuclideanSpace.single 0 1 ∨ (x : ℝ³) = -EuclideanSpace.single 0 1}

/-- A point of the sphere is a pole exactly when its coordinates `x₁` and `x₂` vanish. -/
theorem mem_poles_iff {x : sphere (0 : ℝ³) 1} :
    x ∈ poles ↔ (x : ℝ³) 1 = 0 ∧ (x : ℝ³) 2 = 0 := by
  constructor
  · rintro (h | h) <;> simp [h]
  · rintro ⟨h₁, h₂⟩
    -- On the unit sphere, `x₁ = x₂ = 0` forces `x₀² = 1`.
    have hx : (x : ℝ³) 0 ^ 2 = 1 ^ 2 := by
      have h := EuclideanSpace.norm_eq (x : ℝ³)
      rw [norm_eq_of_mem_sphere x, Fin.sum_univ_three, h₁, h₂] at h
      simpa [Real.sqrt_eq_one] using h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with h₀ | h₀
    · left
      ext i
      fin_cases i <;> simp [h₀, h₁, h₂]
    · right
      ext i
      fin_cases i <;> simp [h₀, h₁, h₂]

/-- The point `e₁` of the sphere, on the equator. -/
private def equatorPoint : sphere (0 : ℝ³) 1 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- The point `e₁` is not a pole. -/
private theorem equatorPoint_notMem_poles : equatorPoint ∉ poles := by
  simp [mem_poles_iff, equatorPoint]

/-! ### Stabilizers -/

/-- The angle `π` is not the identity of the circle. -/
private theorem ofAdd_pi_ne_one :
    (Multiplicative.ofAdd (Real.pi : AddCircle (2 * Real.pi))) ≠ 1 := by
  -- Both `π` and `0` lie in the fundamental interval `[0, 2π)`, where the projection is injective.
  rw [Ne, ofAdd_eq_one, ← AddCircle.coe_zero (p := 2 * Real.pi),
    AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
      ⟨le_rfl, by linarith [Real.pi_pos]⟩]
  exact Real.pi_ne_zero

/-- **The rotation by `θ` fixes `x` exactly when `θ` is the identity or `x` is a pole.** -/
theorem smul_eq_self_iff {θ : 𝕋} {x : sphere (0 : ℝ³) 1} : θ • x = x ↔ θ = 1 ∨ x ∈ poles := by
  rw [← Subtype.coe_inj, coe_smul, axisRotate_eq_self_iff, mem_poles_iff]
  by_cases hx : ((x : ℝ³) 1 = 0 ∧ (x : ℝ³) 2 = 0)
  · simp [hx, Complex.ext_iff]
  · have hz : (⟨(x : ℝ³) 1, (x : ℝ³) 2⟩ : ℂ) ≠ 0 := fun h ↦
      hx ⟨congr_arg Complex.re h, congr_arg Complex.im h⟩
    rw [mul_eq_right₀ hz, Circle.coe_eq_one, ← AddCircle.toCircle_zero,
      (AddCircle.injective_toCircle Real.two_pi_pos.ne').eq_iff, toAdd_eq_zero]
    simp [hx]

/-- **The stabilizer of a point is the whole circle exactly at the poles.** -/
theorem stabilizer_eq_top_iff {x : sphere (0 : ℝ³) 1} :
    MulAction.stabilizer 𝕋 x = ⊤ ↔ x ∈ poles := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hπ := (Subgroup.eq_top_iff' _).1 h (.ofAdd (Real.pi : AddCircle (2 * Real.pi)))
    rw [MulAction.mem_stabilizer_iff, smul_eq_self_iff] at hπ
    exact hπ.resolve_left ofAdd_pi_ne_one
  · exact (Subgroup.eq_top_iff' _).2 fun θ ↦ smul_eq_self_iff.2 (.inr hx)

/-- **Every point other than the poles has trivial stabilizer.** -/
theorem stabilizer_eq_bot_iff {x : sphere (0 : ℝ³) 1} :
    MulAction.stabilizer 𝕋 x = ⊥ ↔ x ∉ poles := by
  refine ⟨fun h hx ↦ ?_, fun hx ↦ ?_⟩
  · have hπ : Multiplicative.ofAdd (Real.pi : AddCircle (2 * Real.pi)) ∈
        MulAction.stabilizer 𝕋 x := by
      rw [stabilizer_eq_top_iff.2 hx]
      exact Subgroup.mem_top _
    rw [h, Subgroup.mem_bot] at hπ
    exact ofAdd_pi_ne_one hπ
  · exact (Subgroup.eq_bot_iff_forall _).2 fun θ hθ ↦
      (smul_eq_self_iff.1 (MulAction.mem_stabilizer_iff.1 hθ)).resolve_right hx

/-- **The action is effective**: the kernel of the action, the intersection of all stabilizers,
is trivial. -/
theorem iInf_stabilizer_eq_bot : ⨅ x : sphere (0 : ℝ³) 1, MulAction.stabilizer 𝕋 x = ⊥ :=
  eq_bot_mono (iInf_le _ equatorPoint) (stabilizer_eq_bot_iff.2 equatorPoint_notMem_poles)

/-! ### Isotropy algebras and the ranks of the orbit maps -/

/-- The Lie algebra of the circle is a line. -/
theorem finrank_groupLieAlgebra : finrank ℝ (GroupLieAlgebra 𝓘(ℝ) 𝕋) = 1 :=
  (finrank_tangentSpace (1 : 𝕋)).trans (finrank_self ℝ)

/-- **The orbit map of a pole has rank `0`** at every point of the circle: it is constant. -/
theorem finrank_range_mfderiv_smul_const_of_mem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles)
    (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) = 0 := by
  have hconst : (fun h : 𝕋 ↦ h • x) = fun _ ↦ x :=
    funext fun h ↦ smul_eq_self_iff.2 (.inr hx)
  rw [hconst, mfderiv_const]
  exact Submodule.finrank_eq_zero.2 (LinearMap.range_eq_bot.2 rfl)

/-- A Lie subalgebra of the Lie algebra of the circle has the dimension of its underlying
subspace; the two carry the same module structure. -/
private theorem finrank_lieSubalgebra (K : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ) 𝕋)) :
    finrank ℝ K = finrank ℝ K.toSubmodule :=
  (rfl)

/-- The ranks of the orbit map and the isotropy algebra add up to the dimension `1` of the
circle. -/
private theorem finrank_range_mfderiv_add_finrank_isotropy (x : sphere (0 : ℝ³) 1) (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) +
        finrank ℝ ((InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2)
          (sphere (0 : ℝ³) 1)).isotropy x) = 1 := by
  rw [finrank_range_mfderiv_smul_const_add_finrank_isotropy, finrank_groupLieAlgebra]

/-- The isotropy algebra of every point other than the poles is zero. -/
theorem isotropy_eq_bot_of_notMem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∉ poles) :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ :=
  Lie.isotropy_eq_bot_of_stabilizer_eq_bot (stabilizer_eq_bot_iff.2 hx)

/-- **The orbit map of a point other than the poles has rank `1`** at every point of the circle:
it is an immersion. -/
theorem finrank_range_mfderiv_smul_const_of_notMem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∉ poles) (g : 𝕋) :
    finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) (𝓡 2) (fun h : 𝕋 ↦ h • x) g).toLinearMap) = 1 := by
  have h := finrank_range_mfderiv_add_finrank_isotropy x g
  rwa [isotropy_eq_bot_of_notMem_poles hx, finrank_lieSubalgebra,
    LieSubalgebra.bot_toSubmodule, finrank_bot, add_zero] at h

/-- The isotropy algebra of a pole is the whole Lie algebra `ℝ` of the circle. -/
theorem isotropy_eq_top_of_mem_poles {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles) :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊤ := by
  have h := finrank_range_mfderiv_add_finrank_isotropy x 1
  rw [finrank_range_mfderiv_smul_const_of_mem_poles hx, zero_add,
    finrank_lieSubalgebra] at h
  rw [← LieSubalgebra.toSubmodule_eq_top]
  exact Submodule.eq_top_of_finrank_eq (h.trans finrank_groupLieAlgebra.symm)

/-- **The isotropy algebra of a point is the whole Lie algebra `ℝ` exactly at the poles.** -/
theorem isotropy_eq_top_iff {x : sphere (0 : ℝ³) 1} :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊤ ↔
      x ∈ poles := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, isotropy_eq_top_of_mem_poles⟩
  have h₁ := finrank_range_mfderiv_add_finrank_isotropy x 1
  rw [finrank_range_mfderiv_smul_const_of_notMem_poles hx, h, finrank_lieSubalgebra,
    LieSubalgebra.top_toSubmodule, finrank_top, finrank_groupLieAlgebra] at h₁
  exact absurd h₁ (by norm_num)

/-- **The isotropy algebra of a point is zero exactly away from the poles.** -/
theorem isotropy_eq_bot_iff {x : sphere (0 : ℝ³) 1} :
    (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ ↔
      x ∉ poles := by
  refine ⟨fun h hx ↦ ?_, isotropy_eq_bot_of_notMem_poles⟩
  have h₁ := finrank_range_mfderiv_add_finrank_isotropy x 1
  rw [finrank_range_mfderiv_smul_const_of_mem_poles hx, h, finrank_lieSubalgebra,
    LieSubalgebra.bot_toSubmodule, finrank_bot] at h₁
  exact absurd h₁ (by norm_num)

/-- **The Lie algebra of the stabilizer of a pole is the line `ℝ`.** -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_of_mem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∈ poles) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ)) (MulAction.stabilizer 𝕋 x)) = 1 := by
  rw [Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := 𝓡 2)
    BoundarylessManifold.isInteriorPoint, isotropy_eq_top_of_mem_poles hx,
    finrank_lieSubalgebra, LieSubalgebra.top_toSubmodule, finrank_top,
    finrank_groupLieAlgebra]

/-- **The Lie algebra of the stabilizer of a point other than the poles is zero.** -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer_of_notMem_poles {x : sphere (0 : ℝ³) 1}
    (hx : x ∉ poles) :
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ)) (MulAction.stabilizer 𝕋 x)) = 0 := by
  rw [Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := 𝓡 2)
    BoundarylessManifold.isInteriorPoint, isotropy_eq_bot_of_notMem_poles hx,
    finrank_lieSubalgebra, LieSubalgebra.bot_toSubmodule, finrank_bot]

/-- **The global isotropy algebra vanishes.** The Lie algebra elements `ξ` with `ξ_M = 0` on all
of the sphere, the Lie algebra of the kernel of the action, form the zero subalgebra. -/
theorem iInf_isotropy_eq_bot :
    ⨅ x : sphere (0 : ℝ³) 1,
      (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x = ⊥ :=
  eq_bot_mono (iInf_le _ equatorPoint) (isotropy_eq_bot_of_notMem_poles equatorPoint_notMem_poles)

/-- **The global isotropy algebra misses the isotropy at the poles**: it is strictly smaller than
the isotropy algebra of a pole. -/
theorem iInf_isotropy_lt_isotropy {x : sphere (0 : ℝ³) 1} (hx : x ∈ poles) :
    ⨅ y : sphere (0 : ℝ³) 1,
        (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy y <
      (InfinitesimalAction.fundamental 𝓘(ℝ) 𝕋 (𝓡 2) (sphere (0 : ℝ³) 1)).isotropy x := by
  rw [iInf_isotropy_eq_bot, isotropy_eq_top_of_mem_poles hx, bot_lt_iff_ne_bot]
  intro h
  have h₁ :=
    congr_arg (fun K : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ) 𝕋) ↦ finrank ℝ K.toSubmodule) h
  simp only [LieSubalgebra.top_toSubmodule, LieSubalgebra.bot_toSubmodule, finrank_top,
    finrank_bot, finrank_groupLieAlgebra] at h₁
  exact one_ne_zero h₁

end TauCeti.Examples.SphereRotation
