/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level

import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Checks: the level data of the circle acting on `ℂ`

Let the unit circle `S¹ = Circle ⊆ ℂ` act on `ℂ` by multiplication, `g • z = g z`, preserving the
symplectic form `ω = Im ⟪·, ·⟫_ℂ = dx ∧ dy` (`TauCeti.imInnerSymplecticForm`). Its group-level
moment map is `μ(z) = -½ |z|² ψ₀` (`TauCeti.Examples.CircleLevel.isEquivariantMomentMap`, the
case `E = ℂ` of `TauCeti.hamiltonianTorusData_circle`), where `ψ₀(ξ) = Im (ι_* ξ)` is the
functional on the Lie algebra of the circle that takes the value `1` on the generator of
`t ↦ exp (t i)` (`TauCeti.imCircleLieAlgebra`). This file checks the shared level data of
symplectic reduction on the level `S = μ⁻¹(c)` at `c = -½ ψ₀`, the smallest example in which all
of it is visible.

* **The level is the unit circle.** `μ(z) = c` exactly when `|z| = 1`
  (`TauCeti.Examples.CircleLevel.momentMap_eq_c₀_iff`, from
  `TauCeti.mem_levelSubMulAction_circle_iff`), so the inclusion `i : S¹ → ℂ` parametrizes the
  level (`TauCeti.Examples.CircleLevel.range_inclusion`).
* **The level is an orbit.** The fundamental vector field of `ξ` is `z ↦ ψ₀(ξ) i z`
  (`TauCeti.InfinitesimalAction.fundamental_circle_apply`), so the orbit tangent space `𝔤 · z` is
  the real span of `i z` (`TauCeti.InfinitesimalAction.orbitTangent_fundamental_circle`), a line
  for `z ≠ 0`. There it is the kernel of `dμ_z`
  (`TauCeti.Examples.CircleLevel.ker_differential_eq_orbitTangent`, an instance of
  `TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_eq_orbitTangent`). At a point `p` of the
  circle, `ker dμ_p` is the tangent image `T_p S = di_p(T_p S¹)` of the level
  (`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`, from
  `TauCeti.SmoothTwoForm.IsMomentMap.differential_mfderiv_eq_zero`), so `T_x S = 𝔤 · x`.
* **The form vanishes on the level.** The circle is commutative, so `𝔤_c = 𝔤`
  (`TauCeti.lieAnnihilator_eq_top`) and `T_x S = 𝔤_c · x`
  (`TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`). The null directions
  `T_x S ∩ (T_x S)^ω` of `ω` on the level are therefore all of `T_x S`
  (`TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`), and the kernel of
  `i^* ω` at every point is the whole tangent space
  (`TauCeti.Examples.CircleLevel.ker_bilinFormAt_mpullback_inclusion`), whose image in `ℂ` is
  `𝔤_c · x` (`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion_eq_map_lieAnnihilator`). So
  `i^* ω = 0` (`TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`).

These are the kernel formulas `ker dμ_x ∩ (ker dμ_x)^ω = 𝔤_c · x`
(`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`) and
`ker (i^* ω)_p = (di_p)⁻¹(𝔤_c · x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback`) of the general level data,
evaluated where both sides are the whole tangent line of the circle. The quotient of the level by
`G_c = S¹` is a point, of dimension `dim M - dim 𝔤 - dim 𝔤_c = 2 - 1 - 1 = 0`.

## Main results

* `TauCeti.Examples.CircleLevel.range_inclusion`: the level `μ⁻¹(c)` is the unit circle.
* `TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`: `T_x S = ker dμ_x`.
* `TauCeti.Examples.CircleLevel.ker_differential_eq_orbitTangent`,
  `TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`:
  `ker dμ_x = 𝔤 · x = 𝔤_c · x`.
* `TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`: the null directions of
  `ω` on `ker dμ_x` are all of it.
* `TauCeti.Examples.CircleLevel.ker_bilinFormAt_mpullback_inclusion`,
  `TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`: the kernel of `i^* ω` is everything,
  and `i^* ω = 0`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the circle action on `ℂⁿ` and the reduction theorem).
* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000, Section 8
  (the level data of the Marsden–Weinstein–Meyer theorem).
-/

public section

noncomputable section

open Complex Module Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti.Examples.CircleLevel

/-- The constant symplectic form `ω = Im ⟪·, ·⟫_ℂ = dx ∧ dy` on `ℂ`, as a smooth two-form. -/
abbrev planeForm : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ :=
  (imInnerSymplecticForm ℂ).constSmooth

/-- The moment map `μ(z) = -½ |z|² ψ₀` of the circle acting on `ℂ` by multiplication. -/
abbrev momentMap (z : ℂ) : Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra

/-- The value `c = -½ ψ₀` of the moment map. -/
abbrev c₀ : Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-(1 / 2 : ℝ)) • imCircleLieAlgebra

/-- The infinitesimal action of the Lie algebra of the circle on `ℂ` by fundamental vector
fields. -/
abbrev circleAction : InfinitesimalAction (GroupLieAlgebra (𝓡 1) Circle) 𝓘(ℝ, ℂ) ℂ :=
  InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ

/-- The inclusion `i : S¹ → ℂ` of the unit circle. -/
abbrev inclusion (w : Circle) : ℂ :=
  w

/-- The moment map `μ(z) = -½ |z|² ψ₀` is a coadjoint-equivariant group-level moment map of the
circle acting on `(ℂ, ω)`. -/
theorem isEquivariantMomentMap : planeForm.IsEquivariantMomentMap momentMap :=
  hamiltonianTorusData_circle.toIsEquivariantMomentMap

/-! ### The level is the unit circle -/

/-- **The level of `c = -½ ψ₀` is the unit circle**: `μ(z) = c` exactly when `|z| = 1`. -/
@[simp]
theorem momentMap_eq_c₀_iff {z : ℂ} : momentMap z = c₀ ↔ ‖z‖ = 1 := by
  have h := mem_levelSubMulAction_circle_iff (h := isEquivariantMomentMap) (r := 1) (z := z)
  rw [isEquivariantMomentMap.mem_levelSubMulAction, one_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at h
  exact h

/-- The inclusion `i : S¹ → ℂ` parametrizes the level `μ⁻¹(c)`. -/
theorem range_inclusion : Set.range inclusion = momentMap ⁻¹' {c₀} := by
  -- `Circle` is by definition the unit sphere of `ℂ`, and `inclusion` its subtype coercion.
  have hrange : Set.range inclusion = sphere (0 : ℂ) 1 := Subtype.range_coe
  ext z
  simp [hrange]

/-- Every point of the circle lies on the level of `c`. -/
@[simp]
theorem momentMap_inclusion (p : Circle) : momentMap (inclusion p) = c₀ :=
  momentMap_eq_c₀_iff.2 (Circle.norm_coe p)

/-! ### The tangent spaces of the level -/

/-- **The level tangent space is the orbit tangent space.** At every `z ≠ 0`, in particular on
the level of `c`, `ker dμ_z = 𝔤 · z`. -/
theorem ker_differential_eq_orbitTangent {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) = circleAction.orbitTangent z :=
  isEquivariantMomentMap.toIsMomentMap.ker_differential_eq_orbitTangent
    ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt z)
    (isEquivariantMomentMap.momentCocycle_eq_zero z) (TauCeti.lieAnnihilator_eq_top ℝ _ _)
    (by rw [InfinitesimalAction.finrank_orbitTangent_fundamental_circle hz,
      Complex.finrank_real_complex])

/-- **The tangent image of the circle is the level tangent space.** At a point `p` of the circle,
the tangent image `di_p(T_p S¹)` of the inclusion is `ker dμ_p`, the tangent space `T_p S` of the
level. -/
theorem range_mfderiv_inclusion (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      LinearMap.ker (isEquivariantMomentMap.differential (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Circle.coe_ne_zero p
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact isEquivariantMomentMap.toIsMomentMap.differential_mfderiv_eq_zero momentMap_inclusion p v
  · -- The inclusion of the circle is the inclusion of the unit sphere of `ℂ`, an immersion.
    have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p) :=
      injective_mvfderiv_iff.mp (injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p)
    rw [ker_differential_eq_orbitTangent hp,
      InfinitesimalAction.finrank_orbitTangent_fundamental_circle hp,
      LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_euclideanSpace_fin]

/-! ### The form on the level -/

/-- **The level tangent space is the stabilizer orbit direction**: at every `z ≠ 0`, in particular
on the level of `c`, `ker dμ_z = 𝔤_{μ(z)} · z`. -/
theorem ker_differential_eq_map_lieAnnihilator {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) (momentMap z)).toSubmodule.map
        (circleAction.eval z) := by
  -- The circle is commutative, so `𝔤_{μ(z)} = 𝔤`.
  simp [ker_differential_eq_orbitTangent hz, TauCeti.lieAnnihilator_eq_top,
    InfinitesimalAction.orbitTangent_eq_range]

/-- **The null directions of `ω` on the level are the whole level tangent space**: at a point of
the level, `T_x S ∩ (T_x S)^ω = T_x S` for `T_x S = ker dμ_x`. -/
theorem ker_differential_inf_orthogonal_eq_self {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) ⊓
        (planeForm.bilinFormAt z).orthogonal
          (LinearMap.ker (isEquivariantMomentMap.differential z)) =
      LinearMap.ker (isEquivariantMomentMap.differential z) := by
  rw [isEquivariantMomentMap.toIsMomentMap.ker_differential_inf_orthogonal
      ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt z)
      (isEquivariantMomentMap.momentCocycle_eq_zero z),
    ker_differential_eq_map_lieAnnihilator hz]

/-- **The tangent image of the level is `𝔤_c · x`.** At a point `p` of the circle, the tangent
image of the inclusion is the stabilizer orbit direction `𝔤_c · p`. -/
theorem range_mfderiv_inclusion_eq_map_lieAnnihilator (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) c₀).toSubmodule.map
        (circleAction.eval (p : ℂ)) := by
  rw [range_mfderiv_inclusion, ker_differential_eq_map_lieAnnihilator (Circle.coe_ne_zero p),
    momentMap_inclusion]

/-- **The kernel of `i^* ω` is the whole tangent space** at every point of the circle: the general
kernel formula `ker (i^* ω)_p = (di_p)⁻¹(𝔤_c · x)` with `𝔤_c · x = di_p(T_p S¹)`. -/
theorem ker_bilinFormAt_mpullback_inclusion (p : Circle) :
    LinearMap.ker
        ((SmoothForm.mpullback inclusion
          -- Elaborated after the charted space of `Circle` is fixed; as a plain term,
          -- unification picks the sphere's instance first and fails.
          (by exact contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ inclusion)
          planeForm).bilinFormAt p) =
      ⊤ := by
  rw [isEquivariantMomentMap.toIsMomentMap.ker_bilinFormAt_mpullback _
      ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt _)
      (isEquivariantMomentMap.momentCocycle_eq_zero _) (range_mfderiv_inclusion p),
    momentMap_inclusion, ← range_mfderiv_inclusion_eq_map_lieAnnihilator]
  exact LinearMap.range_le_iff_comap.1 le_rfl

/-- **The form vanishes on the level**: `i^* ω = 0` for the inclusion `i : S¹ → ℂ` of the level of
`c`. -/
@[simp]
theorem mpullback_inclusion_eq_zero :
    SmoothForm.mpullback inclusion
      -- Elaborated after the charted space of `Circle` is fixed, as above.
      (by exact contMDiff_coe_sphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ inclusion) planeForm = 0 :=
  -- A two-form on the one-dimensional circle vanishes.
  SmoothForm.eq_zero_of_finrank_lt (by simp) _

end TauCeti.Examples.CircleLevel
