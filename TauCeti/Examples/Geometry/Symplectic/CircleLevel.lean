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
moment map is `μ(z) = -½ |z|² ψ₀` (`TauCeti.Examples.CircleLevel.isEquivariantMomentMap`), where
`ψ₀(ξ) = Im (ι_* ξ)` is the functional on the Lie algebra of the circle that takes the value `1` on
the generator of `t ↦ exp (t i)` (`TauCeti.imCircleLieAlgebra`). This file checks the shared level
data of symplectic reduction on the level `S = μ⁻¹(c)` at `c = -½ ψ₀`, the smallest example in
which all of it is visible.

* **The level is the unit circle.** `μ(z) = c` exactly when `|z| = 1`
  (`TauCeti.Examples.CircleLevel.momentMap_eq_iff`), so the inclusion `i : S¹ → ℂ` parametrizes
  the level (`TauCeti.Examples.CircleLevel.range_inclusion`).
* **The level is an orbit.** The fundamental vector field of `ξ` is `z ↦ ψ₀(ξ) i z`
  (`TauCeti.Examples.CircleLevel.fundamental_apply`), so the orbit tangent space `𝔤 · z` is the
  line spanned by the velocity `i z` of the generator of the rotations
  (`TauCeti.Examples.CircleLevel.orbitTangent_eq_span`,
  `TauCeti.Examples.CircleLevel.fundamental_generator_apply`). For `z ≠ 0` it is the
  kernel of `dμ_z` (`TauCeti.Examples.CircleLevel.ker_differential_eq_orbitTangent`), and at a
  point `p` of the circle it is the tangent image `T_p S = di_p(T_p S¹)` of the level
  (`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`): `T_x S = 𝔤 · x`.
* **The form vanishes on the level.** The circle is commutative, so `𝔤_c = 𝔤` and
  `𝔤_c · x = 𝔤 · x` (`TauCeti.Examples.CircleLevel.map_lieAnnihilator_eq_orbitTangent`), and the
  null directions `T_x S ∩ (T_x S)^ω` of `ω` on the level are all of `T_x S`, equal to `𝔤_c · x`
  (`TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`,
  `TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`). So `i^* ω = 0`
  (`TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`): the kernel of `i^* ω` at every
  point is the whole tangent space
  (`TauCeti.Examples.CircleLevel.ker_bilinFormAt_mpullback_inclusion`), whose image in `ℂ` is
  `𝔤_c · x` (`TauCeti.Examples.CircleLevel.range_mfderiv_inclusion_eq_map`).

These are the kernel formulas `ker (i^* ω)_x = T_x S ∩ (T_x S)^ω` and
`ker dμ_x ∩ 𝔤 · x = 𝔤_c · x` of the general level data
(`TauCeti.SmoothTwoForm.IsMomentMap.ker_differential_inf_orthogonal`,
`TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback`), evaluated where both sides are the
whole tangent line of the circle. The quotient of the level by `G_c = S¹` is a point, of dimension
`dim M - dim 𝔤 - dim 𝔤_c = 2 - 1 - 1 = 0`.

## Main results

* `TauCeti.Examples.CircleLevel.range_inclusion`: the level `μ⁻¹(c)` is the unit circle.
* `TauCeti.Examples.CircleLevel.range_mfderiv_inclusion`: `T_x S = ker dμ_x = 𝔤 · x`.
* `TauCeti.Examples.CircleLevel.ker_differential_inf_orthogonal_eq_self`,
  `TauCeti.Examples.CircleLevel.ker_differential_eq_map_lieAnnihilator`: the null directions of
  `ω` on `ker dμ_x` are all of it, and equal `𝔤_c · x`.
* `TauCeti.Examples.CircleLevel.mpullback_inclusion_eq_zero`: `i^* ω = 0`.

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

/-- The inclusion of the unit circle is smooth: Mathlib's `contMDiff_coe_sphere`, read on the type
`Circle` with its own charted-space structure. -/
theorem contMDiff_inclusion : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ inclusion :=
  contMDiff_coe_sphere

/-- The moment map `μ(z) = -½ |z|² ψ₀` is a coadjoint-equivariant group-level moment map of the
circle acting on `(ℂ, ω)`. -/
theorem isEquivariantMomentMap : planeForm.IsEquivariantMomentMap momentMap :=
  hamiltonianTorusData_circle.toIsEquivariantMomentMap

/-! ### The level is the unit circle -/

/-- **The level of `c = -½ ψ₀` is the unit circle**: `μ(z) = c` exactly when `|z| = 1`. -/
theorem momentMap_eq_iff {z : ℂ} : momentMap z = c₀ ↔ ‖z‖ = 1 := by
  have h := mem_levelSubMulAction_circle_iff (h := isEquivariantMomentMap) (r := 1) (z := z)
  rw [isEquivariantMomentMap.mem_levelSubMulAction, one_pow,
    pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at h
  exact h

/-- The inclusion `i : S¹ → ℂ` parametrizes the level `μ⁻¹(c)`. -/
theorem range_inclusion : Set.range inclusion = momentMap ⁻¹' {c₀} := by
  ext z
  rw [Set.mem_preimage, Set.mem_singleton_iff, momentMap_eq_iff]
  refine ⟨?_, fun hz ↦ ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  rintro ⟨u, rfl⟩
  exact Circle.norm_coe u

/-- Every point of the circle lies on the level of `c`. -/
theorem momentMap_inclusion (p : Circle) : momentMap (inclusion p) = c₀ :=
  momentMap_eq_iff.2 (Circle.norm_coe p)

/-! ### The orbit directions -/

/-- **The fundamental vector fields of the circle on `ℂ`.** The element `ξ` of the Lie algebra of
the circle generates the vector field `z ↦ ψ₀(ξ) i z`. -/
theorem fundamental_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) (z : ℂ) :
    (circleAction ξ z : ℂ) = (imCircleLieAlgebra ξ : ℂ) * I * z := by
  have h := fundamentalLinearMap_apply_eq_fundamentalVectorField (I := 𝓡 1) (G := Circle) ξ z
  rw [fundamentalLinearMap_circle_apply] at h
  -- `ι_* ξ` is purely imaginary, so it is `Im (ι_* ξ) i`.
  have hξ : mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = (imCircleLieAlgebra ξ : ℂ) * I :=
    Complex.ext (by rw [re_mvfderiv_coe_circle]; simp) (by simp [imCircleLieAlgebra_apply])
  rw [hξ, smul_eq_mul] at h
  rw [circleAction, InfinitesimalAction.fundamental_apply]
  exact (NormedSpace.fromTangentSpace_apply z _).symm.trans h.symm

/-- The generator of `t ↦ exp (t i)` in the Lie algebra of the circle. -/
abbrev generator : GroupLieAlgebra (𝓡 1) Circle :=
  mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)

/-- The functional `ψ₀` takes the value `1` on the generator. -/
theorem imCircleLieAlgebra_generator : imCircleLieAlgebra generator = 1 :=
  imCircleLieAlgebra_mfderiv_circleExp

/-- The generator of the rotations moves `z` with velocity `i z`. -/
theorem fundamental_generator_apply (z : ℂ) : (circleAction generator z : ℂ) = I * z := by
  rw [fundamental_apply, imCircleLieAlgebra_generator, ofReal_one, one_mul]

/-- Every fundamental vector is a multiple of the generator's: `ξ_ℂ(z) = ψ₀(ξ) (i z)`. -/
theorem fundamental_eq_smul (ξ : GroupLieAlgebra (𝓡 1) Circle) (z : ℂ) :
    circleAction ξ z = imCircleLieAlgebra ξ • circleAction generator z := by
  have h := (circleAction.eval z).map_smul (imCircleLieAlgebra ξ) generator
  simp only [InfinitesimalAction.eval_apply] at h
  rw [← h]
  refine (fundamental_apply ξ z).trans ?_
  rw [fundamental_apply, map_smul, imCircleLieAlgebra_generator, smul_eq_mul, mul_one]

/-- **The orbit tangent space is the line `ℝ i z`** spanned by the velocity of the generator. -/
theorem orbitTangent_eq_span (z : ℂ) :
    circleAction.orbitTangent z = ℝ ∙ circleAction generator z := by
  ext v
  rw [InfinitesimalAction.mem_orbitTangent_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨imCircleLieAlgebra ξ, (fundamental_eq_smul ξ z).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t • generator, ?_⟩
    simpa only [InfinitesimalAction.eval_apply] using (circleAction.eval z).map_smul t generator

/-- The orbit tangent space at a nonzero point is a line. -/
theorem finrank_orbitTangent {z : ℂ} (hz : z ≠ 0) :
    finrank ℝ (circleAction.orbitTangent z) = 1 := by
  rw [orbitTangent_eq_span]
  exact finrank_span_singleton fun h0 ↦
    mul_ne_zero I_ne_zero hz ((fundamental_generator_apply z).symm.trans h0)

/-- **The stabilizer orbit directions are the orbit directions.** The circle is commutative, so
every value `c` of the moment map is fixed by the coadjoint action, `𝔤_c = 𝔤`, and
`𝔤_c · z = 𝔤 · z`. -/
theorem map_lieAnnihilator_eq_orbitTangent (c : Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)) (z : ℂ) :
    (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) c).toSubmodule.map (circleAction.eval z) =
      circleAction.orbitTangent z := by
  rw [TauCeti.lieAnnihilator_eq_top, LieSubalgebra.top_toSubmodule, Submodule.map_top,
    InfinitesimalAction.orbitTangent_eq_range]

/-! ### The tangent spaces of the level -/

/-- **The level tangent space is the orbit tangent space.** At every `z ≠ 0`, in particular on
the level of `c`, `ker dμ_z = 𝔤 · z`. -/
theorem ker_differential_eq_orbitTangent {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) = circleAction.orbitTangent z :=
  isEquivariantMomentMap.toIsMomentMap.ker_differential_eq_orbitTangent
    ((imInnerSymplecticForm ℂ).isNondegenerate_constSmooth.nondegenerate_bilinFormAt z)
    (isEquivariantMomentMap.momentCocycle_eq_zero z) (TauCeti.lieAnnihilator_eq_top ℝ _ _)
    (by rw [finrank_orbitTangent hz, Complex.finrank_real_complex])

/-- **The tangent space of the level is `𝔤 · x`.** At a point `p` of the circle, the tangent image
`di_p(T_p S¹)` of the inclusion is `ker dμ_p`, the tangent space of the level, and it is the orbit
tangent space `𝔤 · p`. -/
theorem range_mfderiv_inclusion (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      LinearMap.ker (isEquivariantMomentMap.differential (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Circle.coe_ne_zero p
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact isEquivariantMomentMap.toIsMomentMap.differential_mfderiv_eq_zero momentMap_inclusion p v
  · -- The inclusion of the circle is the inclusion of the unit sphere of `ℂ`, an immersion.
    have hinj : Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p) := fun v w hvw ↦
      injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) p
        (congrArg (NormedSpace.fromTangentSpace (p : ℂ)) hvw)
    rw [ker_differential_eq_orbitTangent hp, finrank_orbitTangent hp,
      LinearMap.finrank_range_of_inj hinj, finrank_tangentSpace, finrank_euclideanSpace_fin]

/-! ### The form on the level -/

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
    map_lieAnnihilator_eq_orbitTangent, ker_differential_eq_orbitTangent hz]

/-- **The null directions of `ω` on the level are the stabilizer directions**: at every `z ≠ 0`,
in particular on the level of `c`, `ker dμ_z = 𝔤_{μ(z)} · z`. -/
theorem ker_differential_eq_map_lieAnnihilator {z : ℂ} (hz : z ≠ 0) :
    LinearMap.ker (isEquivariantMomentMap.differential z) =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) (momentMap z)).toSubmodule.map
        (circleAction.eval z) := by
  rw [map_lieAnnihilator_eq_orbitTangent, ker_differential_eq_orbitTangent hz]

/-- **The form vanishes on the level**: `i^* ω = 0` for the inclusion `i : S¹ → ℂ` of the level of
`c`. -/
theorem mpullback_inclusion_eq_zero :
    SmoothForm.mpullback inclusion contMDiff_inclusion planeForm = 0 := by
  refine SmoothBundleForm.ext_eval₂ fun p v w ↦ ?_
  have hp : (p : ℂ) ≠ 0 := Circle.coe_ne_zero p
  have hmem : ∀ u : TangentSpace (𝓡 1) p, mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p u ∈
      LinearMap.ker (isEquivariantMomentMap.differential (p : ℂ)) := fun u ↦
    (range_mfderiv_inclusion p).le ⟨u, rfl⟩
  have hw := (ker_differential_inf_orthogonal_eq_self hp).ge (hmem w)
  have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hw.2) _ (hmem v)
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_zero, ← SmoothForm.bilinFormAt_apply]
  exact h0

/-- **The kernel of `i^* ω` is the whole tangent space** at every point of the circle. -/
theorem ker_bilinFormAt_mpullback_inclusion (p : Circle) :
    LinearMap.ker
        ((SmoothForm.mpullback inclusion contMDiff_inclusion planeForm).bilinFormAt p) =
      ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ LinearMap.ext fun w ↦ ?_
  rw [LinearMap.zero_apply, SmoothForm.bilinFormAt_apply, mpullback_inclusion_eq_zero,
    SmoothBundleForm.eval₂_zero]

/-- **The tangent image of the level is `𝔤_c · x`.** At a point `p` of the circle, the tangent
image of the inclusion, on which `i^* ω` vanishes, is the stabilizer orbit direction `𝔤_c · p`. -/
theorem range_mfderiv_inclusion_eq_map (p : Circle) :
    LinearMap.range (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) inclusion p).toLinearMap =
      (lieAnnihilator ℝ (GroupLieAlgebra (𝓡 1) Circle) c₀).toSubmodule.map
        (circleAction.eval (p : ℂ)) := by
  rw [range_mfderiv_inclusion, ker_differential_eq_map_lieAnnihilator (Circle.coe_ne_zero p),
    momentMap_inclusion]

end TauCeti.Examples.CircleLevel
