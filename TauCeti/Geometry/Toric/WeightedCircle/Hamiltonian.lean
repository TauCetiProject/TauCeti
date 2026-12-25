/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LocallyFree
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Basic
public import TauCeti.Geometry.Toric.WeightedCircle.Sphere

import TauCeti.RepresentationTheory.Stabilizer

/-!
# The weighted circle action on `ℂ²` as a Hamiltonian action

Let `a` and `b` be natural numbers. The circle acts on `ℂ²` by the weighted rotations
`u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)` (`TauCeti.Toric.weightedRotation`), whose levels, stabilizers
and orbit spaces are computed by hand in `TauCeti.Geometry.Toric.WeightedCircle.Basic`. This file
places that example in the general theory of equivariant moment maps and of reduction at levels
with finite stabilizers, where it is the basic test of an orbifold reduced space whose isotropy
may be ineffective.

The action is put on the type synonym `TauCeti.Toric.WeightedPlane a b` of `ℂ × ℂ`, so that it
does not clash with the action of the circle by scalar multiplication. With the symplectic form
`ω = dx₁ ∧ dy₁ + dx₂ ∧ dy₂` in the coordinates `z_j = x_j + i y_j`
(`TauCeti.Toric.WeightedPlane.symplecticForm`), the circle acts by linear symplectomorphisms.

* **Moment map.** An element `ξ` of the Lie algebra of the circle acts by the vector field
  `(z₁, z₂) ↦ (a ζ z₁, b ζ z₂)`, where `ζ = ι_* ξ ∈ ℂ` for the inclusion `ι : Circle → ℂ`
  (`TauCeti.Toric.WeightedPlane.equivProd_fundamentalLinearMap_apply`). Hence, with the conventions
  `d⟨μ, ξ⟩ = ι_(ξ_M) ω`, the action is Hamiltonian
  (`TauCeti.Toric.WeightedPlane.hamiltonianTorusData_momentMap`) with moment map

  `μ(z) = -((a |z₁|² + b |z₂|²) / 2) ψ₀`

  (`TauCeti.Toric.WeightedPlane.momentMap`), which is therefore coadjoint-equivariant
  (`TauCeti.Toric.WeightedPlane.isEquivariantMomentMap_momentMap`), where `ψ₀(ξ) = Im (ι_* ξ)` is
  the functional `TauCeti.imCircleLieAlgebra`. For `a = b = 1` this is the diagonal circle action
  whose reduced spaces are complex projective spaces.
* **Levels.** The level of `-ε ψ₀` is the ellipsoid `E : a |z₁|² + b |z₂|² = 2 ε`
  (`TauCeti.Toric.WeightedPlane.levelHomeomorph`), equivariantly for the coadjoint stabilizer
  `G_c` of `c = -ε ψ₀`, which is the whole circle since the coadjoint action of a commutative group
  is trivial. The inclusion of `E` into the weighted plane is smooth
  (`TauCeti.Toric.WeightedPlane.contMDiff_equivProd_symm_coe`), equivariant
  (`TauCeti.Toric.WeightedPlane.equivProd_symm_smul_coe`) and has values in this level
  (`TauCeti.Toric.WeightedPlane.momentMap_equivProd_symm_coe`).
* **Local freeness and regularity.** For positive weights, the stabilizer of every nonzero point is
  finite (`TauCeti.Toric.WeightedPlane.finite_stabilizer`), so every positive value `ε > 0` is a
  regular value (`TauCeti.Toric.WeightedPlane.differential_surjective_of_apply_eq`), although the
  action on the level need not be free.
* **Stabilizers on the level.** The stabilizer of a point of the level in `G_c` has as many
  elements as the stabilizer of the corresponding point of `E` in the circle
  (`TauCeti.Toric.WeightedPlane.natCard_stabilizer_levelSubMulAction`), so it has order
  `gcd(a, b)` off the coordinate axes, and orders `a` and `b` on the axes `z₂ = 0` and `z₁ = 0`
  (`TauCeti.Toric.natCard_stabilizer_weightedEllipsoid_of_ne_zero` and its companions). For equal
  weights `a = b` every point has stabilizer of order `a`
  (`TauCeti.Toric.WeightedPlane.natCard_stabilizer_levelSubMulAction_of_eq`): for the weights
  `(2, 2)` every stabilizer has order 2.
* **Orbifold charts.** At every point of a positive level the finite-isotropy slice theorem for
  locally free levels applies
  (`TauCeti.Toric.WeightedPlane.exists_slice_isSymplectic_mpullback`, from
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback`): a slice
  through the point maps openly to the reduced space, meets each orbit only through the finite
  stabilizer, and carries the level form as a symplectic form. All elements of the stabilizer are
  retained, including those acting trivially.
* **The reduced space.** The orbit space of the level under `G_c` is homeomorphic to the orbit
  space of `E` (`TauCeti.Toric.WeightedPlane.levelQuotientHomeomorph`), and so, for coprime
  positive weights, to the complex projective line through the weighted Hopf map
  `z ↦ [z₁ ^ b : z₂ ^ a]` (`TauCeti.Toric.WeightedPlane.reducedSpaceHomeomorph`). This is the
  topological space underlying the weighted projective line `ℙ(a, b)`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (reduction by circle actions with finite stabilizers).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (weighted projective spaces as
  symplectic quotients).
-/

public section

noncomputable section

open Complex Function Projectivization
open scoped LinearAlgebra.Projectivization
open scoped Manifold ContDiff

namespace TauCeti.Toric

variable {a b : ℕ}

/-- The plane `ℂ²` with the circle acting by the weighted rotations
`u • (z₁, z₂) = (u ^ a z₁, u ^ b z₂)` (`TauCeti.Toric.weightedRotation`). It is a type synonym of
`ℂ × ℂ`, so that this action does not clash with the action of the circle by scalar
multiplication. -/
@[expose] def WeightedPlane (_a _b : ℕ) : Type := ℂ × ℂ

namespace WeightedPlane

instance : NormedAddCommGroup (WeightedPlane a b) := inferInstanceAs (NormedAddCommGroup (ℂ × ℂ))

instance : NormedSpace ℝ (WeightedPlane a b) := inferInstanceAs (NormedSpace ℝ (ℂ × ℂ))

instance : FiniteDimensional ℝ (WeightedPlane a b) :=
  inferInstanceAs (FiniteDimensional ℝ (ℂ × ℂ))

variable (a b) in
/-- The identification of the weighted plane with `ℂ × ℂ`. -/
def equivProd : WeightedPlane a b ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)

theorem equivProd_apply (z : WeightedPlane a b) : equivProd a b z = z :=
  (rfl)

theorem equivProd_symm_apply (z : ℂ × ℂ) : (equivProd a b).symm z = (z : WeightedPlane a b) :=
  (rfl)

/-- The circle acts on the weighted plane by the weighted rotations. -/
instance : SMul Circle (WeightedPlane a b) where
  smul u z := (equivProd a b).symm (weightedRotation a b u (equivProd a b z))

@[simp]
theorem equivProd_smul (u : Circle) (z : WeightedPlane a b) :
    equivProd a b (u • z) = weightedRotation a b u (equivProd a b z) :=
  (rfl)

instance : DistribMulAction Circle (WeightedPlane a b) where
  one_smul z := (equivProd a b).injective (by simp)
  mul_smul u v z := (equivProd a b).injective (by simp [weightedRotation_mul])
  smul_zero u := (equivProd a b).injective (by ext <;> simp)
  smul_add u z w := (equivProd a b).injective (by ext <;> simp [mul_add])

instance : SMulCommClass Circle ℝ (WeightedPlane a b) where
  smul_comm u r z := (equivProd a b).injective <| by
    rw [equivProd_smul, map_smul, map_smul, equivProd_smul]
    ext <;> simp [mul_left_comm]

attribute [local instance] finrank_real_complex_fact'

/-- The circle acts smoothly on the weighted plane. -/
instance {n : ℕ∞ω} : ContMDiffSMul (𝓡 1) 𝓘(ℝ, WeightedPlane a b) n Circle (WeightedPlane a b) where
  contMDiff_smul := by
    have h : ContDiff ℝ n fun p : ℂ × WeightedPlane a b ↦
        (equivProd a b).symm (p.1 ^ a * (equivProd a b p.2).1, p.1 ^ b * (equivProd a b p.2).2) :=
      (equivProd a b).symm.contDiff.comp
        ((contDiff_fst.pow a).mul ((contDiff_fst.comp (equivProd a b).contDiff).comp contDiff_snd)
          |>.prodMk ((contDiff_fst.pow b).mul
            ((contDiff_snd.comp (equivProd a b).contDiff).comp contDiff_snd)))
    exact (h.comp_contMDiff ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
      contMDiff_snd)).congr fun p ↦ (equivProd a b).injective (Prod.ext (by simp) (by simp))

/-- The circle acts continuously on the weighted plane. -/
instance : ContinuousSMul Circle (WeightedPlane a b) :=
  ContMDiffSMul.continuousSMul (I := 𝓡 1) (I' := 𝓘(ℝ, WeightedPlane a b)) 0

/-- The circle acts properly on the weighted plane, as it is compact. -/
instance : ProperSMul Circle (WeightedPlane a b) :=
  properSMul_of_compactSpace _ _

variable (a b) in
/-- The standard symplectic form `dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of the weighted plane, in the coordinates
`z_j = x_j + i y_j`. -/
def symplecticForm : SymplecticForm (WeightedPlane a b) :=
  stdComplexSymplecticForm.prod stdComplexSymplecticForm

@[simp]
theorem symplecticForm_apply (z w : WeightedPlane a b) :
    symplecticForm a b z w = stdComplexSymplecticForm (equivProd a b z).1 (equivProd a b w).1 +
      stdComplexSymplecticForm (equivProd a b z).2 (equivProd a b w).2 :=
  (rfl)

/-- **The weighted rotations are symplectic.** Each weighted rotation rotates both coordinates,
and rotations preserve the area form of `ℂ`. -/
theorem symplecticForm_smul (u : Circle) (z w : WeightedPlane a b) :
    symplecticForm a b (u • z) (u • w) = symplecticForm a b z w := by
  simp only [symplecticForm_apply, equivProd_smul, weightedRotation_fst, weightedRotation_snd,
    stdComplexSymplecticForm_mul_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

/-! ### The moment map -/

/-- **The fundamental vector fields of the weighted circle action.** An element `ξ` of the Lie
algebra of the circle acts on the weighted plane by `(z₁, z₂) ↦ (a ζ z₁, b ζ z₂)`, where
`ζ = ι_* ξ ∈ ℂ` is its image under the derivative at `1` of the inclusion `ι : Circle → ℂ`. -/
theorem equivProd_fundamentalLinearMap_apply (ξ : GroupLieAlgebra (𝓡 1) Circle)
    (z : WeightedPlane a b) :
    equivProd a b (fundamentalLinearMap (𝓡 1) Circle (WeightedPlane a b) ξ z) =
      (a * mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ * (equivProd a b z).1,
        b * mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ * (equivProd a b z).2) := by
  -- The orbit map of `z` is the inclusion followed by `c ↦ (c ^ a z₁, c ^ b z₂)`.
  let φ : ℂ → WeightedPlane a b := fun c ↦
    (equivProd a b).symm (c ^ a * (equivProd a b z).1, c ^ b * (equivProd a b z).2)
  have horbit : (fun u : Circle ↦ u • z) = φ ∘ (fun u : Circle ↦ (u : ℂ)) :=
    funext fun u ↦ (equivProd a b).injective (Prod.ext (by simp [φ]) (by simp [φ]))
  have h₁ := ((hasDerivAt_pow a (1 : ℂ)).mul_const (equivProd a b z).1).hasFDerivAt.restrictScalars
    ℝ
  have h₂ := ((hasDerivAt_pow b (1 : ℂ)).mul_const (equivProd a b z).2).hasFDerivAt.restrictScalars
    ℝ
  have hφ : HasFDerivAt (𝕜 := ℝ) φ ((equivProd a b).symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.toSpanSingleton ℂ
          (a * 1 ^ (a - 1) * (equivProd a b z).1)).restrictScalars ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (b * 1 ^ (b - 1) * (equivProd a b z).2)).restrictScalars ℝ))) ((1 : Circle) : ℂ) := by
    rw [Circle.coe_one]
    exact (equivProd a b).symm.hasFDerivAt.comp (1 : ℂ) (h₁.prodMk h₂)
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle ↦ (u : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  rw [fundamentalLinearMap_apply, horbit,
    mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hcoe, hφ.fderiv]
  generalize mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ = ζ
  ext <;> simp <;> ring

variable (a b) in
/-- The moment map `z ↦ -((a |z₁|² + b |z₂|²) / 2) ψ₀` of the weighted circle action, where
`ψ₀(ξ) = Im (ι_* ξ)` is the functional `TauCeti.imCircleLieAlgebra` on the Lie algebra of the
circle. -/
def momentMap (z : WeightedPlane a b) : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-((a * ‖(equivProd a b z).1‖ ^ 2 + b * ‖(equivProd a b z).2‖ ^ 2) / 2)) • imCircleLieAlgebra

theorem momentMap_apply (z : WeightedPlane a b) :
    momentMap a b z =
      (-((a * ‖(equivProd a b z).1‖ ^ 2 + b * ‖(equivProd a b z).2‖ ^ 2) / 2)) •
        imCircleLieAlgebra :=
  (rfl)

/-- **The moment map of the weighted circle action.** The quadratic moment map
`μ(z)(ξ) = ½ ω(ξ_V z, z)` of the weighted circle action is
`z ↦ -((a |z₁|² + b |z₂|²) / 2) ψ₀`. -/
theorem linearActionMomentMap_eq_momentMap :
    (symplecticForm a b).linearActionMomentMap (𝓡 1) Circle = momentMap a b := by
  ext z ξ
  rw [SymplecticForm.linearActionMomentMap_apply, symplecticForm_apply,
    equivProd_fundamentalLinearMap_apply, momentMap_apply, LinearMap.smul_apply, smul_eq_mul,
    imCircleLieAlgebra_apply]
  generalize mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ = ζ
  -- `ω₀(c w, w) = ‖w‖² Im (conj c)` for the area form `ω₀` of `ℂ`.
  have key (c w : ℂ) : stdComplexSymplecticForm (c * w) w = -(‖w‖ ^ 2 * c.im) := by
    simpa using stdComplexSymplecticForm_mul_right c 1 w
  rw [key, key]
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  ring

/-- **The weighted circle action is Hamiltonian.** The circle acting on the weighted plane by the
weighted rotations is a Hamiltonian circle action for `ω = dx₁ ∧ dy₁ + dx₂ ∧ dy₂`, with moment map
`z ↦ -((a |z₁|² + b |z₂|²) / 2) ψ₀`. -/
theorem hamiltonianTorusData_momentMap :
    (symplecticForm a b).constSmooth.HamiltonianTorusData (momentMap a b) := by
  rw [← linearActionMomentMap_eq_momentMap]
  exact SymplecticForm.hamiltonianTorusData_linearActionMomentMap (I := 𝓡 1) (T := Circle) _
    symplecticForm_smul

variable (a b) in
/-- The moment map of the weighted circle action is a coadjoint-equivariant group-level moment map
of `ω = dx₁ ∧ dy₁ + dx₂ ∧ dy₂`. -/
theorem isEquivariantMomentMap_momentMap :
    (symplecticForm a b).constSmooth.IsEquivariantMomentMap (momentMap a b) :=
  hamiltonianTorusData_momentMap.toIsEquivariantMomentMap

/-! ### Stabilizers and levels -/

/-- **The stabilizer of a point of the weighted plane.** The circle element `u` fixes `z` exactly
when `u ^ a = 1` in case `z₁ ≠ 0`, and `u ^ b = 1` in case `z₂ ≠ 0`. -/
theorem mem_stabilizer_iff {z : WeightedPlane a b} {u : Circle} :
    u ∈ MulAction.stabilizer Circle z ↔
      ((equivProd a b z).1 ≠ 0 → u ^ a = 1) ∧ ((equivProd a b z).2 ≠ 0 → u ^ b = 1) := by
  rw [MulAction.mem_stabilizer_iff, ← (equivProd a b).injective.eq_iff, equivProd_smul,
    weightedRotation_eq_self_iff]

/-- **The stabilizers on the weighted plane are those on the ellipsoid.** A point of the weighted
plane has the same stabilizer in the circle as the corresponding point of the ellipsoid. -/
theorem stabilizer_eq_stabilizer_weightedEllipsoid {ε : ℝ} {z : WeightedPlane a b}
    (hz : equivProd a b z ∈ weightedEllipsoid a b ε) :
    MulAction.stabilizer Circle z =
      MulAction.stabilizer Circle (⟨_, hz⟩ : weightedEllipsoid a b ε) := by
  ext u
  rw [mem_stabilizer_iff, mem_stabilizer_weightedEllipsoid_iff]

/-- **Nonzero points have finite stabilizers** for positive weights: the weighted circle action is
locally free away from the origin. -/
theorem finite_stabilizer (ha : 0 < a) (hb : 0 < b) {z : WeightedPlane a b} (hz : z ≠ 0) :
    Finite (MulAction.stabilizer Circle z) := by
  -- The point lies on the ellipsoid of its own level, where the stabilizers are finite.
  set ε := (a * ‖(equivProd a b z).1‖ ^ 2 + b * ‖(equivProd a b z).2‖ ^ 2) / 2
  have hz' : equivProd a b z ∈ weightedEllipsoid a b ε := by
    rw [mem_weightedEllipsoid]
    ring
  have hε : 0 < ε := by
    have hz₀ : equivProd a b z ≠ 0 := (map_ne_zero_iff _ (equivProd a b).injective).2 hz
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < b := by exact_mod_cast hb
    rcases ne_or_eq (equivProd a b z).1 0 with h₁ | h₁
    · have := norm_pos_iff.2 h₁
      positivity
    · have h₂ : (equivProd a b z).2 ≠ 0 := fun h₂ ↦ hz₀ (Prod.ext h₁ h₂)
      have := norm_pos_iff.2 h₂
      positivity
  rw [stabilizer_eq_stabilizer_weightedEllipsoid hz']
  exact finite_stabilizer_weightedEllipsoid ha hb hε ⟨_, hz'⟩

/-- **Nonzero points have discrete stabilizers** for positive weights. -/
theorem discreteTopology_stabilizer (ha : 0 < a) (hb : 0 < b) {z : WeightedPlane a b}
    (hz : z ≠ 0) : DiscreteTopology (MulAction.stabilizer Circle z) :=
  have := finite_stabilizer ha hb hz
  inferInstance

/-- **Nonzero points are regular points of the moment map** for positive weights. -/
theorem differential_surjective_of_ne_zero (ha : 0 < a) (hb : 0 < b) {z : WeightedPlane a b}
    (hz : z ≠ 0) : Surjective ((isEquivariantMomentMap_momentMap a b).differential z) :=
  ((isEquivariantMomentMap_momentMap a b).toIsMomentMap
    |>.differential_surjective_iff_discreteTopology_stabilizer
    ((SymplecticForm.isSymplectic_constSmooth _).isNondegenerate.nondegenerate_bilinFormAt z)).2
    (discreteTopology_stabilizer ha hb hz)

section Level

variable {ε : ℝ}

/-- **The levels are ellipsoids.** A point lies on the level of `-ε ψ₀` exactly when it lies on the
ellipsoid `a |z₁|² + b |z₂|² = 2 ε`. -/
theorem mem_levelSubMulAction_iff {z : WeightedPlane a b} :
    z ∈ (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra) ↔
      equivProd a b z ∈ weightedEllipsoid a b ε := by
  rw [(isEquivariantMomentMap_momentMap a b).mem_levelSubMulAction, momentMap_apply,
    mem_weightedEllipsoid]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have := smul_left_injective ℝ imCircleLieAlgebra_ne_zero hz
    linarith
  · rw [hz]
    ring_nf

/-- **Points of a positive level are nonzero**: for `ε > 0` the origin does not lie on the level
of `-ε ψ₀`. -/
theorem ne_zero_of_mem_levelSubMulAction (hε : 0 < ε)
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    (x : WeightedPlane a b) ≠ 0 := fun h₀ ↦ by
  have := mem_weightedEllipsoid.1 (mem_levelSubMulAction_iff.1 x.property)
  rw [h₀, map_zero] at this
  norm_num at this
  linarith

/-- **The positive values are regular values** for positive weights: for `ε > 0` the differential
of the moment map is onto at every point of the level of `-ε ψ₀`. -/
theorem differential_surjective_of_apply_eq (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∀ z, momentMap a b z = (-ε) • imCircleLieAlgebra →
      Surjective ((isEquivariantMomentMap_momentMap a b).differential z) :=
  fun z hz ↦ differential_surjective_of_ne_zero ha hb (ne_zero_of_mem_levelSubMulAction hε
    ⟨z, (isEquivariantMomentMap_momentMap a b).mem_levelSubMulAction.2 hz⟩)

variable (a b ε) in
/-- The level of `-ε ψ₀` is the ellipsoid `a |z₁|² + b |z₂|² = 2 ε`. -/
def levelHomeomorph :
    (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra) ≃ₜ
      weightedEllipsoid a b ε :=
  (equivProd a b).toHomeomorph.subtype fun _ ↦ mem_levelSubMulAction_iff

@[simp]
theorem coe_levelHomeomorph_apply
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    (levelHomeomorph a b ε x : ℂ × ℂ) = equivProd a b x :=
  (rfl)

@[simp]
theorem coe_levelHomeomorph_symm_apply (y : weightedEllipsoid a b ε) :
    ((levelHomeomorph a b ε).symm y : WeightedPlane a b) = (equivProd a b).symm y :=
  (rfl)

/-- The inclusion of the ellipsoid into the weighted plane is smooth. -/
theorem contMDiff_equivProd_symm_coe [NeZero ε] {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, WeightedPlane a b) n
      (fun z : weightedEllipsoid a b ε ↦ (equivProd a b).symm z) :=
  (equivProd a b).symm.contDiff.contMDiff.comp contMDiff_coe_weightedEllipsoid

/-- The inclusion of the ellipsoid into the weighted plane is equivariant. -/
theorem equivProd_symm_smul_coe (u : Circle) (z : weightedEllipsoid a b ε) :
    (equivProd a b).symm (u • z : weightedEllipsoid a b ε) = u • (equivProd a b).symm z :=
  (equivProd a b).injective (by simp)

/-- The ellipsoid `a |z₁|² + b |z₂|² = 2 ε` lies in the level of `-ε ψ₀`. -/
theorem momentMap_equivProd_symm_coe (z : weightedEllipsoid a b ε) :
    momentMap a b ((equivProd a b).symm z) = (-ε) • imCircleLieAlgebra :=
  (isEquivariantMomentMap_momentMap a b).mem_levelSubMulAction.1
    (mem_levelSubMulAction_iff.2 (by simp))

/-- The identification of the level with the ellipsoid is equivariant: the coadjoint stabilizer
acts on the level through its inclusion into the circle. -/
@[simp]
theorem levelHomeomorph_smul
    (g : (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    levelHomeomorph a b ε (g • x) = (g : Circle) • levelHomeomorph a b ε x :=
  Subtype.ext <| by
    rw [coe_levelHomeomorph_apply, SubMulAction.val_smul, Subgroup.smul_def, equivProd_smul,
      coe_smul_weightedEllipsoid, coe_levelHomeomorph_apply]

/-- **The stabilizers on a level are those on the ellipsoid.** The stabilizer of a point of the
level in the coadjoint stabilizer of `-ε ψ₀` has as many elements as the stabilizer of the
corresponding point of the ellipsoid in the circle. -/
theorem natCard_stabilizer_levelSubMulAction
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    Nat.card (MulAction.stabilizer
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra)) x) =
      Nat.card (MulAction.stabilizer Circle (levelHomeomorph a b ε x)) := by
  -- The coadjoint action of the commutative circle is trivial, so `G_c` is the whole circle.
  have hle : MulAction.stabilizer Circle (x : WeightedPlane a b) ≤
      (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra) :=
    fun u _ ↦ Representation.mem_stabilizer_of_isTrivial _ u _
  have heq : MulAction.stabilizer Circle (x : WeightedPlane a b) =
      MulAction.stabilizer Circle (levelHomeomorph a b ε x) :=
    stabilizer_eq_stabilizer_weightedEllipsoid (mem_levelSubMulAction_iff.1 x.property)
  rw [(isEquivariantMomentMap_momentMap a b).stabilizer_levelSubMulAction x,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, heq]

/-- **Equal weights give ineffective isotropy.** For equal weights `a = b` and `ε > 0`,
every point of the level of `-ε ψ₀` has a stabilizer of order `a` in the coadjoint stabilizer, so
the isotropy is nontrivial at every point once `a ≥ 2`. For `a = b = 2` every stabilizer has
order 2. -/
theorem natCard_stabilizer_levelSubMulAction_of_eq (hab : a = b) (hε : 0 < ε)
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    Nat.card (MulAction.stabilizer
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra)) x) =
      a := by
  subst hab
  rw [natCard_stabilizer_levelSubMulAction]
  set z := levelHomeomorph _ _ ε x
  -- For `a = 0` the level of a positive value is empty.
  have ha : 0 < a := Nat.pos_of_ne_zero fun ha ↦ by
    have hz := mem_weightedEllipsoid.1 z.property
    simp only [ha, Nat.cast_zero, zero_mul, add_zero] at hz
    linarith
  obtain h₁ | h₁ := eq_or_ne (z : ℂ × ℂ).1 0
  · have h₂ := snd_ne_zero_of_fst_eq_zero_of_mem_weightedEllipsoid hε z.property h₁
    exact natCard_stabilizer_weightedEllipsoid_of_fst_eq_zero ha h₁ h₂
  · obtain h₂ | h₂ := eq_or_ne (z : ℂ × ℂ).2 0
    · exact natCard_stabilizer_weightedEllipsoid_of_snd_eq_zero ha h₁ h₂
    · rw [natCard_stabilizer_weightedEllipsoid_of_ne_zero (by simpa using ha.ne') h₁ h₂,
        Nat.gcd_self]

variable (a b ε) in
/-- **The reduced space is the orbit space of the ellipsoid.** The orbit space of the level of
`-ε ψ₀` under its coadjoint stabilizer is homeomorphic to the orbit space of the ellipsoid
`a |z₁|² + b |z₂|² = 2 ε` under the weighted circle action. -/
def levelQuotientHomeomorph :
    MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) ≃ₜ
      MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) :=
  Homeomorph.Quotient.congr (levelHomeomorph a b ε) fun x y ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, by rw [← levelHomeomorph_smul, hg]⟩, fun ⟨u, hu⟩ ↦
      ⟨⟨u, Representation.mem_stabilizer_of_isTrivial _ u _⟩,
        (levelHomeomorph a b ε).injective ?_⟩⟩
    rw [levelHomeomorph_smul]
    exact hu

@[simp]
theorem levelQuotientHomeomorph_mk
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    levelQuotientHomeomorph a b ε (Quotient.mk _ x) = Quotient.mk _ (levelHomeomorph a b ε x) :=
  (rfl)

/-- **The weighted reduced space is a sphere.** For coprime positive weights and `ε > 0`, the
orbit space of the level of `-ε ψ₀` under its coadjoint stabilizer is homeomorphic to the complex
projective line, through the weighted Hopf map `z ↦ [z₁ ^ b : z₂ ^ a]`. It is the underlying space
of the weighted projective line: the points over `[1 : 0]` and `[0 : 1]` have stabilizers of
orders `a` and `b`, which this homeomorphism does not record. -/
def reducedSpaceHomeomorph (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hε : 0 < ε) :
    MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) ≃ₜ
      ℙ ℂ (Fin 2 → ℂ) :=
  (levelQuotientHomeomorph a b ε).trans (weightedOrbitHomeomorph ha hb hab hε)

@[simp]
theorem reducedSpaceHomeomorph_mk (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hε : 0 < ε)
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    reducedSpaceHomeomorph ha hb hab hε (Quotient.mk _ x) =
      weightedHopf hε (levelHomeomorph a b ε x) := by
  rw [reducedSpaceHomeomorph, Homeomorph.trans_apply, levelQuotientHomeomorph_mk,
    weightedOrbitHomeomorph_mk]

/-- **Orbifold charts of the weighted reduced space.** For positive weights and `ε > 0`, every
point `x` of the level of `-ε ψ₀` has a finite stabilizer `K` in the coadjoint stabilizer `G_c`
and a slice `s : V → μ⁻¹(-ε ψ₀)` through `x`, defined on an open neighbourhood `U` of `0`, such
that `v ↦ [s v]` is an open map of `U` into the reduced space, two points of `U` lie in one orbit
only through elements of `K`, and the level form pulls back along `s` to a symplectic form on `U`.
Every element of `K` is retained, including any acting trivially; for equal weights every such
`K` has order `a` (`TauCeti.Toric.WeightedPlane.natCard_stabilizer_levelSubMulAction_of_eq`). -/
theorem exists_slice_isSymplectic_mpullback (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) {n : ℕ}
    (hn : Module.finrank ℝ (WeightedPlane a b) -
      Module.finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData (𝓡 1)
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra)) F)
    (x : (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)) :
    letI := d.chartedSpace
    letI := (isEquivariantMomentMap_momentMap a b).levelSubMulActionChartedSpace _
      (differential_surjective_of_apply_eq ha hb hε) hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := (isEquivariantMomentMap_momentMap a b).isManifold_levelSubMulAction
      (differential_surjective_of_apply_eq ha hb hε) hn
    haveI := (isEquivariantMomentMap_momentMap a b).contMDiffSMul_levelSubMulAction
      d.contMDiff_subtypeVal
      ((isEquivariantMomentMap_momentMap a b).isSmoothEmbedding_coe_levelSubMulAction
        (differential_surjective_of_apply_eq ha hb hε) hn)
    Finite (MulAction.stabilizer
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra)) x) ∧
    ∃ (V : Submodule ℝ (Fin n → ℝ))
      (s : V → (isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra))
      (U : TopologicalSpace.Opens V)
      (hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, WeightedPlane a b) ∞ (fun v : U ↦ (s v : WeightedPlane a b))),
      (0 : V) ∈ U ∧ s 0 = x ∧
      (∀ (g : (Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-ε) • imCircleLieAlgebra)), ∀ v ∈ U, ∀ w ∈ U, g • s v = s w →
        g ∈ MulAction.stabilizer _ x) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (MulAction.orbitRel
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-ε) • imCircleLieAlgebra))
        ((isEquivariantMomentMap_momentMap a b).levelSubMulAction ((-ε) • imCircleLieAlgebra)))
        (s v)) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback _ hs (symplecticForm a b).constSmooth) := by
  obtain ⟨hK, V, _, s, U, _, hs, -, -, -, h0, hs0, -, -, -, horb, -, hopen, hsymp, -⟩ :=
    (isEquivariantMomentMap_momentMap a b).exists_slice_isSymplectic_mpullback
      (differential_surjective_of_apply_eq ha hb hε) hn d
      (SymplecticForm.isSymplectic_constSmooth _)
      (fun g ↦ (symplecticForm a b).mpullback_smul_constSmooth (𝓡 1) (symplecticForm_smul g))
      x (discreteTopology_stabilizer ha hb (ne_zero_of_mem_levelSubMulAction hε x))
  exact ⟨hK.to_subtype, V, s, U, hs, h0, hs0,
    fun g v hv w hw hgvw ↦ ((horb g v hv w hw).1 hgvw).1, hopen, hsymp⟩

end Level

end WeightedPlane

end TauCeti.Toric
