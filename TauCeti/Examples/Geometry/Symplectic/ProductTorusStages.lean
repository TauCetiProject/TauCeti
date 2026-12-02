/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Symplectic.ShiftingCircle
public import TauCeti.Geometry.Manifold.Algebra.Pi
public import TauCeti.Geometry.Manifold.Instances.PUnit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Stages.InvariantValue
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Examples: reduction in stages for the product torus on `ℂ²`

The torus `T² = S¹ × S¹`, `S¹ = ℝ / 2πℤ`, acts on `ℂ² = ℝ² × ℝ²`, with coordinates
`z_j = q_j + i p_j` and the standard symplectic form `ω = Σ dq_j ∧ dp_j`
(`TauCeti.stdSymplecticForm`), factorwise by `θ • (z₀, z₁) = (e^{iθ₀} z₀, e^{iθ₁} z₁)`. It acts by
linear symplectomorphisms, with the quadratic moment map
`μ(z)(ξ) = -½ (ξ₀ |z₀|² + ξ₁ |z₁|²)` (`TauCeti.Examples.ProductTorusStages.torusMomentMap_apply`).
This file checks reduction in stages on this example, reducing at `c = (-½, -½)`
(`TauCeti.Examples.ProductTorusStages.torusValue`) in two ways.

* **Directly.** The level `μ⁻¹(c)` is the torus `{|z₀| = |z₁| = 1}`
  (`TauCeti.Examples.ProductTorusStages.mem_levelSubMulAction_torus_iff`), a regular level on which
  `T²` acts freely and transitively, so the reduced space is a point. The level is Lagrangian: `ω`
  restricts to zero on it (`TauCeti.Examples.ProductTorusStages.mpullback_coe_torusLevel_eq_zero`).
* **In stages.** The first circle `K = S¹ × 1` acts through the inclusion
  `ι : θ ↦ (θ, 0)`, with moment map `(μ - c) ∘ dι`. Its zero level is `{|z₀| = 1}`, the level `-½`
  of the first circle, and the projection `π₁ : (z₀, z₁) ↦ z₁` onto `ℂ` presents the first reduced
  space: it is a surjective submersion whose fibres are the orbits of `K`
  (`TauCeti.Examples.ProductTorusStages.isSubmersion_firstStageProjection`,
  `TauCeti.Examples.ProductTorusStages.firstStageProjection_eq_iff`), and it pulls the standard form
  of `ℂ` back to the restriction of `ω` (`mpullback_firstStageProjection`). The residual circle
  acts on `ℂ` through the projection `p : (θ₀, θ₁) ↦ θ₁`, compatibly with `π₁`
  (`TauCeti.Examples.ProductTorusStages.firstStageProjection_smul`), with the moment map
  `μ₁(w) = -½ (|w|² - 1)` satisfying `μ₁ (π₁ z) ∘ dp = μ z - c`
  (`TauCeti.Examples.ProductTorusStages.residualMomentMap_firstStageProjection_comp`). Its zero
  level is the unit circle of `ℂ`, on which the residual circle acts freely and transitively
  (`TauCeti.Examples.ProductTorusStages.exists_smul_eq_residual`), and which is isotropic
  (`TauCeti.Examples.ProductTorusStages.mpullback_coe_residualLevel_eq_zero`): the second reduced
  space is a point.

Together these are exactly the hypotheses of reduction in stages at a coadjoint-invariant value
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub`, in
the namespace `TauCeti.SmoothTwoForm`), for the homomorphisms `K →ι T² →p S¹` whose Lie algebra
sequence `0 → ℝ → ℝ² → ℝ → 0` is exact in the middle
(`TauCeti.Examples.ProductTorusStages.ker_secondFactor_le_range_firstFactor`). The closing example
applies that theorem to these presentations: reducing by the first circle at `-½` and then by the
second at `-½` gives a point, as does the direct reduction by `T²` at `(-½, -½)`, and every
presentation is checked on its pulled-back form, not only on its points.

## Main results

* `TauCeti.Examples.ProductTorusStages.torusMomentMap_apply`: the moment map of `T²` on `ℂ²`.
* `TauCeti.Examples.ProductTorusStages.isSubmersion_firstStageProjection`,
  `TauCeti.Examples.ProductTorusStages.firstStageProjection_eq_iff`,
  `TauCeti.Examples.ProductTorusStages.mpullback_firstStageProjection`: the first reduced space is
  `(ℂ, ω)`.
* `TauCeti.Examples.ProductTorusStages.exists_smul_eq_residual`,
  `TauCeti.Examples.ProductTorusStages.mpullback_coe_residualLevel_eq_zero`: the second reduced
  space is a point.
* `TauCeti.Examples.ProductTorusStages.exists_smul_eq_torus`,
  `TauCeti.Examples.ProductTorusStages.mpullback_coe_torusLevel_eq_zero`: the direct reduced space
  is a point, and the level is a Lagrangian torus.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 24 (reduction for product groups, in stages).
* E. Meinrenken, *Symplectic geometry*, lecture notes, University of Toronto, 2000,
  Proposition 8.13 (reduction in stages for a product group).
-/

public section

noncomputable section

open Real Module Function
open scoped Manifold ContDiff

namespace TauCeti.Examples.ProductTorusStages

open ShiftingCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The model of the torus `(ℝ / 2πℤ)²`. -/
local notation "𝓘²" => ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)

/-- The torus `T² = (ℝ / 2πℤ)²`, in its multiplicative copy as a Lie group. -/
local notation "T²" => Multiplicative (Fin 2 → AddCircle (2 * π))

/-- The circle `S¹ = ℝ / 2πℤ`, in its multiplicative copy as a Lie group. -/
local notation "S¹" => Multiplicative (AddCircle (2 * π))

/-- `ℂ² = ℝ² × ℝ²`, with coordinates `z_j = q_j + i p_j`. -/
local notation "ℂ²" => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- `ℂ = ℝ¹ × ℝ¹`, with coordinate `w = q + i p`. -/
local notation "ℂ¹" => EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

/-! ### The torus action on `ℂ²` -/

/-- The torus `T²` acts on `ℂ²` factorwise, `θ • (z₀, z₁) = (e^{iθ₀} z₀, e^{iθ₁} z₁)`: the
rotation torus `TauCeti.torusRotation` at the opposite angles. -/
local instance torusSMul : SMul T² ℂ² :=
  ⟨fun θ z ↦ torusRotation (-θ.toAdd) z⟩

/-- The action of `T²` on `ℂ²` is the rotation torus at the opposite angles. -/
theorem torus_smul_eq (θ : T²) (z : ℂ²) : θ • z = torusRotation (-θ.toAdd) z :=
  (rfl)

/-- The factorwise rotations form a linear action of `T²` on `ℂ²`. -/
local instance torusDistribMulAction : DistribMulAction T² ℂ² where
  one_smul z := by rw [torus_smul_eq, toAdd_one, neg_zero, torusRotation_zero]; rfl
  mul_smul θ θ' z := by
    simp only [torus_smul_eq, toAdd_mul, neg_add, torusRotation_add, ContinuousLinearMap.comp_apply]
  smul_zero θ := by rw [torus_smul_eq, map_zero]
  smul_add θ u w := by simp only [torus_smul_eq, map_add]

/-- The torus acts by real-linear maps. -/
local instance torusSMulCommClass : SMulCommClass T² ℝ ℂ² :=
  ⟨fun θ r z ↦ by simp only [torus_smul_eq, map_smul]⟩

/-- The torus action `(θ, z) ↦ θ • z` is jointly smooth. -/
local instance torusContMDiffSMul : ContMDiffSMul 𝓘² 𝓘(ℝ, ℂ²) ∞ T² ℂ² where
  contMDiff_smul := by
    have hangle : ContMDiff 𝓘² 𝓘² ∞ fun θ : T² ↦ -θ.toAdd :=
      Multiplicative.contMDiff_toAdd.neg
    exact contMDiff_torusRotation.comp ((hangle.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The torus acts by linear symplectomorphisms of the standard symplectic form. -/
theorem stdSymplecticForm_torus_smul (θ : T²) (u w : ℂ²) :
    stdSymplecticForm (θ • u) (θ • w) = stdSymplecticForm u w :=
  stdSymplecticForm_torusRotation _ u w

/-- **The fundamental vector fields of the torus are infinitesimal rotations.** The element `ξ` of
the Lie algebra `ℝ²` of `T²` acts on `ℂ²` by `z_j ↦ i ξ_j z_j`. -/
theorem fundamentalLinearMap_torus_apply (ξ : GroupLieAlgebra 𝓘² T²) (z : ℂ²) :
    fundamentalLinearMap 𝓘² T² ℂ² ξ z = weightGenerator ξ z := by
  rw [fundamentalLinearMap_apply, mvfderiv_apply_eq_mfderiv_apply]
  have hrot : MDifferentiableAt 𝓘² 𝓘(ℝ, ℂ²)
      (fun φ : Fin 2 → AddCircle (2 * π) ↦ torusRotation φ z) 0 :=
    ((contMDiff_torusRotation.comp (contMDiff_id.prodMk contMDiff_const) : ContMDiff _ _ ∞ _)
      0).mdifferentiableAt (by simp)
  -- The multiplicative copy of the torus carries the charts of the torus, so forgetting the type
  -- tag has the identity as derivative.
  have htoAdd : HasMFDerivAt 𝓘² 𝓘² (fun θ : T² ↦ θ.toAdd) 1
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) :=
    hasMFDerivAt_id (I := 𝓘²) (1 : T²)
  have hinv : MDifferentiableAt 𝓘² 𝓘² (fun θ : T² ↦ θ⁻¹) 1 :=
    (contMDiff_inv 𝓘² 1).mdifferentiableAt one_ne_zero
  -- The orbit map is the rotation torus at the inverse angle.
  have hF : (fun θ : T² ↦ θ • z) =
      (fun φ ↦ torusRotation φ z) ∘ (fun θ : T² ↦ θ.toAdd) ∘ fun θ ↦ θ⁻¹ := by
    funext θ
    rw [torus_smul_eq, Function.comp_apply, Function.comp_apply, toAdd_inv]
  refine (congrArg (fun F : T² → ℂ² ↦ (mfderiv 𝓘² 𝓘(ℝ, ℂ²) F 1 ξ : ℂ²)) hF).trans ?_
  rw [mfderiv_comp_apply_of_eq 1 hrot (.comp_of_eq 1 htoAdd.mdifferentiableAt hinv inv_one)
      (by simp) ξ,
    mfderiv_comp_apply_of_eq 1 htoAdd.mdifferentiableAt hinv inv_one ξ,
    GroupLieAlgebra.mfderiv_inv_one_apply, htoAdd.mfderiv]
  refine (mfderiv_torusRotation_zero z (-ξ)).trans ?_
  exact congrArg (fun t : Fin 2 → ℝ ↦ weightGenerator t z) (neg_neg _)

/-- The **moment map of the torus action** on `ℂ²`: the quadratic moment map
`μ(z)(ξ) = ½ ω(ξ_V z, z)` of the linear symplectic action. -/
abbrev torusMomentMap (z : ℂ²) : Dual ℝ (GroupLieAlgebra 𝓘² T²) :=
  SymplecticForm.linearActionMomentMap 𝓘² T² stdSymplecticForm z

/-- The moment map of the torus action is a coadjoint-equivariant group-level moment map of the
standard symplectic form. -/
theorem isEquivariantMomentMap_torusMomentMap :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.IsEquivariantMomentMap
      torusMomentMap :=
  SymplecticForm.isEquivariantMomentMap_linearActionMomentMap _ stdSymplecticForm_torus_smul

/-- **The torus on `ℂ²` has moment map `μ(z)(ξ) = -½ (ξ₀ |z₀|² + ξ₁ |z₁|²)`.** -/
theorem torusMomentMap_apply (z : ℂ²) (ξ : GroupLieAlgebra 𝓘² T²) :
    torusMomentMap z ξ = -(ξ 0 * (z.1 0 ^ 2 + z.2 0 ^ 2) + ξ 1 * (z.1 1 ^ 2 + z.2 1 ^ 2)) / 2 := by
  rw [torusMomentMap, SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_torus_apply,
    stdSymplecticForm_apply]
  have h1 (j : Fin 2) := weightGenerator_apply_fst (ι := Fin 2) ξ z j
  have h2 (j : Fin 2) := weightGenerator_apply_snd (ι := Fin 2) ξ z j
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, h1, h2]
  ring

/-- **The differential of the torus moment map**:
`dμ_z(v)(ξ) = -(ξ₀ ⟪z₀, v₀⟫ + ξ₁ ⟪z₁, v₁⟫)`, for the real inner products of the coordinates. -/
theorem differential_torusMomentMap_apply (z : ℂ²) (v : TangentSpace 𝓘(ℝ, ℂ²) z)
    (ξ : GroupLieAlgebra 𝓘² T²) :
    isEquivariantMomentMap_torusMomentMap.differential z v ξ =
      -(ξ 0 * (z.1 0 * v.1 0 + z.2 0 * v.2 0) + ξ 1 * (z.1 1 * v.1 1 + z.2 1 * v.2 1)) := by
  rw [SmoothTwoForm.IsMomentMap.differential_apply_eq_eval₂,
    SymplecticForm.fromTangentSpace_constSmooth_apply,
    InfinitesimalAction.fundamental_apply, ← fundamentalLinearMap_apply_eq_fundamentalVectorField,
    fundamentalLinearMap_torus_apply, stdSymplecticForm_apply]
  have h1 (j : Fin 2) := weightGenerator_apply_fst (ι := Fin 2) ξ z j
  have h2 (j : Fin 2) := weightGenerator_apply_snd (ι := Fin 2) ξ z j
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, h1, h2,
    NormedSpace.fromTangentSpace_apply]
  ring

/-! ### The two circle factors -/

/-- The inclusion `θ ↦ (θ, 0)` of the circle as the first factor of `T²`. -/
def firstFactor : S¹ →* T² :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : Fin 2 ↦ AddCircle (2 * π)) 0)

/-- In additive notation, the first-factor inclusion is `θ ↦ Pi.single 0 θ`. -/
theorem toAdd_firstFactor (θ : S¹) : (firstFactor θ).toAdd = Pi.single 0 θ.toAdd :=
  (rfl)

/-- The projection `(θ₀, θ₁) ↦ θ₁` of `T²` onto its second factor. -/
def secondFactor : T² →* S¹ :=
  AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 ↦ AddCircle (2 * π)) 1)

/-- In additive notation, the second-factor projection is evaluation at `1`. -/
theorem toAdd_secondFactor (θ : T²) : (secondFactor θ).toAdd = θ.toAdd 1 :=
  (rfl)

/-- The second-factor projection is surjective. -/
theorem secondFactor_surjective : Surjective secondFactor := fun θ ↦
  ⟨.ofAdd (Pi.single 1 θ.toAdd), Multiplicative.toAdd.injective (by
    rw [toAdd_secondFactor, toAdd_ofAdd, Pi.single_eq_same])⟩

/-- The derivative of the first-factor inclusion is `a ↦ (a, 0)`. -/
theorem hasMFDerivAt_firstFactor (θ : S¹) :
    HasMFDerivAt 𝓘(ℝ) 𝓘² firstFactor θ
      (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]) := by
  -- The components of the first-factor inclusion, read on `ℝ / 2πℤ`, are the identity and zero.
  have h0 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun z : S¹ ↦ z.toAdd) θ (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_id (I := 𝓘(ℝ)) θ
  refine hasMFDerivAt_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      Pi.single_eq_same (M := fun _ : Fin 2 ↦ AddCircle (2 * π)) 0 z.toAdd)
  · exact (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (0 : AddCircle (2 * π))
      θ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ Pi.single_eq_of_ne
        (M := fun _ : Fin 2 ↦ AddCircle (2 * π)) (by decide : (1 : Fin 2) ≠ 0) z.toAdd)

/-- The first-factor inclusion is smooth. -/
theorem contMDiff_firstFactor : ContMDiff 𝓘(ℝ) 𝓘² ∞ firstFactor := by
  refine contMDiff_pi_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact Multiplicative.contMDiff_toAdd.congr fun z ↦
      Pi.single_eq_same (M := fun _ : Fin 2 ↦ AddCircle (2 * π)) 0 z.toAdd
  · exact (contMDiff_const (c := (0 : AddCircle (2 * π)))).congr fun z ↦ Pi.single_eq_of_ne
      (M := fun _ : Fin 2 ↦ AddCircle (2 * π)) (by decide : (1 : Fin 2) ≠ 0) z.toAdd

/-- The differential of the first-factor inclusion is `ξ ↦ (ξ, 0)`: its first component. -/
theorem firstFactor_groupLieAlgebraMap_apply_zero (ξ : GroupLieAlgebra 𝓘(ℝ) S¹) :
    firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘² ξ 0 = angularVelocity ξ := by
  rw [MonoidHom.groupLieAlgebraMap_apply, (hasMFDerivAt_firstFactor 1).mfderiv,
    angularVelocity_apply]
  rfl

/-- The differential of the first-factor inclusion is `ξ ↦ (ξ, 0)`: its second component. -/
theorem firstFactor_groupLieAlgebraMap_apply_one (ξ : GroupLieAlgebra 𝓘(ℝ) S¹) :
    firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘² ξ 1 = 0 := by
  rw [MonoidHom.groupLieAlgebraMap_apply, (hasMFDerivAt_firstFactor 1).mfderiv]
  rfl

/-- The differential of the second-factor projection is `ξ ↦ ξ₁`. -/
theorem secondFactor_groupLieAlgebraMap_apply (ξ : GroupLieAlgebra 𝓘² T²) :
    secondFactor.groupLieAlgebraMap 𝓘² 𝓘(ℝ) ξ = ξ 1 := by
  have h : HasMFDerivAt 𝓘² 𝓘(ℝ) secondFactor 1 (ContinuousLinearMap.proj 1) :=
    hasMFDerivAt_apply (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 (1 : T²)
  rw [MonoidHom.groupLieAlgebraMap_apply, h.mfderiv]
  rfl

/-! ### The moment maps of the two stages -/

/-- The torus is commutative, so its coadjoint action is trivial. -/
local instance torusIsMulCommutative : IsMulCommutative T² :=
  ⟨⟨mul_comm⟩⟩

/-- The value `c = (-½, -½)` of the moment map of `T²`, `c(ξ) = -(ξ₀ + ξ₁) / 2`. -/
def torusValue : Dual ℝ (GroupLieAlgebra 𝓘² T²) :=
  (-(1 / 2 : ℝ)) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

/-- The value `c` evaluated on `ξ`. -/
theorem torusValue_apply (ξ : GroupLieAlgebra 𝓘² T²) : torusValue ξ = -(ξ 0 + ξ 1) / 2 := by
  have h : torusValue ξ = -(1 / 2 : ℝ) * (ξ 0 + ξ 1) := rfl
  rw [h]
  ring

/-- The shifted moment map `μ - c` of the torus, a moment map since `T²` is commutative. -/
theorem isEquivariantMomentMap_torusMomentMap_sub :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.IsEquivariantMomentMap
      fun z ↦ torusMomentMap z - torusValue := by
  simpa only [sub_eq_add_neg] using isEquivariantMomentMap_torusMomentMap.add_const
    fun g ↦ Representation.isTrivial_apply _ g _

/-- The first circle acts on `ℂ²` through the first factor of `T²`, rotating `z₀`. -/
local instance firstCircleMulAction : MulAction S¹ ℂ² :=
  MulAction.compHom ℂ² firstFactor

/-- The first circle acts through the first-factor inclusion. -/
theorem firstCircle_smul_eq (θ : S¹) (z : ℂ²) : θ • z = firstFactor θ • z :=
  (rfl)

/-- The action of the first circle on `ℂ²` is jointly smooth. -/
local instance firstCircleContMDiffSMul : ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ, ℂ²) ∞ S¹ ℂ² where
  contMDiff_smul := torusContMDiffSMul.contMDiff_smul.comp
    ((contMDiff_firstFactor.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The moment map of the first circle: the restriction `x ↦ (μ x - c) ∘ dι` of the shifted
moment map of `T²` along the first-factor inclusion `ι`. -/
theorem isEquivariantMomentMap_firstCircle :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth.IsEquivariantMomentMap
      fun z ↦ (torusMomentMap z - torusValue).comp
        (firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘²).toLinearMap :=
  isEquivariantMomentMap_torusMomentMap_sub.comp_monoidHom firstFactor
    (hasMFDerivAt_firstFactor 1).mdifferentiableAt firstCircle_smul_eq

/-- The residual circle acts on `ℂ` by `θ • w = e^{iθ} w`. -/
local instance residualDistribMulAction : DistribMulAction S¹ ℂ¹ :=
  circleDistribMulAction

/-- The residual circle acts by real-linear maps. -/
local instance residualSMulCommClass : SMulCommClass S¹ ℝ ℂ¹ :=
  circleSMulCommClass

/-- The action of the residual circle on `ℂ` is jointly smooth. -/
local instance residualContMDiffSMul : ContMDiffSMul 𝓘(ℝ) 𝓘(ℝ, ℂ¹) ∞ S¹ ℂ¹ :=
  circleContMDiffSMul

/-- The moment map `-½ (|w|² - 1)` of the residual circle on `ℂ`: the moment map
`TauCeti.Examples.ShiftingCircle.circleMomentMap` of the circle, shifted by `½`, so that its zero
level is the level `-½` of the circle. -/
abbrev residualMomentMap (w : ℂ¹) : Dual ℝ (GroupLieAlgebra 𝓘(ℝ) S¹) :=
  circleMomentMap w + (1 / 2 : ℝ) • angularVelocity

/-- The shifted circle moment map is a coadjoint-equivariant group-level moment map. -/
theorem isEquivariantMomentMap_residualMomentMap :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).constSmooth.IsEquivariantMomentMap
      residualMomentMap :=
  isEquivariantMomentMap_circleMomentMap.add_const fun g ↦ Representation.isTrivial_apply _ g _

/-! ### The differentials and the levels -/

/-- The shifted moment map of the torus: `(μ z - c)(ξ) = -(ξ₀ (|z₀|² - 1) + ξ₁ (|z₁|² - 1)) / 2`. -/
theorem torusMomentMap_sub_apply (z : ℂ²) (ξ : GroupLieAlgebra 𝓘² T²) :
    (torusMomentMap z - torusValue) ξ =
      -(ξ 0 * (z.1 0 ^ 2 + z.2 0 ^ 2 - 1) + ξ 1 * (z.1 1 ^ 2 + z.2 1 ^ 2 - 1)) / 2 := by
  rw [LinearMap.sub_apply, torusMomentMap_apply, torusValue_apply]
  ring

/-- The moment map of the first circle is `a ↦ -a (|z₀|² - 1) / 2`. -/
theorem firstCircleMomentMap_apply (z : ℂ²) (a : GroupLieAlgebra 𝓘(ℝ) S¹) :
    (torusMomentMap z - torusValue).comp (firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘²).toLinearMap a =
      -(angularVelocity a * (z.1 0 ^ 2 + z.2 0 ^ 2 - 1)) / 2 := by
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, torusMomentMap_sub_apply,
    firstFactor_groupLieAlgebraMap_apply_zero, firstFactor_groupLieAlgebraMap_apply_one]
  ring

/-- The moment map of the residual circle is `a ↦ -a (|w|² - 1) / 2`. -/
theorem residualMomentMap_apply (w : ℂ¹) (a : GroupLieAlgebra 𝓘(ℝ) S¹) :
    residualMomentMap w a = -(angularVelocity a * (w.1 0 ^ 2 + w.2 0 ^ 2 - 1)) / 2 := by
  rw [LinearMap.add_apply, circleMomentMap_eq_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Fin.sum_univ_one, smul_eq_mul, smul_eq_mul]
  ring

/-- **The first-stage level** `μ_K⁻¹(0)` is `{|z₀| = 1}`, the level `-½` of the first circle. -/
theorem mem_levelSubMulAction_firstCircle_iff {z : ℂ²} :
    z ∈ isEquivariantMomentMap_firstCircle.levelSubMulAction 0 ↔ z.1 0 ^ 2 + z.2 0 ^ 2 = 1 := by
  rw [SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction]
  constructor
  · intro h
    obtain ⟨e, he⟩ : ∃ a : GroupLieAlgebra 𝓘(ℝ) S¹, angularVelocity a = 1 :=
      ⟨(1 : ℝ), angularVelocity_apply _⟩
    have h1 := firstCircleMomentMap_apply z e
    rw [h, LinearMap.zero_apply, he] at h1
    linarith
  · intro h
    refine LinearMap.ext fun a ↦ ?_
    rw [firstCircleMomentMap_apply, LinearMap.zero_apply, h, sub_self, mul_zero, neg_zero,
      zero_div]

/-- **The residual level** `μ₁⁻¹(0)` is the unit circle `{|w| = 1}` of `ℂ`. -/
theorem mem_levelSubMulAction_residual_iff {w : ℂ¹} :
    w ∈ isEquivariantMomentMap_residualMomentMap.levelSubMulAction 0 ↔
      w.1 0 ^ 2 + w.2 0 ^ 2 = 1 := by
  rw [SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction]
  constructor
  · intro h
    obtain ⟨e, he⟩ : ∃ a : GroupLieAlgebra 𝓘(ℝ) S¹, angularVelocity a = 1 :=
      ⟨(1 : ℝ), angularVelocity_apply _⟩
    have h1 := residualMomentMap_apply w e
    rw [h, LinearMap.zero_apply, he] at h1
    linarith
  · intro h
    refine LinearMap.ext fun a ↦ ?_
    rw [residualMomentMap_apply, LinearMap.zero_apply, h, sub_self, mul_zero, neg_zero,
      zero_div]

/-- **The direct level** `μ⁻¹(c)` at `c = (-½, -½)` is the torus `{|z₀| = |z₁| = 1}`. -/
theorem mem_levelSubMulAction_torus_iff {z : ℂ²} :
    z ∈ isEquivariantMomentMap_torusMomentMap.levelSubMulAction torusValue ↔
      z.1 0 ^ 2 + z.2 0 ^ 2 = 1 ∧ z.1 1 ^ 2 + z.2 1 ^ 2 = 1 := by
  rw [SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction, ← sub_eq_zero]
  constructor
  · intro h
    obtain ⟨e₀, he₀⟩ : ∃ ξ : GroupLieAlgebra 𝓘² T², ξ 0 = 1 ∧ ξ 1 = 0 :=
      ⟨(Pi.single 0 1 : Fin 2 → ℝ), by simp, by simp⟩
    obtain ⟨e₁, he₁⟩ : ∃ ξ : GroupLieAlgebra 𝓘² T², ξ 0 = 0 ∧ ξ 1 = 1 :=
      ⟨(Pi.single 1 1 : Fin 2 → ℝ), by simp, by simp⟩
    have h0 := torusMomentMap_sub_apply z e₀
    have h1 := torusMomentMap_sub_apply z e₁
    rw [h, LinearMap.zero_apply, he₀.1, he₀.2] at h0
    rw [h, LinearMap.zero_apply, he₁.1, he₁.2] at h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine LinearMap.ext fun ξ ↦ ?_
    rw [torusMomentMap_sub_apply, LinearMap.zero_apply, h0, h1]
    ring

/-- The differential of the moment map of the first circle: `dμ_K(v)(a) = -a ⟪z₀, v₀⟫`. -/
theorem differential_firstCircle_apply (z : ℂ²) (v : TangentSpace 𝓘(ℝ, ℂ²) z)
    (a : GroupLieAlgebra 𝓘(ℝ) S¹) :
    isEquivariantMomentMap_firstCircle.differential z v a =
      -(angularVelocity a * (z.1 0 * v.1 0 + z.2 0 * v.2 0)) := by
  -- The differential of the restriction is that of the shifted moment map at `dι a`, which is
  -- that of the moment map itself.
  have h : isEquivariantMomentMap_firstCircle.differential z v a =
      isEquivariantMomentMap_torusMomentMap_sub.differential z v
        (firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘² a) := by
    rw [SmoothTwoForm.IsMomentMap.differential_apply, SmoothTwoForm.IsMomentMap.differential_apply]
    rfl
  rw [h, isEquivariantMomentMap_torusMomentMap_sub.toIsMomentMap.differential_eq_differential
      isEquivariantMomentMap_torusMomentMap.toIsMomentMap, differential_torusMomentMap_apply,
    firstFactor_groupLieAlgebraMap_apply_zero, firstFactor_groupLieAlgebraMap_apply_one]
  ring

/-- The differential of the moment map of the residual circle: `dμ₁(v)(a) = -a ⟪w, v⟫`. -/
theorem differential_residual_apply (w : ℂ¹) (v : TangentSpace 𝓘(ℝ, ℂ¹) w)
    (a : GroupLieAlgebra 𝓘(ℝ) S¹) :
    isEquivariantMomentMap_residualMomentMap.differential w v a =
      -(angularVelocity a * (w.1 0 * v.1 0 + w.2 0 * v.2 0)) := by
  rw [isEquivariantMomentMap_residualMomentMap.toIsMomentMap.differential_eq_differential
      isEquivariantMomentMap_circleMomentMap.toIsMomentMap,
    SmoothTwoForm.IsMomentMap.differential_apply_eq_eval₂,
    SymplecticForm.fromTangentSpace_constSmooth_apply, InfinitesimalAction.fundamental_apply,
    ← fundamentalLinearMap_apply_eq_fundamentalVectorField, fundamentalLinearMap_circle_apply,
    stdSymplecticForm_apply]
  have h1 := weightGenerator_apply_fst (ι := Fin 1) (fun _ ↦ angularVelocity a) w 0
  have h2 := weightGenerator_apply_snd (ι := Fin 1) (fun _ ↦ angularVelocity a) w 0
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, h1, h2,
    NormedSpace.fromTangentSpace_apply]
  ring

/-! ### The actions on real representatives of the angles -/

/-- On real representatives `t` of the angles, `T²` acts by the rotation `weightRotation t`. -/
theorem torus_smul_ofAdd_coe (t : Fin 2 → ℝ) (z : ℂ²) :
    (Multiplicative.ofAdd (fun j ↦ (t j : AddCircle (2 * π))) : T²) • z = weightRotation t z := by
  have h : -(fun j ↦ (t j : AddCircle (2 * π))) = fun j ↦ ((-t j : ℝ) : AddCircle (2 * π)) := by
    funext j
    simp
  rw [torus_smul_eq, toAdd_ofAdd, h, torusRotation_coe (fun j ↦ -t j)]
  congr 2
  funext j
  simp

/-- On a real representative `t`, the first circle rotates `z₀` by `t` and fixes `z₁`. -/
theorem firstCircle_smul_ofAdd_coe (t : ℝ) (z : ℂ²) :
    (Multiplicative.ofAdd (t : AddCircle (2 * π)) : S¹) • z = weightRotation (Pi.single 0 t) z := by
  have h : firstFactor (.ofAdd (t : AddCircle (2 * π))) =
      .ofAdd (fun j ↦ ((Pi.single (M := fun _ : Fin 2 ↦ ℝ) 0 t j : ℝ) : AddCircle (2 * π))) := by
    refine Multiplicative.toAdd.injective (funext fun j ↦ ?_)
    rw [toAdd_firstFactor, toAdd_ofAdd, toAdd_ofAdd]
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj]
  rw [firstCircle_smul_eq, h, torus_smul_ofAdd_coe]

/-- On a real representative `t`, the residual circle rotates `ℂ` by `t`. -/
theorem residual_smul_ofAdd_coe (t : ℝ) (w : ℂ¹) :
    (Multiplicative.ofAdd (t : AddCircle (2 * π)) : S¹) • w = weightRotation (fun _ ↦ t) w :=
  (smul_eq_circleRotation _ w).trans (by rw [circleRotation_ofAdd_coe])

/-- Two vectors of the plane orthogonal to a unit vector are parallel. -/
private theorem mul_sub_mul_eq_zero_of_inner_eq_zero {q p a b c d : ℝ} (h : q ^ 2 + p ^ 2 = 1)
    (h₁ : q * a + p * b = 0) (h₂ : q * c + p * d = 0) : a * d - b * c = 0 := by
  linear_combination (q * d - p * c) * h₁ + (p * a - q * b) * h₂ - (a * d - b * c) * h

/-! ### Regularity -/

/-- The first circle acts freely on its level `|z₀| = 1`. -/
theorem stabilizer_firstCircle_eq_bot {z : ℂ²} (hz : z.1 0 ^ 2 + z.2 0 ^ 2 = 1) :
    MulAction.stabilizer S¹ z = ⊥ := by
  refine eq_bot_iff.2 fun θ hθ ↦ ?_
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd θ)
  obtain rfl : Multiplicative.ofAdd (t : AddCircle (2 * π)) = θ :=
    Multiplicative.toAdd.injective ht
  rw [MulAction.mem_stabilizer_iff, firstCircle_smul_ofAdd_coe] at hθ
  have hz0 : z.1 0 ≠ 0 ∨ z.2 0 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hz
    norm_num at hz
  obtain ⟨k, hk⟩ := (weightRotation_apply_eq_self_iff _ z).1 hθ 0 hz0
  rw [Pi.single_eq_same] at hk
  rw [Subgroup.mem_bot, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    AddCircle.coe_eq_zero_iff]
  exact ⟨k, by rw [zsmul_eq_mul, hk]⟩

/-- The residual circle acts freely on the unit circle of `ℂ`. -/
theorem stabilizer_residual_eq_bot {w : ℂ¹} (hw : w.1 0 ^ 2 + w.2 0 ^ 2 = 1) :
    MulAction.stabilizer S¹ w = ⊥ := by
  refine eq_bot_iff.2 fun θ hθ ↦ ?_
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd θ)
  obtain rfl : Multiplicative.ofAdd (t : AddCircle (2 * π)) = θ :=
    Multiplicative.toAdd.injective ht
  rw [MulAction.mem_stabilizer_iff, residual_smul_ofAdd_coe] at hθ
  have hw0 : w.1 0 ≠ 0 ∨ w.2 0 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hw
    norm_num at hw
  obtain ⟨k, hk⟩ := (weightRotation_apply_eq_self_iff _ w).1 hθ 0 hw0
  rw [Subgroup.mem_bot, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    AddCircle.coe_eq_zero_iff]
  exact ⟨k, by rw [zsmul_eq_mul, hk]⟩

/-- **The first-stage level is regular**: the moment map of the first circle is a submersion
along `|z₀| = 1`. -/
theorem differential_firstCircle_surjective (z : ℂ²)
    (hz : (torusMomentMap z - torusValue).comp
      (firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘²).toLinearMap = 0) :
    Surjective (isEquivariantMomentMap_firstCircle.differential z) :=
  isEquivariantMomentMap_firstCircle.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    ((SymplecticForm.isNondegenerate_constSmooth _).nondegenerate_bilinFormAt z)
    (stabilizer_firstCircle_eq_bot (mem_levelSubMulAction_firstCircle_iff.1
      (isEquivariantMomentMap_firstCircle.mem_levelSubMulAction.2 hz)))

/-- **The residual level is regular**: the moment map of the residual circle is a submersion along
the unit circle. -/
theorem differential_residual_surjective (w : ℂ¹) (hw : residualMomentMap w = 0) :
    Surjective (isEquivariantMomentMap_residualMomentMap.differential w) :=
  SmoothTwoForm.IsMomentMap.differential_surjective_of_stabilizer_eq_bot
    isEquivariantMomentMap_residualMomentMap.toIsMomentMap
    ((SymplecticForm.isNondegenerate_constSmooth _).nondegenerate_bilinFormAt w)
    (stabilizer_residual_eq_bot (mem_levelSubMulAction_residual_iff.1
      (isEquivariantMomentMap_residualMomentMap.mem_levelSubMulAction.2 hw)))

/-- The first-stage level has dimension `4 - 1 = 3`. -/
theorem finrank_firstStage :
    finrank ℝ ℂ² - finrank ℝ (GroupLieAlgebra 𝓘(ℝ) S¹) = 3 := by
  have h : finrank ℝ (GroupLieAlgebra 𝓘(ℝ) S¹) = 1 := finrank_self ℝ
  rw [h]
  simp

/-- The residual level has dimension `2 - 1 = 1`. -/
theorem finrank_residual :
    finrank ℝ ℂ¹ - finrank ℝ (GroupLieAlgebra 𝓘(ℝ) S¹) = 1 := by
  have h : finrank ℝ (GroupLieAlgebra 𝓘(ℝ) S¹) = 1 := finrank_self ℝ
  rw [h]
  simp

/-- The direct level has dimension `4 - 2 = 2`. -/
theorem finrank_torus :
    finrank ℝ ℂ² - finrank ℝ (GroupLieAlgebra 𝓘² T²) = 2 := by
  have h : finrank ℝ (GroupLieAlgebra 𝓘² T²) = 2 := by
    simp
  rw [h]
  simp

/-! ### The first stage: reduction by the first circle -/

/-- The projection `(z₀, z₁) ↦ z₁` of `ℂ²` onto its second coordinate. -/
def secondCoordinate : ℂ² →L[ℝ] ℂ¹ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.toLp 2 fun _ ↦ z.1 1, WithLp.toLp 2 fun _ ↦ z.2 1)
      map_add' := fun z w ↦ by ext <;> simp
      map_smul' := fun a z ↦ by ext <;> simp }

/-- The `q`-coordinate of the projection to the second coordinate. -/
@[simp]
theorem secondCoordinate_apply_fst (z : ℂ²) (i : Fin 1) : (secondCoordinate z).1 i = z.1 1 :=
  (rfl)

/-- The `p`-coordinate of the projection to the second coordinate. -/
@[simp]
theorem secondCoordinate_apply_snd (z : ℂ²) (i : Fin 1) : (secondCoordinate z).2 i = z.2 1 :=
  (rfl)

/-- The standard symplectic form of `ℂ²` splits as the sum of those of its two coordinates. -/
theorem stdSymplecticForm_secondCoordinate (a b : ℂ²) :
    stdSymplecticForm (secondCoordinate a) (secondCoordinate b) =
      stdSymplecticForm a b - (a.1 0 * b.2 0 - a.2 0 * b.1 0) := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    RCLike.inner_apply, conj_trivial, secondCoordinate_apply_fst, secondCoordinate_apply_snd]
  ring

/-- The first-stage level `μ_K⁻¹(0) = {|z₀| = 1}`. -/
local notation "Z₁" => isEquivariantMomentMap_firstCircle.levelSubMulAction 0

/-- The atlas of the first-stage level, a regular level of dimension `4 - 1 = 3`. -/
local notation "firstStageAtlas" => isEquivariantMomentMap_firstCircle.levelSubMulActionChartedSpace
  0 differential_firstCircle_surjective finrank_firstStage

/-- The **first-stage projection** `π₁ : {|z₀| = 1} → ℂ`, `(z₀, z₁) ↦ z₁`. -/
def firstStageProjection (z : Z₁) : ℂ¹ :=
  secondCoordinate z

/-- The first-stage projection is the projection to the second coordinate. -/
theorem firstStageProjection_apply (z : Z₁) : firstStageProjection z = secondCoordinate z :=
  (rfl)

/-- Every `w ∈ ℂ` is the second coordinate of `(1, w)` on the first-stage level. -/
theorem firstStageProjection_surjective : Surjective firstStageProjection := fun w ↦ by
  refine ⟨⟨(WithLp.toLp 2 ![1, w.1 0], WithLp.toLp 2 ![0, w.2 0]),
    mem_levelSubMulAction_firstCircle_iff.2 (by simp)⟩, ?_⟩
  ext i <;> obtain rfl := Subsingleton.elim i 0 <;> simp [firstStageProjection]

/-- **The fibres of the first-stage projection are the orbits of the first circle.** -/
theorem firstStageProjection_eq_iff (z z' : Z₁) :
    firstStageProjection z = firstStageProjection z' ↔ ∃ k : S¹, k • (z' : ℂ²) = z := by
  have hz := mem_levelSubMulAction_firstCircle_iff.1 z.property
  have hz' := mem_levelSubMulAction_firstCircle_iff.1 z'.property
  have key : firstStageProjection z = firstStageProjection z' ↔
      (z : ℂ²).1 1 = (z' : ℂ²).1 1 ∧ (z : ℂ²).2 1 = (z' : ℂ²).2 1 := by
    simp only [firstStageProjection_apply, Prod.ext_iff, PiLp.ext_iff, Fin.forall_fin_one,
      secondCoordinate_apply_fst, secondCoordinate_apply_snd]
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    -- A rotation of `ℂ²` carries `z'` to `z`; only its first angle matters.
    obtain ⟨θ, hθ⟩ := (exists_weightRotation_apply_eq_iff (z' : ℂ²) z).2
      (Fin.forall_fin_two.2 ⟨by rw [hz, hz'], by rw [h1, h2]⟩)
    have hθ₁ := congrArg (fun x : ℂ² ↦ x.1 0) hθ
    have hθ₂ := congrArg (fun x : ℂ² ↦ x.2 0) hθ
    refine ⟨.ofAdd (θ 0 : AddCircle (2 * π)), ?_⟩
    rw [firstCircle_smul_ofAdd_coe]
    refine Prod.ext (PiLp.ext ?_) (PiLp.ext ?_) <;> refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa using hθ₁
    · simp [h1]
    · simpa using hθ₂
    · simp [h2]
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd k)
    obtain rfl : Multiplicative.ofAdd (t : AddCircle (2 * π)) = k :=
      Multiplicative.toAdd.injective ht
    rw [firstCircle_smul_ofAdd_coe] at hk
    rw [← hk]
    constructor <;> simp

/-- **The first-stage projection is equivariant** for the second-factor projection
`p : T² → S¹`: `π₁ (g • z) = p g • π₁ z`. -/
theorem firstStageProjection_smul (g : T²) (z z' : Z₁) (hz : (z' : ℂ²) = g • (z : ℂ²)) :
    firstStageProjection z' = secondFactor g • firstStageProjection z := by
  obtain ⟨t, ht⟩ := AddCircle.exists_pi_coe_eq g.toAdd
  have hg : g = .ofAdd fun j ↦ (t j : AddCircle (2 * π)) := by
    rw [ht, ofAdd_toAdd]
  have hpg : secondFactor g = .ofAdd (t 1 : AddCircle (2 * π)) := by
    rw [hg]
    rfl
  rw [hpg, residual_smul_ofAdd_coe, firstStageProjection_apply, firstStageProjection_apply, hz,
    hg, torus_smul_ofAdd_coe]
  ext i <;> obtain rfl := Subsingleton.elim i 0 <;> simp

/-- **The residual moment map**: on the first-stage level, `μ₁ (π₁ z) ∘ dp = μ z - c`. -/
theorem residualMomentMap_firstStageProjection_comp (z : Z₁) :
    (residualMomentMap (firstStageProjection z)).comp
        (secondFactor.groupLieAlgebraMap 𝓘² 𝓘(ℝ)).toLinearMap =
      torusMomentMap z - torusValue := by
  have hz := mem_levelSubMulAction_firstCircle_iff.1 z.property
  refine LinearMap.ext fun ξ ↦ ?_
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, residualMomentMap_apply,
    angularVelocity_apply, secondFactor_groupLieAlgebraMap_apply, torusMomentMap_sub_apply, hz,
    firstStageProjection_apply]
  simp

/-- A tangent vector `v` of the first-stage level at `z` is orthogonal to `z₀`. -/
private theorem inner_fst_eq_zero_of_mem_ker {z : ℂ²} {v : TangentSpace 𝓘(ℝ, ℂ²) z}
    (hv : isEquivariantMomentMap_firstCircle.differential z v = 0) :
    z.1 0 * v.1 0 + z.2 0 * v.2 0 = 0 := by
  obtain ⟨e, he⟩ : ∃ a : GroupLieAlgebra 𝓘(ℝ) S¹, angularVelocity a = 1 :=
    ⟨(1 : ℝ), angularVelocity_apply _⟩
  have h := differential_firstCircle_apply z v e
  rw [hv, LinearMap.zero_apply, he] at h
  linarith

/-- **The first-stage projection is a submersion.** -/
theorem isSubmersion_firstStageProjection :
    letI := firstStageAtlas
    Manifold.IsSubmersion 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ¹) ∞ firstStageProjection := by
  let := firstStageAtlas
  have := isEquivariantMomentMap_firstCircle.isManifold_levelSubMulAction
    differential_firstCircle_surjective finrank_firstStage
  have : IsManifold 𝓘(ℝ, Fin 3 → ℝ) 1 Z₁ := IsManifold.of_le (n := ∞) (by simp)
  have hemb := isEquivariantMomentMap_firstCircle.isSmoothEmbedding_coe_levelSubMulAction
    differential_firstCircle_surjective finrank_firstStage
  have hπ : (firstStageProjection : Z₁ → ℂ¹) = secondCoordinate ∘ Subtype.val := rfl
  refine (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv
    (hπ ▸ secondCoordinate.contMDiff.comp hemb.contMDiff) (by simp) fun z w ↦ ?_).isSubmersion
  -- The vector `(0, w)` is tangent to the level, and projects to `w`.
  let v : TangentSpace 𝓘(ℝ, ℂ²) (z : ℂ²) := (WithLp.toLp 2 ![0, w.1 0], WithLp.toLp 2 ![0, w.2 0])
  have hv : v ∈ LinearMap.ker (isEquivariantMomentMap_firstCircle.differential z) := by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun a ↦ ?_)
    rw [differential_firstCircle_apply]
    simp [v]
  rw [← isEquivariantMomentMap_firstCircle.range_mfderiv_coe_levelSubMulAction
    differential_firstCircle_surjective finrank_firstStage] at hv
  obtain ⟨u, hu⟩ := hv
  refine ⟨u, ?_⟩
  rw [hπ, mfderiv_comp z secondCoordinate.mdifferentiableAt
    (hemb.contMDiff.mdifferentiableAt (by simp)), secondCoordinate.mfderiv_eq]
  rw [ContinuousLinearMap.coe_coe] at hu
  refine (congrArg secondCoordinate hu).trans ?_
  ext i <;> obtain rfl := Subsingleton.elim i 0 <;> simp [v]

/-- **The first-stage reduced form is the standard form of `ℂ`**: the first-stage projection
pulls the standard symplectic form of `ℂ` back to the restriction of the standard symplectic form
of `ℂ²` to the level `|z₀| = 1`. -/
theorem mpullback_firstStageProjection :
    letI := firstStageAtlas
    haveI := isEquivariantMomentMap_firstCircle.isManifold_levelSubMulAction
      differential_firstCircle_surjective finrank_firstStage
    SmoothForm.mpullback firstStageProjection isSubmersion_firstStageProjection.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).constSmooth =
      SmoothForm.mpullback Subtype.val
        (isEquivariantMomentMap_firstCircle.isSmoothEmbedding_coe_levelSubMulAction
          differential_firstCircle_surjective finrank_firstStage).contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth := by
  let := firstStageAtlas
  have := isEquivariantMomentMap_firstCircle.isManifold_levelSubMulAction
    differential_firstCircle_surjective finrank_firstStage
  have : IsManifold 𝓘(ℝ, Fin 3 → ℝ) 1 Z₁ := IsManifold.of_le (n := ∞) (by simp)
  have hemb := isEquivariantMomentMap_firstCircle.isSmoothEmbedding_coe_levelSubMulAction
    differential_firstCircle_surjective finrank_firstStage
  have hπ : (firstStageProjection : Z₁ → ℂ¹) = secondCoordinate ∘ Subtype.val := rfl
  have hker (z : Z₁) (u) : isEquivariantMomentMap_firstCircle.differential z
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ²) Subtype.val z u) = 0 := by
    have := (isEquivariantMomentMap_firstCircle.range_mfderiv_coe_levelSubMulAction
      differential_firstCircle_surjective finrank_firstStage z).le ⟨u, rfl⟩
    exact LinearMap.mem_ker.1 this
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    SymplecticForm.fromTangentSpace_constSmooth_apply,
    SymplecticForm.fromTangentSpace_constSmooth_apply, hπ,
    mfderiv_comp z secondCoordinate.mdifferentiableAt
      (hemb.contMDiff.mdifferentiableAt (by simp)), secondCoordinate.mfderiv_eq]
  have hz := mem_levelSubMulAction_firstCircle_iff.1 z.property
  have ha := inner_fst_eq_zero_of_mem_ker (hker z u)
  have hb := inner_fst_eq_zero_of_mem_ker (hker z v)
  have h0 := mul_sub_mul_eq_zero_of_inner_eq_zero hz ha hb
  -- Both sides are evaluated on the same vectors of the model space `ℂ²`.
  exact (stdSymplecticForm_secondCoordinate _ _).trans (sub_eq_self.2 h0)

/-! ### The second stage: reduction of `ℂ` by the residual circle -/

/-- The residual level `μ₁⁻¹(0)`, the unit circle of `ℂ`. -/
local notation "Z₂" => isEquivariantMomentMap_residualMomentMap.levelSubMulAction 0

/-- The atlas of the residual level, a regular level of dimension `2 - 1 = 1`. -/
local notation "residualAtlas" =>
  isEquivariantMomentMap_residualMomentMap.levelSubMulActionChartedSpace 0
    differential_residual_surjective finrank_residual

/-- **The residual circle acts transitively on its level**, the unit circle of `ℂ`: the second
reduced space is a point. -/
theorem exists_smul_eq_residual (y y' : Z₂) : ∃ r : S¹, r • (y' : ℂ¹) = y := by
  have hy := mem_levelSubMulAction_residual_iff.1 y.property
  have hy' := mem_levelSubMulAction_residual_iff.1 y'.property
  obtain ⟨θ, hθ⟩ := (exists_weightRotation_apply_eq_iff (y' : ℂ¹) y).2 fun j ↦ by
    obtain rfl := Subsingleton.elim j 0
    rw [hy, hy']
  refine ⟨.ofAdd (θ 0 : AddCircle (2 * π)), ?_⟩
  rw [residual_smul_ofAdd_coe, ← hθ, show (fun _ : Fin 1 ↦ θ 0) = θ from
    funext fun j ↦ by rw [Subsingleton.elim j 0]]

/-- The map from the residual level to the point is a submersion. -/
theorem isSubmersion_residualLevel_const :
    letI := residualAtlas
    Manifold.IsSubmersion 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, PUnit.{1}) ∞ fun _ : Z₂ ↦ PUnit.unit := by
  let := residualAtlas
  have := isEquivariantMomentMap_residualMomentMap.isManifold_levelSubMulAction
    differential_residual_surjective finrank_residual
  exact (contMDiff_const.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    fun _ _ ↦ ⟨0, Subsingleton.elim (α := PUnit.{1}) _ _⟩).isSubmersion

/-- The standard symplectic form of `ℂ`: `ω(a, b) = a_q b_p - a_p b_q`. -/
theorem stdSymplecticForm_fin_one (a b : ℂ¹) :
    stdSymplecticForm a b = a.1 0 * b.2 0 - a.2 0 * b.1 0 := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- A tangent vector `v` of the residual level at `w` is orthogonal to `w`. -/
private theorem inner_eq_zero_of_mem_ker_residual {w : ℂ¹} {v : TangentSpace 𝓘(ℝ, ℂ¹) w}
    (hv : isEquivariantMomentMap_residualMomentMap.differential w v = 0) :
    w.1 0 * v.1 0 + w.2 0 * v.2 0 = 0 := by
  obtain ⟨e, he⟩ : ∃ a : GroupLieAlgebra 𝓘(ℝ) S¹, angularVelocity a = 1 :=
    ⟨(1 : ℝ), angularVelocity_apply _⟩
  have h := differential_residual_apply w v e
  rw [hv, LinearMap.zero_apply, he] at h
  linarith

/-- **The residual level is isotropic**: the standard symplectic form of `ℂ` restricts to zero on
the unit circle, so the second reduced form on the point pulls back to the restriction of the first
reduced form. -/
theorem mpullback_coe_residualLevel_eq_zero :
    letI := residualAtlas
    haveI := isEquivariantMomentMap_residualMomentMap.isManifold_levelSubMulAction
      differential_residual_surjective finrank_residual
    SmoothForm.mpullback Subtype.val
        (isEquivariantMomentMap_residualMomentMap.isSmoothEmbedding_coe_levelSubMulAction
          differential_residual_surjective finrank_residual).contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 1))).constSmooth = 0 := by
  let := residualAtlas
  have := isEquivariantMomentMap_residualMomentMap.isManifold_levelSubMulAction
    differential_residual_surjective finrank_residual
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 Z₂ := IsManifold.of_le (n := ∞) (by simp)
  have hker (y : Z₂) (u) : isEquivariantMomentMap_residualMomentMap.differential y
      (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℂ¹) Subtype.val y u) = 0 :=
    LinearMap.mem_ker.1
      ((isEquivariantMomentMap_residualMomentMap.range_mfderiv_coe_levelSubMulAction
        differential_residual_surjective finrank_residual y).le ⟨u, rfl⟩)
  refine SmoothBundleForm.ext_eval₂ fun y u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SymplecticForm.fromTangentSpace_constSmooth_apply]
  have h0 := mul_sub_mul_eq_zero_of_inner_eq_zero
    (mem_levelSubMulAction_residual_iff.1 y.property)
    (inner_eq_zero_of_mem_ker_residual (hker y u)) (inner_eq_zero_of_mem_ker_residual (hker y v))
  refine ((stdSymplecticForm_fin_one _ _).trans h0).trans ?_
  simp [SmoothBundleForm.eval₂_apply]

/-! ### The direct reduction by the torus -/

/-- The direct level `μ⁻¹(c) = {|z₀| = |z₁| = 1}`. -/
local notation "Zc" => isEquivariantMomentMap_torusMomentMap.levelSubMulAction torusValue

/-- The torus acts freely on its level `|z₀| = |z₁| = 1`. -/
theorem stabilizer_torus_eq_bot {z : ℂ²}
    (hz : z.1 0 ^ 2 + z.2 0 ^ 2 = 1 ∧ z.1 1 ^ 2 + z.2 1 ^ 2 = 1) :
    MulAction.stabilizer T² z = ⊥ := by
  refine eq_bot_iff.2 fun θ hθ ↦ ?_
  obtain ⟨t, ht⟩ := AddCircle.exists_pi_coe_eq θ.toAdd
  have hθt : θ = .ofAdd fun j ↦ (t j : AddCircle (2 * π)) := by
    rw [ht, ofAdd_toAdd]
  rw [MulAction.mem_stabilizer_iff, hθt, torus_smul_ofAdd_coe] at hθ
  rw [Subgroup.mem_bot, hθt, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  funext j
  have hj := (Fin.forall_fin_two (p := fun j ↦ z.1 j ^ 2 + z.2 j ^ 2 = 1)).2 hz j
  have hne : z.1 j ≠ 0 ∨ z.2 j ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    rw [h.1, h.2] at hj
    norm_num at hj
  obtain ⟨k, hk⟩ := (weightRotation_apply_eq_self_iff _ z).1 hθ j hne
  rw [Pi.zero_apply, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by rw [zsmul_eq_mul, hk]⟩

/-- **The direct level is regular.** -/
theorem differential_torus_surjective (z : ℂ²) (hz : torusMomentMap z = torusValue) :
    Surjective (isEquivariantMomentMap_torusMomentMap.differential z) :=
  SmoothTwoForm.IsMomentMap.differential_surjective_of_stabilizer_eq_bot
    isEquivariantMomentMap_torusMomentMap.toIsMomentMap
    ((SymplecticForm.isNondegenerate_constSmooth _).nondegenerate_bilinFormAt z)
    (stabilizer_torus_eq_bot (mem_levelSubMulAction_torus_iff.1
      (isEquivariantMomentMap_torusMomentMap.mem_levelSubMulAction.2 hz)))

/-- The atlas of the direct level, a regular level of dimension `4 - 2 = 2`. -/
local notation "torusAtlas" =>
  isEquivariantMomentMap_torusMomentMap.levelSubMulActionChartedSpace torusValue
    differential_torus_surjective finrank_torus

/-- **The torus acts transitively on its level**: the direct reduced space is a point. -/
theorem exists_smul_eq_torus (z z' : Zc) : ∃ g : T², g • (z' : ℂ²) = z := by
  obtain ⟨hz₀, hz₁⟩ := mem_levelSubMulAction_torus_iff.1 z.property
  obtain ⟨hz₀', hz₁'⟩ := mem_levelSubMulAction_torus_iff.1 z'.property
  obtain ⟨θ, hθ⟩ := (exists_weightRotation_apply_eq_iff (z' : ℂ²) z).2
    (Fin.forall_fin_two.2 ⟨by rw [hz₀, hz₀'], by rw [hz₁, hz₁']⟩)
  exact ⟨.ofAdd fun j ↦ (θ j : AddCircle (2 * π)), by rw [torus_smul_ofAdd_coe, hθ]⟩

/-- The map from the direct level to the point is a submersion. -/
theorem isSubmersion_torusLevel_const :
    letI := torusAtlas
    Manifold.IsSubmersion 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, PUnit.{1}) ∞ fun _ : Zc ↦ PUnit.unit := by
  let := torusAtlas
  have := isEquivariantMomentMap_torusMomentMap.isManifold_levelSubMulAction
    differential_torus_surjective finrank_torus
  exact (contMDiff_const.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    fun _ _ ↦ ⟨0, Subsingleton.elim (α := PUnit.{1}) _ _⟩).isSubmersion

/-- The standard symplectic form of `ℂ²` in coordinates. -/
theorem stdSymplecticForm_fin_two (a b : ℂ²) :
    stdSymplecticForm a b =
      (a.1 0 * b.2 0 - a.2 0 * b.1 0) + (a.1 1 * b.2 1 - a.2 1 * b.1 1) := by
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  ring

/-- A tangent vector `v` of the direct level at `z` is orthogonal to both coordinates of `z`. -/
private theorem inner_eq_zero_of_mem_ker_torus {z : ℂ²} {v : TangentSpace 𝓘(ℝ, ℂ²) z}
    (hv : isEquivariantMomentMap_torusMomentMap.differential z v = 0) :
    z.1 0 * v.1 0 + z.2 0 * v.2 0 = 0 ∧ z.1 1 * v.1 1 + z.2 1 * v.2 1 = 0 := by
  obtain ⟨e₀, he₀⟩ : ∃ ξ : GroupLieAlgebra 𝓘² T², ξ 0 = 1 ∧ ξ 1 = 0 :=
    ⟨(Pi.single 0 1 : Fin 2 → ℝ), by simp, by simp⟩
  obtain ⟨e₁, he₁⟩ : ∃ ξ : GroupLieAlgebra 𝓘² T², ξ 0 = 0 ∧ ξ 1 = 1 :=
    ⟨(Pi.single 1 1 : Fin 2 → ℝ), by simp, by simp⟩
  have h₀ := differential_torusMomentMap_apply z v e₀
  have h₁ := differential_torusMomentMap_apply z v e₁
  rw [hv, LinearMap.zero_apply, he₀.1, he₀.2] at h₀
  rw [hv, LinearMap.zero_apply, he₁.1, he₁.2] at h₁
  constructor <;> linarith

/-- **The direct level is a Lagrangian torus**: the standard symplectic form of `ℂ²` restricts to
zero on `{|z₀| = |z₁| = 1}`, so the reduced form on the point pulls back to the restriction of the
symplectic form. -/
theorem mpullback_coe_torusLevel_eq_zero :
    letI := torusAtlas
    haveI := isEquivariantMomentMap_torusMomentMap.isManifold_levelSubMulAction
      differential_torus_surjective finrank_torus
    SmoothForm.mpullback Subtype.val
        (isEquivariantMomentMap_torusMomentMap.isSmoothEmbedding_coe_levelSubMulAction
          differential_torus_surjective finrank_torus).contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).constSmooth = 0 := by
  let := torusAtlas
  have := isEquivariantMomentMap_torusMomentMap.isManifold_levelSubMulAction
    differential_torus_surjective finrank_torus
  have : IsManifold 𝓘(ℝ, Fin 2 → ℝ) 1 Zc := IsManifold.of_le (n := ∞) (by simp)
  have hker (z : Zc) (u) : isEquivariantMomentMap_torusMomentMap.differential z
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ²) Subtype.val z u) = 0 :=
    LinearMap.mem_ker.1
      ((isEquivariantMomentMap_torusMomentMap.range_mfderiv_coe_levelSubMulAction
        differential_torus_surjective finrank_torus z).le ⟨u, rfl⟩)
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SymplecticForm.fromTangentSpace_constSmooth_apply]
  obtain ⟨hz₀, hz₁⟩ := mem_levelSubMulAction_torus_iff.1 z.property
  obtain ⟨hu₀, hu₁⟩ := inner_eq_zero_of_mem_ker_torus (hker z u)
  obtain ⟨hv₀, hv₁⟩ := inner_eq_zero_of_mem_ker_torus (hker z v)
  have h₀ := mul_sub_mul_eq_zero_of_inner_eq_zero hz₀ hu₀ hv₀
  have h₁ := mul_sub_mul_eq_zero_of_inner_eq_zero hz₁ hu₁ hv₁
  have key := stdSymplecticForm_fin_two (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ²) Subtype.val z u)
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℂ²) Subtype.val z v)
  rw [h₀, h₁, add_zero] at key
  -- Both sides are evaluated on the same vectors of the model space `ℂ²`.
  refine key.trans ?_
  simp [SmoothBundleForm.eval₂_apply]

/-! ### Reduction in stages -/

/-- The differential of the second-factor projection is surjective. -/
theorem secondFactor_groupLieAlgebraMap_surjective :
    Surjective (secondFactor.groupLieAlgebraMap 𝓘² 𝓘(ℝ)) := fun a ↦ by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : GroupLieAlgebra 𝓘² T², ξ 1 = angularVelocity a :=
    ⟨(Pi.single 1 (angularVelocity a) : Fin 2 → ℝ), by simp⟩
  exact ⟨ξ, by rw [secondFactor_groupLieAlgebraMap_apply, hξ, angularVelocity_apply]⟩

/-- The Lie algebra sequence `0 → ℝ → ℝ² → ℝ → 0` of the two factors is exact in the middle:
`ker dp ≤ range dι`. -/
theorem ker_secondFactor_le_range_firstFactor :
    LinearMap.ker (secondFactor.groupLieAlgebraMap 𝓘² 𝓘(ℝ)).toLinearMap ≤
      LinearMap.range (firstFactor.groupLieAlgebraMap 𝓘(ℝ) 𝓘²).toLinearMap := by
  intro ξ hξ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, secondFactor_groupLieAlgebraMap_apply] at hξ
  obtain ⟨a, ha⟩ : ∃ a : GroupLieAlgebra 𝓘(ℝ) S¹, angularVelocity a = ξ 0 :=
    ⟨(ξ 0 : ℝ), angularVelocity_apply _⟩
  refine ⟨a, ?_⟩
  rw [ContinuousLinearMap.coe_coe]
  exact funext (Fin.forall_fin_two.2 ⟨by rw [firstFactor_groupLieAlgebraMap_apply_zero, ha],
    by rw [firstFactor_groupLieAlgebraMap_apply_one, hξ]; rfl⟩)

/-- A point of the residual level. -/
def residualLevelPoint : Z₂ :=
  ⟨(WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]), mem_levelSubMulAction_residual_iff.2 (by simp)⟩

/-- A point of the direct level. -/
def torusLevelPoint : Zc :=
  ⟨(WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 0]), mem_levelSubMulAction_torus_iff.2 (by simp)⟩

open SmoothTwoForm.IsEquivariantMomentMap in
/-- **Reduction in stages for the product torus.** Reducing `ℂ²` first by the first circle at `-½`
(the first stage `{|z₀| = 1} → ℂ`, with its residual circle action and moment map) and then by the
residual circle at `-½` (the unit circle of `ℂ` onto a point) agrees with the direct reduction by
`T²` at `(-½, -½)` (the Lagrangian torus `{|z₀| = |z₁| = 1}` onto a point): the explicit
presentations above satisfy every hypothesis of reduction in stages at a coadjoint-invariant value
(`IsEquivariantMomentMap.exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub`). -/
example : ∃ Φ : PUnit.{1} ≃ₘ⟮𝓘(ℝ, PUnit.{1}), 𝓘(ℝ, PUnit.{1})⟯ PUnit.{1},
    SmoothForm.mpullback Φ Φ.contMDiff (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}) = 0 := by
  obtain ⟨Φ, -, hΦ⟩ := exists_diffeomorph_apply_eq_and_mpullback_eq_of_ker_le_range_of_sub
    isEquivariantMomentMap_torusMomentMap isEquivariantMomentMap_torusMomentMap_sub
    (fun _ ↦ rfl) (hasMFDerivAt_firstFactor 1).mdifferentiableAt firstCircle_smul_eq
    secondFactor_surjective secondFactor_groupLieAlgebraMap_surjective
    ker_secondFactor_le_range_firstFactor differential_firstCircle_surjective finrank_firstStage
    finrank_torus isEquivariantMomentMap_residualMomentMap differential_residual_surjective
    finrank_residual (η₂ := (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}))
    (η := (0 : SmoothTwoForm 𝓘(ℝ, PUnit.{1}) PUnit.{1}))
    firstStageProjection_surjective firstStageProjection_eq_iff firstStageProjection_smul
    residualMomentMap_firstStageProjection_comp
    (fun _ ↦ ⟨residualLevelPoint, rfl⟩ : Surjective fun _ : Z₂ ↦ PUnit.unit.{1})
    (fun y y' ↦ ⟨fun _ ↦ exists_smul_eq_residual y y', fun _ ↦ rfl⟩)
    (fun _ ↦ ⟨torusLevelPoint, rfl⟩ : Surjective fun _ : Zc ↦ PUnit.unit.{1})
    (fun z z' ↦ ⟨fun _ ↦ exists_smul_eq_torus z z', fun _ ↦ rfl⟩)
    isSubmersion_firstStageProjection isSubmersion_residualLevel_const
    isSubmersion_torusLevel_const mpullback_firstStageProjection
    ((map_zero _).trans mpullback_coe_residualLevel_eq_zero.symm)
    ((map_zero _).trans mpullback_coe_torusLevel_eq_zero.symm)
  exact ⟨Φ, hΦ⟩

end TauCeti.Examples.ProductTorusStages
