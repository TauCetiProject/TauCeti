/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OppositeWeights
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.CharacterAction
public import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction

/-!
# Checks: singular reduction of `ℂ²` by a circle

At a singular value of a moment map the reduced space `μ⁻¹(0) / G` is not a manifold, and
singular reduction (Sjamaar–Lerman, Bates–Lerman) describes it as a stratified space whose strata
are the images of the orbit-type pieces of the level, each with a reduced symplectic form. This
file checks that description on the two circle actions on `ℂ²` at the singular value `0`.

**Weights `(1, -1)`.** Let the circle act on `ℂ² = EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ
(Fin 2)`, in the coordinates `z_k = q_k + i p_k` of the weight model, by
`g • (z₀, z₁) = (g z₀, g⁻¹ z₁)` (`TauCeti.characterRotationAction` for the characters `g ↦ g` and
`g ↦ g⁻¹`), preserving `ω = Σ dq_k ∧ dp_k`. The singular reduction of this action is computed on
the weight model in `TauCeti.oppositeWeightReducedHomeomorph` and the lemmas around it, with the
circle parametrized by angles and the orbit relation `TauCeti.oppositeWeightOrbitSetoid`, and no
group action of `Circle`. This file transfers it to the group action of `Circle` and to the
reduced space `orbitRel.Quotient Circle (μ⁻¹(0))` of its coadjoint-equivariant moment map, the
carrier the conical charts use. The bridge is that
`Circle.exp ξ` acts by the weight model rotation by `ξ`
(`TauCeti.Examples.SingularReduction.circleExp_smul_eq_weightRotation`).

* **The moment map.** The action is a Hamiltonian circle action
  (`TauCeti.Examples.SingularReduction.hamiltonianTorusData`) whose quadratic moment map is the
  weight model with weights `(ψ, -ψ)`, for the weight `ψ` of the identity character, that is
  `μ = -½ (|z₀|² - |z₁|²) ψ` (`TauCeti.Examples.SingularReduction.momentMap_apply`,
  `TauCeti.weightMomentMap_id_neg_id_apply`).
* **The level is a cone.** `μ(z) = 0` exactly when the weight model vanishes
  (`TauCeti.Examples.SingularReduction.momentMap_eq_zero_iff`), that is when `|z₀| = |z₁|`
  (`TauCeti.weightMomentMap_id_neg_id_eq_zero_iff`), a set invariant under real dilations.
* **Two orbit-type pieces.** The origin is the only point fixed by the whole circle
  (`TauCeti.Examples.SingularReduction.stabilizer_eq_top_iff`); there the action is the quadratic
  weight model itself. The circle acts freely on the complement of the origin
  (`TauCeti.Examples.SingularReduction.stabilizer_eq_bot_iff`), so the level has two orbit-type
  pieces: the origin and the rest of the cone.
* **The reduced space is `ℂ`.** The invariant `z₀ z₁` (`TauCeti.oppositeWeightInvariant`)
  separates the orbits of the level (`TauCeti.Examples.SingularReduction.exists_smul_eq_iff`) and
  descends to a homeomorphism `μ⁻¹(0) / S¹ ≃ₜ ℂ`
  (`TauCeti.Examples.SingularReduction.reducedSpaceHomeomorph`), since it is a quotient map on
  the level (`TauCeti.isQuotientMap_oppositeWeightInvariant_comp_val`).
* **The strata.** Under this homeomorphism the stratum of the fixed point is the origin
  (`TauCeti.Examples.SingularReduction.image_setOf_stabilizer_eq_top`) and the free stratum is
  `ℂ ∖ {0}` (`TauCeti.Examples.SingularReduction.image_setOf_stabilizer_eq_bot`).
* **The reduced form.** On the free stratum, in the coordinate `ζ = z₀ z₁`, the reduced form is
  `dx ∧ dy / (2 |ζ|)`: for `x ≠ 0` on the level, which is the level of the weight model by
  `TauCeti.Examples.SingularReduction.momentMap_eq_zero_iff`, and `v`, `w` tangent to it,
  `ω(v, w) = Im (conj (dΦ_x v) dΦ_x w) / (2 |Φ x|)`
  (`TauCeti.stdSymplecticForm_eq_div_of_fderiv_weightMomentMap_id_neg_id_eq_zero`), and this is
  the only form on `T_ζ ℂ` pulling back to `ω`
  (`TauCeti.forall_stdSymplecticForm_eq_iff_of_weightMomentMap_id_neg_id`).

**Weights `(1, 1)`.** For the diagonal action, `μ(z) = -½ |z|² ψ₀`
(`TauCeti.hamiltonianTorusData_circle`), the zero level is the origin
(`TauCeti.Examples.SingularReduction.diagonal_mem_orbitPreimageSubMulAction_zero_iff`), a single
orbit-type piece since the origin is fixed by the whole circle (`MulAction.stabilizer_zero`), and
the reduced space at `0` (`TauCeti.Examples.SingularReduction.DiagonalReducedSpace`) is a point:
it is nonempty and has at most one element
(`TauCeti.Examples.SingularReduction.nonempty_diagonalReducedSpace`,
`TauCeti.Examples.SingularReduction.subsingleton_diagonalReducedSpace`). At the regular values
`-(r² / 2) ψ₀`, `r > 0`, the reduced space is instead `CP¹`
(`TauCeti.circleReducedSpaceDiffeomorph`).

The action with weights `(1, -1)` is a local instance of this file
(`TauCeti.Examples.SingularReduction.action`), since `ℂ²` carries other circle actions.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Annals of Mathematics
  134 (1991), 375–422.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific
  Journal of Mathematics 181 (1997), 201–229.
-/

public section

noncomputable section

open Complex MulAction Set Topology
open scoped Manifold ContDiff

namespace TauCeti.Examples.SingularReduction

/-- `ℂ²` in the real coordinates `z_k = q_k + i p_k` of the weight model. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The characters `g ↦ g` and `g ↦ g⁻¹` of the circle, of weights `1` and `-1`. -/
def characters : Fin 2 → (Circle →ₜ* Circle) :=
  ![ContinuousMonoidHom.id Circle, (ContinuousMonoidHom.id Circle)⁻¹]

/-- The circle acts on `ℂ²` with weights `(1, -1)`: `g • (z₀, z₁) = (g z₀, g⁻¹ z₁)`. It is a
local instance of this file only. -/
@[instance_reducible]
def action : DistribMulAction Circle V :=
  characterRotationAction characters

attribute [local instance] action

/-- The action with weights `(1, -1)` is real-linear. -/
theorem smulCommClass_action : SMulCommClass Circle ℝ V :=
  smulCommClass_characterRotationAction characters

/-- The action with weights `(1, -1)` is smooth. -/
theorem contMDiffSMul_action : ContMDiffSMul (𝓡 1) 𝓘(ℝ, V) ∞ Circle V :=
  contMDiffSMul_characterRotationAction characters (𝓡 1)

attribute [local instance] smulCommClass_action contMDiffSMul_action

/-- **The action is the weight model rotation**: `Circle.exp ξ` acts as the rotation
`(z₀, z₁) ↦ (e^{iξ} z₀, e^{-iξ} z₁)` with weights `![id, -id]`. -/
theorem circleExp_smul_eq_weightRotation (ξ : ℝ) (x : V) :
    Circle.exp ξ • x =
      weightRotation (fun j ↦ ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] j ξ)
        x := by
  rw [characterRotationAction_smul_def, ← weightRotation_arg_circleExp
    (fun j ↦ ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] j ξ)]
  refine congrArg (fun u : Fin 2 → Circle ↦ weightRotation (fun j ↦ arg (u j : ℂ)) x)
    (funext fun j ↦ ?_)
  fin_cases j <;> simp [characters, Circle.exp_neg]

/-- The invariant `z₀ z₁` (`TauCeti.oppositeWeightInvariant`) is unchanged by the circle. -/
@[simp]
theorem oppositeWeightInvariant_smul (g : Circle) (x : V) :
    oppositeWeightInvariant (g • x) = oppositeWeightInvariant x := by
  rw [← Circle.exp_arg g, circleExp_smul_eq_weightRotation, oppositeWeightInvariant_weightRotation]

/-! ### The moment map -/

/-- The weight `ψ` of the identity character of the circle, read on the Lie algebra `T_1 S¹`:
`exp ξ = Circle.exp (ψ ξ)`. -/
def weight : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.toContinuousLinearMap ((ContinuousMonoidHom.id Circle).lieWeight ∘ₗ
    (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
      BoundarylessManifold.isInteriorPoint).symm.toLinearMap)

/-- The weight `ψ` is the weight of the identity character, read on `T_1 S¹` through the
identification of left-invariant derivations with `T_1 S¹`. -/
theorem weight_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    weight ξ = (ContinuousMonoidHom.id Circle).lieWeight
      ((leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
        BoundarylessManifold.isInteriorPoint).symm ξ) := by
  rw [weight, LinearMap.coe_toContinuousLinearMap']
  exact LinearMap.comp_apply _ _ ξ

/-- The weights `(ψ, -ψ)` of the two characters. -/
def weights : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  ![weight, -weight]

/-- The second weight is `-ψ`. `weights 1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))` is applied to
`ξ : GroupLieAlgebra (𝓡 1) Circle` only through the definitional identification of the two
types, so `ContinuousLinearMap.neg_apply` does not fire as a simp lemma there; it is applied here
by term. -/
theorem weights_one_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) : weights 1 ξ = -weight ξ :=
  neg_apply weight ξ

/-- The characters have the weights `(ψ, -ψ)`: `χ_k (exp ξ) = Circle.exp (α_k ξ)`. -/
theorem characters_mulInvariantExp (k : Fin 2) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    characters k (mulInvariantExp (I := 𝓡 1) ξ) = Circle.exp (weights k ξ) := by
  fin_cases k
  · simp only [characters, weights, Fin.zero_eta, Matrix.cons_val_zero, weight_apply,
      ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight]
  · simp only [characters, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight,
      ContinuousMonoidHom.lieWeight_inv, LinearMap.neg_apply, weights_one_apply, weight_apply]

/-- The generator `circleExpGenerator` of `t ↦ Circle.exp t`, read in `T_1 S¹`. -/
def generator : GroupLieAlgebra (𝓡 1) Circle :=
  leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
    BoundarylessManifold.isInteriorPoint circleExpGenerator

/-- The weight of the identity character takes the value `1` on the generator. -/
theorem weight_generator : weight generator = 1 := by
  simp only [weight_apply, generator, ← circleLieAlgebraEquiv_symm_one,
    LinearEquiv.symm_apply_apply, ContinuousMonoidHom.lieWeight_id_circle,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The quadratic moment map `μ(x)(ξ) = ½ ω(ξ_V x, x)` of the circle acting on `(ℂ², ω)` with
weights `(1, -1)`. -/
abbrev momentMap : V → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (stdSymplecticForm : SymplecticForm V).linearActionMomentMap (𝓡 1) Circle

/-- The circle acting with weights `(1, -1)` is a Hamiltonian torus action on `(ℂ², ω)`. -/
theorem hamiltonianTorusData :
    (stdSymplecticForm : SymplecticForm V).constSmooth.HamiltonianTorusData momentMap :=
  hamiltonianTorusData_linearActionMomentMap_of_smul_eq_weightRotation (χ := characters)
    (characterRotationAction_smul_def characters)

/-- The moment map is a coadjoint-equivariant group-level moment map. -/
theorem isEquivariantMomentMap :
    (stdSymplecticForm : SymplecticForm V).constSmooth.IsEquivariantMomentMap momentMap :=
  hamiltonianTorusData.toIsEquivariantMomentMap

/-- **The moment map is the quadratic weight model** with weights `(ψ, -ψ)`. -/
theorem momentMap_apply_eq_weightMomentMap_apply (x : V) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap x ξ = weightMomentMap weights x ξ :=
  linearActionMomentMap_apply_eq_weightMomentMap_apply (χ := characters)
    (characterRotationAction_smul_def characters) characters_mulInvariantExp x ξ

/-- **The moment map** of the circle acting with weights `(1, -1)` is the weight model
`μ = -½ (|z₀|² - |z₁|²)` of `TauCeti.weightMomentMap_id_neg_id_apply`, read through the weight
`ψ`. -/
theorem momentMap_apply (x : V) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap x ξ =
      weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] x (weight ξ) := by
  rw [momentMap_apply_eq_weightMomentMap_apply, weightMomentMap_apply weights x ξ,
    weightMomentMap_apply]
  simp only [Fin.sum_univ_two, weights_one_apply]
  simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ContinuousLinearMap.id_apply, neg_apply]

/-- **The zero level** of the moment map is the zero level of the weight model with weights
`![id, -id]`, that is the cone `|z₀| = |z₁|` (`TauCeti.weightMomentMap_id_neg_id_eq_zero_iff`). -/
theorem momentMap_eq_zero_iff {x : V} :
    momentMap x = 0 ↔
      weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] x = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext_ring ?_, fun h ↦ LinearMap.ext fun ξ ↦ ?_⟩
  · rw [← weight_generator, ← momentMap_apply, h, LinearMap.zero_apply,
      zero_apply]
  · rw [momentMap_apply, h, zero_apply, LinearMap.zero_apply]

/-- A point lies on the zero level exactly when it lies on the zero level of the weight model. -/
theorem mem_orbitPreimageSubMulAction_zero_iff {x : V} :
    x ∈ isEquivariantMomentMap.orbitPreimageSubMulAction 0 ↔
      weightMomentMap ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] x = 0 :=
  isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.trans momentMap_eq_zero_iff

/-- The zero level is a cone: it is invariant under real dilations. -/
theorem momentMap_smul_eq_zero {x : V} (hx : momentMap x = 0) (t : ℝ) :
    momentMap (t • x) = 0 := by
  rw [momentMap_eq_zero_iff, weightMomentMap_smul, momentMap_eq_zero_iff.1 hx, smul_zero]

/-! ### Orbit types on the zero level -/

/-- The orbit type of the whole circle is the origin. -/
theorem stabilizer_eq_top_iff {x : V} : stabilizer Circle x = ⊤ ↔ x = 0 := by
  rw [← forall_weightRotation_id_neg_id_apply_eq_self_iff, Subgroup.eq_top_iff']
  refine ⟨fun h ξ ↦ ?_, fun h g ↦ ?_⟩
  · rw [← circleExp_smul_eq_weightRotation]
    exact h _
  · rw [mem_stabilizer_iff, ← Circle.exp_arg g, circleExp_smul_eq_weightRotation]
    exact h _

/-- **The circle acts freely away from the origin.** -/
theorem stabilizer_eq_bot {x : V} (h0 : x ≠ 0) : stabilizer Circle x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  rw [mem_stabilizer_iff, ← Circle.exp_arg g, circleExp_smul_eq_weightRotation,
    weightRotation_id_neg_id_apply_eq_self_iff h0] at hg
  obtain ⟨k, hk⟩ := hg
  rw [← Circle.exp_arg g, ← hk, Circle.exp_int_mul_two_pi]

/-- The free orbit type is the complement of the origin. -/
theorem stabilizer_eq_bot_iff {x : V} : stabilizer Circle x = ⊥ ↔ x ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, stabilizer_eq_bot⟩
  rw [← stabilizer_eq_top_iff, h] at h0
  exact bot_ne_top h0

/-! ### The reduced space is `ℂ` -/

/-- **The invariant `z₀ z₁` separates the orbits of the zero level**: two points of the zero level
lie in one orbit of the circle exactly when they have the same invariant. -/
theorem exists_smul_eq_iff {x y : V} (hx : momentMap x = 0) (hy : momentMap y = 0) :
    (∃ g : Circle, g • x = y) ↔ oppositeWeightInvariant x = oppositeWeightInvariant y := by
  rw [← exists_weightRotation_id_neg_id_apply_eq_iff (momentMap_eq_zero_iff.1 hx)
    (momentMap_eq_zero_iff.1 hy)]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨arg g, ?_⟩, fun ⟨ξ, hξ⟩ ↦ ⟨Circle.exp ξ, ?_⟩⟩
  · rw [← circleExp_smul_eq_weightRotation, Circle.exp_arg, hg]
  · rw [circleExp_smul_eq_weightRotation, hξ]

/-- The singular reduced space `μ⁻¹(0) / S¹` of the circle acting with weights `(1, -1)`, the
orbit space of the preimage of the coadjoint orbit `{0}`. -/
abbrev ReducedSpace : Type :=
  orbitRel.Quotient Circle (isEquivariantMomentMap.orbitPreimageSubMulAction 0)

/-- The map `[z₀, z₁] ↦ z₀ z₁` from the reduced space to `ℂ`. -/
private def reducedSpaceMap : ReducedSpace → ℂ :=
  Quotient.lift (fun x ↦ oppositeWeightInvariant x) fun _ _ ⟨g, hg⟩ ↦ by
    rw [← hg, SubMulAction.val_smul, oppositeWeightInvariant_smul]

/-- The map `[z₀, z₁] ↦ z₀ z₁` from the reduced space to `ℂ` is a homeomorphism. -/
private theorem isHomeomorph_reducedSpaceMap : IsHomeomorph reducedSpaceMap := by
  -- `z₀ z₁` is a quotient map from the zero level onto `ℂ`, transferred from
  -- `TauCeti.isQuotientMap_oppositeWeightInvariant_comp_val` along the identification of the two
  -- zero levels.
  have hq : IsQuotientMap fun x : isEquivariantMomentMap.orbitPreimageSubMulAction 0 ↦
      oppositeWeightInvariant x :=
    isQuotientMap_oppositeWeightInvariant_comp_val.comp
      ((Homeomorph.refl V).subtype fun _ ↦ mem_orbitPreimageSubMulAction_zero_iff).isQuotientMap
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨IsQuotientMap.of_comp continuous_quot_mk (continuous_quot_lift _ hq.continuous) hq,
      fun p q ↦ Quotient.inductionOn₂ p q fun x y h ↦ Quotient.sound ?_⟩
  obtain ⟨g, hg⟩ := (exists_smul_eq_iff
    (isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.1 y.property)
    (isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.1 x.property)).2 h.symm
  exact ⟨g, Subtype.ext hg⟩

/-- **The reduced space at the singular value `0` is the plane**: `z₀ z₁` descends to a
homeomorphism `μ⁻¹(0) / S¹ ≃ₜ ℂ`. -/
def reducedSpaceHomeomorph : ReducedSpace ≃ₜ ℂ :=
  isHomeomorph_reducedSpaceMap.homeomorph

/-- The homeomorphism sends the orbit of `x` to `z₀ z₁`. -/
@[simp]
theorem reducedSpaceHomeomorph_mk (x : isEquivariantMomentMap.orbitPreimageSubMulAction 0) :
    reducedSpaceHomeomorph (Quotient.mk _ x) = oppositeWeightInvariant x := by
  simp [reducedSpaceHomeomorph, IsHomeomorph.homeomorph_apply, reducedSpaceMap]

/-- On the zero level, `z₀ z₁` vanishes exactly at the origin. -/
private theorem oppositeWeightInvariant_val_eq_zero_iff
    (x : isEquivariantMomentMap.orbitPreimageSubMulAction 0) :
    oppositeWeightInvariant x = 0 ↔ (x : V) = 0 :=
  oppositeWeightInvariant_eq_zero_iff (mem_orbitPreimageSubMulAction_zero_iff.1 x.property)

/-- **The stratum of the fixed point is the origin of `ℂ`**: the orbit-type piece of the zero
level with stabilizer the whole circle is sent to `{0}`. -/
theorem image_setOf_stabilizer_eq_top :
    (fun x ↦ reducedSpaceHomeomorph (Quotient.mk _ x)) ''
      {x : isEquivariantMomentMap.orbitPreimageSubMulAction 0 | stabilizer Circle (x : V) = ⊤} =
      {0} := by
  ext w
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, reducedSpaceHomeomorph_mk,
    stabilizer_eq_top_iff]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun hw ↦ ⟨⟨0, mem_orbitPreimageSubMulAction_zero_iff.2
    (weightMomentMap_zero _)⟩, rfl, ?_⟩⟩
  · rw [← hw, oppositeWeightInvariant_val_eq_zero_iff]
    exact hx
  · rw [hw, oppositeWeightInvariant_val_eq_zero_iff]

/-- **The free stratum is `ℂ ∖ {0}`**: the orbit-type piece of the zero level on which the circle
acts freely is sent onto the complement of the origin. -/
theorem image_setOf_stabilizer_eq_bot :
    (fun x ↦ reducedSpaceHomeomorph (Quotient.mk _ x)) ''
      {x : isEquivariantMomentMap.orbitPreimageSubMulAction 0 | stabilizer Circle (x : V) = ⊥} =
      {0}ᶜ := by
  ext w
  simp only [mem_image, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff,
    reducedSpaceHomeomorph_mk, stabilizer_eq_bot_iff]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [← hw, oppositeWeightInvariant_val_eq_zero_iff]
    exact hx
  · obtain ⟨x, hx, rfl⟩ :=
      exists_weightMomentMap_id_neg_id_eq_zero_and_oppositeWeightInvariant_eq w
    refine ⟨⟨x, mem_orbitPreimageSubMulAction_zero_iff.2 hx⟩, fun h ↦ hw ?_, rfl⟩
    exact (oppositeWeightInvariant_eq_zero_iff hx).2 h

/-! ### Weights `(1, 1)`: the zero level is the origin -/

section Diagonal

variable
  {h : (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 2))).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra}

/-- **For the diagonal circle action on `ℂ²` the zero level is the origin**: it is the level of
`-(r² / 2) ψ₀` for `r = 0` (`TauCeti.mem_levelSubMulAction_circle_iff`). -/
theorem diagonal_mem_orbitPreimageSubMulAction_zero_iff {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ h.orbitPreimageSubMulAction 0 ↔ z = 0 := by
  have h₀ := mem_levelSubMulAction_circle_iff (h := h) (r := 0) (z := z)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    zero_smul, sq_eq_zero_iff, norm_eq_zero, h.mem_levelSubMulAction] at h₀
  rw [h.mem_orbitPreimageSubMulAction_zero, h₀]

variable (h) in
/-- The singular reduced space `μ⁻¹(0) / S¹` of the diagonal circle action on `ℂ²`, the orbit
space of the preimage of the coadjoint orbit `{0}`. -/
abbrev DiagonalReducedSpace : Type :=
  orbitRel.Quotient Circle (h.orbitPreimageSubMulAction 0)

/-- **For the diagonal circle action on `ℂ²` the reduced space at `0` is a point**: it has the
orbit of the origin (`TauCeti.Examples.SingularReduction.nonempty_diagonalReducedSpace`) and no
other. -/
theorem subsingleton_diagonalReducedSpace : Subsingleton (DiagonalReducedSpace h) :=
  ⟨Quotient.ind₂ fun x y ↦ congrArg (Quotient.mk _) <| Subtype.ext <| by
    rw [diagonal_mem_orbitPreimageSubMulAction_zero_iff.1 x.property,
      diagonal_mem_orbitPreimageSubMulAction_zero_iff.1 y.property]⟩

/-- The reduced space at `0` of the diagonal circle action on `ℂ²` contains the orbit of the
origin. -/
theorem nonempty_diagonalReducedSpace : Nonempty (DiagonalReducedSpace h) :=
  ⟨Quotient.mk _ ⟨0, diagonal_mem_orbitPreimageSubMulAction_zero_iff.2 rfl⟩⟩

end Diagonal

end TauCeti.Examples.SingularReduction
