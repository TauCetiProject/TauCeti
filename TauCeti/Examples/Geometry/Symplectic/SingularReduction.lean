/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.CharacterAction

/-!
# Checks: singular reduction of `ℂ²` by a circle

At a singular value of a moment map the reduced space `μ⁻¹(0) / G` is not a manifold, and
singular reduction (Sjamaar–Lerman, Bates–Lerman) describes it as a stratified space whose strata
are the images of the orbit-type pieces of the level, each with a reduced symplectic form. This
file checks that description on the two circle actions on `ℂ²` at the singular value `0`.

**Weights `(1, -1)`.** Let the circle act on `ℂ² = EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ
(Fin 2)`, in the coordinates `z_k = q_k + i p_k` of the weight model, by
`g • (z₀, z₁) = (g z₀, g⁻¹ z₁)` (`TauCeti.characterRotationAction` for the characters `g ↦ g` and
`g ↦ g⁻¹`), preserving `ω = Σ dq_k ∧ dp_k`. It is a Hamiltonian circle action
(`TauCeti.Examples.SingularReduction.hamiltonianTorusData`) whose quadratic moment map is the
weight model with weights `(ψ, -ψ)`, `μ(z) = -½ (|z₀|² - |z₁|²) ψ`, for the weight `ψ` of the
identity character (`TauCeti.Examples.SingularReduction.momentMap_apply`).

* **The level is a cone.** `μ(z) = 0` exactly when `|z₀| = |z₁|`
  (`TauCeti.Examples.SingularReduction.momentMap_eq_zero_iff`), a set invariant under real
  dilations.
* **Two orbit-type pieces.** The origin is the only point fixed by the whole circle
  (`TauCeti.Examples.SingularReduction.stabilizer_eq_top_iff`); there the action is the quadratic
  weight model itself. The circle acts freely on the complement of the origin
  (`TauCeti.Examples.SingularReduction.stabilizer_eq_bot_iff`), so the level has two orbit-type
  pieces: the origin and the rest of the cone.
* **The reduced space is `ℂ`.** The invariant `Φ(z₀, z₁) = z₀ z₁` separates the orbits of the
  level (`TauCeti.Examples.SingularReduction.exists_smul_eq_of_invariant_eq`) and has the
  continuous section `ζ ↦ (√|ζ|, ζ / √|ζ|)`, so it descends to a homeomorphism
  `μ⁻¹(0) / S¹ ≃ ℂ` (`TauCeti.Examples.SingularReduction.reducedSpaceHomeomorph`).
* **The strata.** Under this homeomorphism the stratum of the fixed point is the origin
  (`TauCeti.Examples.SingularReduction.image_setOf_stabilizer_eq_top`) and the free stratum is
  `ℂ ∖ {0}` (`TauCeti.Examples.SingularReduction.image_setOf_stabilizer_eq_bot`).
* **The reduced form.** On the free stratum, in the coordinate `ζ = z₀ z₁`, the reduced form is
  `dx ∧ dy / (2 |ζ|)`: for `x ≠ 0` on the level and `v`, `w` tangent to the level,
  `ω(v, w) = Im (conj (dΦ_x v) dΦ_x w) / (2 |Φ x|)`
  (`TauCeti.Examples.SingularReduction.stdSymplecticForm_eq_div`).

**Weights `(1, 1)`.** For the diagonal action, `μ(z) = -½ |z|² ψ₀`
(`TauCeti.hamiltonianTorusData_circle`), the zero level is the origin
(`TauCeti.Examples.SingularReduction.diagonal_mem_orbitPreimageSubMulAction_zero_iff`), a single
orbit-type piece, and the reduced space at `0` is a point
(`TauCeti.Examples.SingularReduction.diagonal_subsingleton_reducedSpace`). At the regular values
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

open Complex MulAction Function Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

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

/-- The complex coordinate `z_k = q_k + i p_k` of a point of `ℂ²`. -/
def coord (k : Fin 2) (x : V) : ℂ :=
  complexCoordCLM k x

/-- **The action in complex coordinates**: `g` multiplies `z₀` by `g` and `z₁` by `g⁻¹`. -/
theorem coord_smul (g : Circle) (x : V) (k : Fin 2) :
    coord k (g • x) = (characters k g : ℂ) * coord k x := by
  simp only [coord, complexCoordCLM_apply]
  rw [characterRotationAction_smul_def, complexEuclideanEquivRealProd_symm_weightRotation_apply,
    ofReal_cos, ofReal_sin]
  -- A unit complex number is `cos (arg u) + i sin (arg u)`.
  have h := norm_mul_cos_add_sin_mul_I (characters k g : ℂ)
  rw [Circle.norm_coe, ofReal_one, one_mul] at h
  rw [h]

/-- The circle multiplies `z₀` by `g`. -/
@[simp]
theorem coord_zero_smul (g : Circle) (x : V) : coord 0 (g • x) = g * coord 0 x :=
  coord_smul g x 0

/-- The circle multiplies `z₁` by `g⁻¹`. -/
@[simp]
theorem coord_one_smul (g : Circle) (x : V) : coord 1 (g • x) = (g : ℂ)⁻¹ * coord 1 x := by
  rw [coord_smul]
  simp [characters]

/-- A point of `ℂ²` is determined by its two complex coordinates. -/
theorem ext_coord {x y : V} (h₀ : coord 0 x = coord 0 y) (h₁ : coord 1 x = coord 1 y) :
    x = y := by
  apply (complexEuclideanEquivRealProd (Fin 2)).symm.injective
  ext k
  fin_cases k
  · simpa [coord] using h₀
  · simpa [coord] using h₁

/-- The coordinates of the origin vanish. -/
@[simp]
theorem coord_apply_zero (k : Fin 2) : coord k 0 = 0 :=
  map_zero _

/-! ### The moment map -/

/-- The weight `ψ` of the identity character of the circle, read on the Lie algebra `T_1 S¹`:
`exp ξ = Circle.exp (ψ ξ)`. -/
def weight : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.toContinuousLinearMap ((ContinuousMonoidHom.id Circle).lieWeight ∘ₗ
    (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
      BoundarylessManifold.isInteriorPoint).symm.toLinearMap)

/-- The weights `(ψ, -ψ)` of the two characters. -/
def weights : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) :=
  ![weight, -weight]

/-- The characters have the weights `(ψ, -ψ)`: `χ_k (exp ξ) = Circle.exp (α_k ξ)`. -/
theorem characters_mulInvariantExp (k : Fin 2) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    characters k (mulInvariantExp (I := 𝓡 1) ξ) = Circle.exp (weights k ξ) := by
  fin_cases k
  · exact ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight _ ξ
  · simp only [characters, weights, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ContinuousMonoidHom.apply_mulInvariantExp_eq_circleExp_lieWeight,
      ContinuousMonoidHom.lieWeight_inv]
    -- `(-weight) ξ` is `-(weight ξ)`, and `weight` is the weight of the identity read on `T_1 S¹`.
    rfl

/-- The generator `circleExpGenerator` of `t ↦ Circle.exp t`, read in `T_1 S¹`. -/
def generator : GroupLieAlgebra (𝓡 1) Circle :=
  leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
    BoundarylessManifold.isInteriorPoint circleExpGenerator

/-- The weight of the identity character takes the value `1` on the generator. -/
theorem weight_generator : weight generator = 1 := by
  simp only [weight, generator, LinearMap.coe_toContinuousLinearMap',
    ContinuousMonoidHom.lieWeight_id_circle, ← circleLieAlgebraEquiv_symm_one]
  exact (congrArg circleLieAlgebraEquiv (LinearEquiv.symm_apply_apply _ _)).trans
    (circleLieAlgebraEquiv.apply_symm_apply 1)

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

/-- **The moment map** of the circle acting with weights `(1, -1)` is
`μ(z₀, z₁) = -½ (|z₀|² - |z₁|²) ψ`. -/
theorem momentMap_apply (x : V) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap x ξ = -(‖coord 0 x‖ ^ 2 - ‖coord 1 x‖ ^ 2) / 2 * weight ξ := by
  rw [momentMap_apply_eq_weightMomentMap_apply, weightMomentMap_apply weights x ξ]
  simp only [coord, complexCoordCLM_apply, norm_complexEuclideanEquivRealProd_symm_apply_sq,
    halfSqRadii_apply, Fin.sum_univ_two, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (-weight) ξ = -weight ξ := neg_apply weight ξ
  linear_combination -(1 / 2) * (x.1 1 ^ 2 + x.2 1 ^ 2) * h

/-- **The zero level is the cone** `|z₀| = |z₁|`. -/
theorem momentMap_eq_zero_iff {x : V} : momentMap x = 0 ↔ ‖coord 0 x‖ = ‖coord 1 x‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun ξ ↦ ?_⟩
  · have h₁ := LinearMap.congr_fun h generator
    rw [momentMap_apply, weight_generator, LinearMap.zero_apply] at h₁
    linarith
  · rw [momentMap_apply, h, sub_self, neg_zero, zero_div, zero_mul, LinearMap.zero_apply]

/-- The zero level is a cone: it is invariant under real dilations. -/
theorem momentMap_smul_eq_zero {x : V} (hx : momentMap x = 0) (t : ℝ) :
    momentMap (t • x) = 0 := by
  rw [momentMap_eq_zero_iff] at hx ⊢
  simp only [coord, map_smul, norm_smul] at hx ⊢
  rw [hx]

/-! ### Orbit types on the zero level -/

/-- The origin is fixed by the whole circle. -/
theorem stabilizer_zero : stabilizer Circle (0 : V) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.2 fun g ↦ smul_zero g

/-- A point of the zero level other than the origin has both coordinates nonzero. -/
theorem coord_zero_ne_zero {x : V} (hx : momentMap x = 0) (h0 : x ≠ 0) : coord 0 x ≠ 0 := by
  rw [momentMap_eq_zero_iff] at hx
  refine fun h ↦ h0 (ext_coord ?_ ?_)
  · rw [h, coord_apply_zero]
  · rw [coord_apply_zero, ← norm_eq_zero, ← hx, h, norm_zero]

/-- **The circle acts freely away from the origin**: a point other than the origin has a nonzero
coordinate, which every `g ≠ 1` moves. -/
theorem stabilizer_eq_bot {x : V} (h0 : x ≠ 0) : stabilizer Circle x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have hg := mem_stabilizer_iff.1 hg
  by_cases h₀ : coord 0 x = 0
  · have h₁ : coord 1 x ≠ 0 := fun h₁ ↦
      h0 (ext_coord (by rw [h₀, coord_apply_zero]) (by rw [h₁, coord_apply_zero]))
    have h := congrArg (coord 1) hg
    rw [coord_one_smul] at h
    exact Circle.coe_eq_one.1 (inv_eq_one.1 (mul_right_cancel₀ h₁ (h.trans (one_mul _).symm)))
  · have h := congrArg (coord 0) hg
    rw [coord_zero_smul] at h
    exact Circle.coe_eq_one.1 (mul_right_cancel₀ h₀ (h.trans (one_mul _).symm))

/-- The orbit type of the whole circle is the origin. -/
theorem stabilizer_eq_top_iff {x : V} : stabilizer Circle x = ⊤ ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun h0 ↦ ?_, fun h ↦ h ▸ stabilizer_zero⟩
  rw [stabilizer_eq_bot h0] at h
  exact bot_ne_top h

/-- The free orbit type is the complement of the origin. -/
theorem stabilizer_eq_bot_iff {x : V} : stabilizer Circle x = ⊥ ↔ x ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, stabilizer_eq_bot⟩
  rw [h0, stabilizer_zero] at h
  exact top_ne_bot h

/-! ### The invariant `z₀ z₁` -/

/-- The invariant `Φ(z₀, z₁) = z₀ z₁` of the action. -/
def invariant (x : V) : ℂ :=
  coord 0 x * coord 1 x

/-- The defining formula of the invariant. -/
theorem invariant_def (x : V) : invariant x = coord 0 x * coord 1 x :=
  (rfl)

/-- The invariant is continuous. -/
theorem continuous_invariant : Continuous invariant :=
  (complexCoordCLM 0).continuous.mul (complexCoordCLM 1).continuous

/-- `Φ` is invariant under the circle: `(g z₀)(g⁻¹ z₁) = z₀ z₁`. -/
@[simp]
theorem invariant_smul (g : Circle) (x : V) : invariant (g • x) = invariant x := by
  rw [invariant_def, invariant_def, coord_zero_smul, coord_one_smul,
    mul_mul_mul_comm, mul_inv_cancel₀ (Circle.coe_ne_zero g), one_mul]

/-- On the zero level, `|Φ| = |z₀|²`. -/
theorem norm_invariant {x : V} (hx : momentMap x = 0) :
    ‖invariant x‖ = ‖coord 0 x‖ ^ 2 := by
  rw [invariant_def, norm_mul, ← momentMap_eq_zero_iff.1 hx, sq]

/-- On the zero level, `Φ` vanishes exactly at the origin. -/
theorem invariant_eq_zero_iff {x : V} (hx : momentMap x = 0) : invariant x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ by_contra fun h0 ↦ ?_,
    fun h ↦ by rw [h, invariant_def, coord_apply_zero, zero_mul]⟩
  rw [← norm_eq_zero, norm_invariant hx, sq_eq_zero_iff, norm_eq_zero] at h
  exact coord_zero_ne_zero hx h0 h

/-- **`Φ` separates the orbits of the zero level**: two points of the zero level with the same
invariant lie in the same orbit. -/
theorem exists_smul_eq_of_invariant_eq {x y : V} (hx : momentMap x = 0) (hy : momentMap y = 0)
    (hxy : invariant x = invariant y) : ∃ g : Circle, g • x = y := by
  rcases eq_or_ne x 0 with rfl | h0
  · refine ⟨1, ?_⟩
    rw [one_smul, eq_comm, ← invariant_eq_zero_iff hy, ← hxy, invariant_def, coord_apply_zero,
      zero_mul]
  have hx₀ := coord_zero_ne_zero hx h0
  -- The ratio `u = y₀ / x₀` has modulus one, since `|x₀|² = |Φ x| = |Φ y| = |y₀|²`.
  have hn : ‖coord 0 y‖ = ‖coord 0 x‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← norm_invariant hx,
      ← norm_invariant hy, hxy]
  let u : Circle := ⟨coord 0 y / coord 0 x, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, hn, div_self (norm_ne_zero_iff.2 hx₀)]⟩
  have hu : (u : ℂ) = coord 0 y / coord 0 x := (rfl)
  refine ⟨u, ext_coord ?_ ?_⟩
  · rw [coord_zero_smul, hu, div_mul_cancel₀ _ hx₀]
  · rw [coord_one_smul, hu, inv_div, div_mul_eq_mul_div, ← invariant_def, hxy, invariant_def,
      mul_div_assoc, mul_div_cancel₀ _ (coord_zero_ne_zero hy (fun h ↦ ?_))]
    rw [h, invariant_def (0 : V), coord_apply_zero, zero_mul, invariant_eq_zero_iff hx] at hxy
    exact h0 hxy

/-! ### The reduced space is `ℂ` -/

/-- The point of `ℂ²` with complex coordinates `(a, b)`. -/
def ofCoords (a b : ℂ) : V :=
  complexEuclideanEquivRealProd (Fin 2) (WithLp.toLp 2 ![a, b])

/-- The first coordinate of `ofCoords a b` is `a`. -/
@[simp]
theorem coord_zero_ofCoords (a b : ℂ) : coord 0 (ofCoords a b) = a := by
  simp [ofCoords, coord]

/-- The second coordinate of `ofCoords a b` is `b`. -/
@[simp]
theorem coord_one_ofCoords (a b : ℂ) : coord 1 (ofCoords a b) = b := by
  simp [ofCoords, coord]

/-- `ofCoords` is continuous. -/
theorem continuous_ofCoords : Continuous fun p : ℂ × ℂ ↦ ofCoords p.1 p.2 := by
  unfold ofCoords
  fun_prop

/-- A point of the zero level with invariant `w`: `(√|w|, w / √|w|)`. -/
def levelSection (w : ℂ) : V :=
  ofCoords (√‖w‖ : ℂ) (w / (√‖w‖ : ℂ))

/-- The section `levelSection` is continuous, also at `0`, where `|w / √|w|| = √|w|` tends to
`0`. -/
theorem continuous_levelSection : Continuous levelSection := by
  have hn (w : ℂ) : ‖w / (√‖w‖ : ℂ)‖ = √‖w‖ := by
    rw [norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]
  have hd : Continuous fun w : ℂ ↦ w / (√‖w‖ : ℂ) := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw
    · rw [ContinuousAt, zero_div, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hn]
      simpa using (continuous_norm.sqrt.tendsto (0 : ℂ))
    · exact continuousAt_id.div (continuous_ofReal.comp continuous_norm.sqrt).continuousAt
        (by simpa using hw)
  exact continuous_ofCoords.comp ((continuous_ofReal.comp continuous_norm.sqrt).prodMk hd)

/-- The section takes values in the zero level. -/
theorem momentMap_levelSection (w : ℂ) : momentMap (levelSection w) = 0 := by
  rw [momentMap_eq_zero_iff, levelSection, coord_zero_ofCoords, coord_one_ofCoords, norm_div,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.div_sqrt]

/-- The section is a right inverse of the invariant. -/
@[simp]
theorem invariant_levelSection (w : ℂ) : invariant (levelSection w) = w := by
  rw [invariant_def, levelSection, coord_zero_ofCoords, coord_one_ofCoords]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact mul_div_cancel₀ _ (by simpa using hw)

/-- The singular reduced space `μ⁻¹(0) / S¹` of the circle acting with weights `(1, -1)`, the
orbit space of the preimage of the coadjoint orbit `{0}`. -/
abbrev ReducedSpace : Type :=
  orbitRel.Quotient Circle (isEquivariantMomentMap.orbitPreimageSubMulAction 0)

/-- **The reduced space at the singular value `0` is the plane**: `Φ = z₀ z₁` descends to a
homeomorphism `μ⁻¹(0) / S¹ ≃ ℂ`. -/
def reducedSpaceHomeomorph : ReducedSpace ≃ₜ ℂ where
  toFun := Quotient.lift (fun x ↦ invariant x) fun x y ⟨g, hg⟩ ↦ by
    rw [← hg, SubMulAction.val_smul, invariant_smul]
  invFun w := Quotient.mk _ ⟨levelSection w,
    isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.2 (momentMap_levelSection w)⟩
  left_inv := Quotient.ind fun x ↦ Quotient.sound <| by
    obtain ⟨g, hg⟩ := exists_smul_eq_of_invariant_eq
      (isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.1 x.property)
      (momentMap_levelSection (invariant x)) (invariant_levelSection _).symm
    exact ⟨g, Subtype.ext hg⟩
  right_inv := invariant_levelSection
  continuous_toFun := (continuous_invariant.comp continuous_subtypeVal).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_levelSection.subtype_mk _)

/-- The homeomorphism sends the orbit of `x` to `Φ x = z₀ z₁`. -/
@[simp]
theorem reducedSpaceHomeomorph_mk (x : isEquivariantMomentMap.orbitPreimageSubMulAction 0) :
    reducedSpaceHomeomorph (Quotient.mk _ x) = invariant x := by
  rw [reducedSpaceHomeomorph]
  rfl

/-- The zero level contains the origin. -/
theorem zero_mem_orbitPreimageSubMulAction :
    (0 : V) ∈ isEquivariantMomentMap.orbitPreimageSubMulAction 0 :=
  isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.2 <|
    momentMap_eq_zero_iff.2 <| by rw [coord_apply_zero, coord_apply_zero]

/-- **The stratum of the fixed point is the origin of `ℂ`**: the orbit-type piece of the zero
level with stabilizer the whole circle is sent to `{0}`. -/
theorem image_setOf_stabilizer_eq_top :
    (fun x ↦ reducedSpaceHomeomorph (Quotient.mk _ x)) ''
      {x : isEquivariantMomentMap.orbitPreimageSubMulAction 0 | stabilizer Circle (x : V) = ⊤} =
      {0} := by
  ext w
  simp only [mem_image, mem_ofPred_eq, mem_singleton_iff, reducedSpaceHomeomorph_mk]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun hw ↦ ⟨⟨0, zero_mem_orbitPreimageSubMulAction⟩,
    stabilizer_zero, by rw [hw, invariant_def, coord_apply_zero, zero_mul]⟩⟩
  have hx₀ := isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.1 x.property
  rw [← hw, invariant_eq_zero_iff hx₀, ← stabilizer_eq_top_iff, hx]

/-- **The free stratum is `ℂ ∖ {0}`**: the orbit-type piece of the zero level on which the circle
acts freely is sent onto the complement of the origin. -/
theorem image_setOf_stabilizer_eq_bot :
    (fun x ↦ reducedSpaceHomeomorph (Quotient.mk _ x)) ''
      {x : isEquivariantMomentMap.orbitPreimageSubMulAction 0 | stabilizer Circle (x : V) = ⊥} =
      {0}ᶜ := by
  ext w
  simp only [mem_image, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff,
    reducedSpaceHomeomorph_mk]
  refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun hw ↦ ⟨⟨levelSection w,
    isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.2 (momentMap_levelSection w)⟩,
    ?_, invariant_levelSection w⟩⟩
  · have hx₀ := isEquivariantMomentMap.mem_orbitPreimageSubMulAction_zero.1 x.property
    rw [← hw, invariant_eq_zero_iff hx₀, ← Ne, ← stabilizer_eq_bot_iff]
    exact hx
  · rw [stabilizer_eq_bot_iff, Ne,
      ← invariant_eq_zero_iff (momentMap_levelSection w), invariant_levelSection]
    exact hw

/-! ### The reduced form on the free stratum -/

/-- The derivative of the invariant: `dΦ_x v = z₀ v₁ + z₁ v₀`. -/
theorem hasFDerivAt_invariant (x : V) :
    HasFDerivAt invariant (coord 0 x • complexCoordCLM 1 + coord 1 x • complexCoordCLM 0) x :=
  (complexCoordCLM 0).hasFDerivAt.mul (complexCoordCLM 1).hasFDerivAt

/-- The weight of the identity character is nonzero. -/
theorem weight_ne_zero : weight ≠ 0 := fun h ↦ by
  have h₁ := weight_generator
  rw [h] at h₁
  exact zero_ne_one h₁

/-- A vector `v` is tangent to the zero level at `x`, that is `dμ_x v = 0` for the weight model
`μ` of the action, exactly when `Re (conj z₀ v₀) = Re (conj z₁ v₁)`. -/
theorem fderiv_weightMomentMap_apply_eq_zero_iff (x v : V) :
    fderiv ℝ (weightMomentMap weights) x v = 0 ↔
      x.1 0 * v.1 0 + x.2 0 * v.2 0 = x.1 1 * v.1 1 + x.2 1 * v.2 1 := by
  rw [(hasFDerivAt_weightMomentMap weights x).fderiv]
  simp only [Fin.sum_univ_two, weights, neg_add_rev, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul,
    ContinuousLinearMap.coe_fst', smul_neg]
  rw [← sub_eq_add_neg, ← sub_smul, smul_eq_zero, or_iff_left weight_ne_zero]
  constructor <;> intro h <;> linarith

/-- **The reduced form on the free stratum.** In the coordinate `ζ = z₀ z₁` of the free stratum
`ℂ ∖ {0}`, the reduced symplectic form is `dx ∧ dy / (2 |ζ|)`: at every point `x ≠ 0` of the zero
level, the standard form `ω` on two vectors `v`, `w` tangent to the level (`dμ_x v = dμ_x w = 0`,
with `μ` written as the weight model) is `Im (conj (dΦ_x v) dΦ_x w) / (2 |Φ x|)`. -/
theorem stdSymplecticForm_eq_div {x : V} (hx : momentMap x = 0) (h0 : x ≠ 0) {v w : V}
    (hv : fderiv ℝ (weightMomentMap weights) x v = 0)
    (hw : fderiv ℝ (weightMomentMap weights) x w = 0) :
    stdSymplecticForm v w = imInnerSymplecticForm ℂ (fderiv ℝ invariant x v)
      (fderiv ℝ invariant x w) / (2 * ‖invariant x‖) := by
  have hR : ‖invariant x‖ = x.1 0 ^ 2 + x.2 0 ^ 2 := by
    rw [norm_invariant hx, coord, complexCoordCLM_apply,
      norm_complexEuclideanEquivRealProd_symm_apply_sq, halfSqRadii_apply]
    ring
  have hL : x.1 0 ^ 2 + x.2 0 ^ 2 = x.1 1 ^ 2 + x.2 1 ^ 2 := by
    have h := momentMap_eq_zero_iff.1 hx
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h
    simp only [coord, complexCoordCLM_apply, norm_complexEuclideanEquivRealProd_symm_apply_sq,
      halfSqRadii_apply] at h
    linarith
  have hpos : 2 * ‖invariant x‖ ≠ 0 :=
    mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 ((invariant_eq_zero_iff hx).not.2 h0))
  rw [fderiv_weightMomentMap_apply_eq_zero_iff] at hv hw
  rw [eq_div_iff hpos, hR, (hasFDerivAt_invariant x).fderiv, imInnerSymplecticForm_apply,
    stdSymplecticForm_euclideanSpace_apply]
  simp only [add_apply, smul_apply, complexCoordCLM_apply,
    complexEuclideanEquivRealProd_symm_apply, coord, RCLike.inner_apply, smul_eq_mul,
    Fin.sum_univ_two, mul_im, mul_re, add_re, add_im, conj_re, conj_im, ofReal_re, ofReal_im,
    I_re, I_im]
  -- With `A = conj z₀ v₀`, `B = conj z₁ v₁`, `C = conj z₀ w₀`, `D = conj z₁ w₁`, the difference of
  -- the two sides is `Im (conj (A - B) (D - C))` up to multiples of `|z₀|² - |z₁|²`, and tangency
  -- says `Re A = Re B` and `Re C = Re D`.
  linear_combination (v.1 0 * w.2 0 - v.2 0 * w.1 0 + v.1 1 * w.2 1 - v.2 1 * w.1 1) * hL -
    ((x.1 1 * w.2 1 - x.2 1 * w.1 1) - (x.1 0 * w.2 0 - x.2 0 * w.1 0)) * hv -
    ((x.1 0 * v.2 0 - x.2 0 * v.1 0) - (x.1 1 * v.2 1 - x.2 1 * v.1 1)) * hw

/-! ### Weights `(1, 1)`: the zero level is the origin -/

section Diagonal

variable
  {h : (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 2))).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra}

/-- **For the diagonal circle action on `ℂ²` the zero level is the origin.** With weights
`(1, 1)` the moment map is `μ(z) = -½ |z|² ψ₀`, which vanishes only at `0`. -/
theorem diagonal_mem_orbitPreimageSubMulAction_zero_iff {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ h.orbitPreimageSubMulAction 0 ↔ z = 0 := by
  rw [h.mem_orbitPreimageSubMulAction_zero, smul_eq_zero,
    or_iff_left imCircleLieAlgebra_ne_zero, neg_eq_zero, div_eq_zero_iff,
    or_iff_left two_ne_zero, sq_eq_zero_iff, norm_eq_zero]

/-- The origin is fixed by the whole circle, so the zero level is a single orbit-type piece. -/
theorem diagonal_stabilizer_zero : stabilizer Circle (0 : EuclideanSpace ℂ (Fin 2)) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.2 fun g ↦ smul_zero g

/-- **For the diagonal circle action on `ℂ²` the reduced space at `0` is a point.** -/
theorem diagonal_subsingleton_reducedSpace :
    Subsingleton (orbitRel.Quotient Circle (h.orbitPreimageSubMulAction 0)) :=
  ⟨Quotient.ind₂ fun x y ↦ congrArg (Quotient.mk _) <| Subtype.ext <| by
    rw [diagonal_mem_orbitPreimageSubMulAction_zero_iff.1 x.property,
      diagonal_mem_orbitPreimageSubMulAction_zero_iff.1 y.property]⟩

end Diagonal

end TauCeti.Examples.SingularReduction
