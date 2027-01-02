/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Adelization.Smooth
public import TauCeti.NumberTheory.ModularForms.RaisingLowering.Basic
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear
public import TauCeti.RepresentationTheory.GL2.CompactCartan
import TauCeti.Geometry.Lie.Exponential.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.Adelization.Inverse
import TauCeti.NumberTheory.ModularForms.UnitarySlash.GroupDerivative
import TauCeti.NumberTheory.ModularForms.UnitarySlash.Smooth
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic

/-!
# The differential equations of the adelization

Let `J` be an open subgroup of `GL₂(𝔸_f)` over `ℚ` with `Ô^× ⊆ det J`, let `η` be a character of
`J`, and let `Φ` be a smooth function of finite level on `GL₂(ℝ) × GL₂(𝔸_f)` that is an adelic lift,
in weight `k`, of a function `f` on the upper half-plane, which is then smooth. The Lie algebra
`𝔤𝔩₂(ℂ)` acts on `Φ` by right differentiation. For a real matrix `X = (x₀₀ x₀₁; x₁₀ x₁₁)` and
`F = f |ᵤ g`,

`(X Φ)(γ g u) = η(u) ((k/2 (x₀₀ - x₁₁) - i k x₁₀) F(i) + (x₀₁ + x₁₀) ∂F/∂x (i)
  + (x₀₀ - x₁₁) ∂F/∂y (i))`.

For the compact Cartan basis `W = -i (X - Y)`, `U = (H + i (X + Y)) / 2`, `L = (H - i (X + Y)) / 2`
of `𝔰𝔩₂(ℂ)` (`TauCeti.compactCartanH`, `TauCeti.compactCartanX`, `TauCeti.compactCartanY`), with
`H = diag(1, -1)`, `X = E₁₂`, `Y = E₂₁`, this gives:

* `W Φ = k Φ`;
* `U Φ = 2i Φ'`, where `Φ'` is the adelic lift in weight `k + 2` of `δ_k f = ∂f + k / (2iy) f`;
* `L Φ = -2i Φ''`, where `Φ''` is the adelic lift in weight `k - 2` of `λ f = y² \bar∂ f`.

So `f` is holomorphic exactly when `L Φ = 0`, and then the Casimir operator
`Ω = (H² + 2XY + 2YX) / 4` acts on `Φ` by the scalar `k (k - 2) / 4`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.lie_map_algebraMap_apply`: the derived action of real matrices.
* `TauCeti.AdelicGL2.IsAdelicLift.lie_compactCartanH`: the weight equation.
* `TauCeti.AdelicGL2.IsAdelicLift.lie_one`: the centre of `𝔤𝔩₂(ℂ)` acts by zero.
* `TauCeti.AdelicGL2.IsAdelicLift.lie_compactCartanX`,
  `TauCeti.AdelicGL2.lie_compactCartanX_smoothAdelize`: the raising formula.
* `TauCeti.AdelicGL2.IsAdelicLift.lie_compactCartanY`,
  `TauCeti.AdelicGL2.lie_compactCartanY_smoothAdelize`: the lowering formula.
* `TauCeti.AdelicGL2.IsAdelicLift.lie_compactCartanY_eq_zero_iff`: holomorphy of `f` is the equation
  `L Φ = 0`.
* `TauCeti.AdelicGL2.IsAdelicLift.gl2Casimir_eq`: the Casimir equation.
* `TauCeti.AdelicGL2.raisingOperator_mem_levelFunctions`,
  `TauCeti.AdelicGL2.loweringOperator_mem_levelFunctions`: the raising operator, on smooth
  functions, and the lowering operator, on all functions, preserve the level and the character, and
  shift the weight.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20, for the lift, and §6.5 for the action of `𝔤𝔩₂`.
* W. Zhang, [*Weil representation and arithmetic fundamental
  lemma*](https://arxiv.org/abs/1909.02697), arXiv:1909.02697, §1.2, pp. 6–7, for holomorphy as
  annihilation by the lowering element. The element `L` here is `-i` times the lowering matrix
  displayed there.
-/

public noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField Topology
open UpperHalfPlane hiding I
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open TauCeti.UpperHalfPlane

namespace AdelicGL2

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}

/-! ### Raising and lowering functions of level `J` -/

/-- **The raising operator preserves the level and the character** of a smooth function, and raises
the weight by `2`. -/
theorem raisingOperator_mem_levelFunctions (hf : f ∈ levelFunctions J η k)
    (hs : IsSmoothOnUpperHalfPlane f) : raisingOperator k f ∈ levelFunctions J η (k + 2) := by
  rw [mem_levelFunctions_iff]
  intro γ hγ h
  have hγ' : GeneralLinearGroup.map (algebraMap ℚ ℝ) γ ∈ GLPos (Fin 2) ℝ :=
    (GeneralLinearGroup.map_mem_glpos_iff (algebraMap_mono ℝ)).mpr hγ
  rw [← raisingOperator_const_smul, ← mem_levelFunctions_iff.mp hf γ hγ h]
  exact funext fun z ↦ (raisingOperator_unitarySlash k ((mem_glpos _).mp hγ')
    (hs.differentiableAt _)).symm

/-- **The lowering operator preserves the level and the character**, and lowers the weight by
`2`. -/
theorem loweringOperator_mem_levelFunctions (hf : f ∈ levelFunctions J η k) :
    loweringOperator f ∈ levelFunctions J η (k - 2) := by
  rw [mem_levelFunctions_iff]
  intro γ hγ h
  have hγ' : GeneralLinearGroup.map (algebraMap ℚ ℝ) γ ∈ GLPos (Fin 2) ℝ :=
    (GeneralLinearGroup.map_mem_glpos_iff (algebraMap_mono ℝ)).mpr hγ
  rw [← loweringOperator_const_smul, ← mem_levelFunctions_iff.mp hf γ hγ h,
    loweringOperator_unitarySlash k ((mem_glpos _).mp hγ')]

/-! ### The derived action of real matrices -/

variable {Φ : smoothFunctions}

/-- **The derived action of a real matrix `X = (x₀₀ x₀₁; x₁₀ x₁₁)` on an adelic lift**, at the point
`γ g u`: with `F = f |ᵤ g`, it is
`η(u) ((k/2 (x₀₀ - x₁₁) - i k x₁₀) F(i) + (x₀₁ + x₁₀) ∂F/∂x (i) + (x₀₀ - x₁₁) ∂F/∂y (i))`. -/
theorem IsAdelicLift.lie_map_algebraMap_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (X : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℚ)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅X.map (algebraMap ℝ ℂ), Φ⁆ : smoothFunctions).val
        (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * (((k : ℂ) / 2 * (X 0 0 - X 1 1) - I * k * X 1 0) *
          unitarySlash k g f UpperHalfPlane.I +
        ((X 0 1 + X 1 0) * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I 1 +
          (X 0 0 - X 1 1) * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I I)) := by
  have hdiff : DifferentiableAt ℝ (unitarySlash k g f ∘ ofComplex) I := by
    rw [← coe_I]
    exact (h.isSmoothOnUpperHalfPlane.unitarySlash k hg).differentiableAt UpperHalfPlane.I
  have h0 : TauCeti.expUnit ((0 : ℝ) • X) = 1 := by rw [zero_smul, TauCeti.expUnit_zero]
  have hX := Matrix.hasDerivAt_expUnit_smul_entry X
  have hslash := (hasDerivAt_unitarySlash_apply_I k hdiff (h := fun s : ℝ ↦
    (TauCeti.expUnit (s • X) : GL (Fin 2) ℝ)) h0 hX).const_mul (η u : ℂ)
  have hlie := adelicSmoothFunctions.hasDerivAt_apply_mul_expUnit_smul_zero_lie_map_algebraMap X Φ
    (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g)
    (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u)
  rw [glEquiv_ofRat_mul_ofReal_mul_ofFinite]
  refine hlie.unique (hslash.congr_of_eventuallyEq ?_)
  filter_upwards [GeneralLinearGroup.eventually_det_pos_of_continuousAt (h := fun s : ℝ ↦
    (TauCeti.expUnit (s • X) : GL (Fin 2) ℝ)) (fun i j ↦ (hX i j).continuousAt)
    (by rw [h0, map_one, Units.val_one]; exact one_pos)] with s hdet
  -- Right translation by `exp (s X)` changes the real factor `g` only.
  have hps : (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g * TauCeti.expUnit (s • X),
      GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ * u) =
      glEquiv (ofRat γ * ofReal (g * TauCeti.expUnit (s • X)) * ofFinite u) := by
    rw [glEquiv_ofRat_mul_ofReal_mul_ofFinite, mul_assoc]
  have hgs : 0 < (g * TauCeti.expUnit (s • X)).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hg hdet
  rw [hps]
  exact (h.apply_mul γ hgs u).trans (by rw [unitarySlash_mul])

/-- The derived action of `H = diag(1, -1)` on an adelic lift. -/
private theorem lie_diagonal_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ), Φ⁆ :
        smoothFunctions).val (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * (k * unitarySlash k g f UpperHalfPlane.I +
        2 * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I I) := by
  rw [h.lie_map_algebraMap_apply _ γ hg u]
  simp
  ring

/-- The derived action of `X + Y = (0 1; 1 0)` on an adelic lift. -/
private theorem lie_symmetric_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ), Φ⁆ :
        smoothFunctions).val (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * (2 * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I 1 -
        I * k * unitarySlash k g f UpperHalfPlane.I) := by
  rw [h.lie_map_algebraMap_apply _ γ hg u]
  simp
  ring

/-- The derived action of the infinitesimal rotation `X - Y = (0 1; -1 0)` on an adelic lift. -/
private theorem lie_rotation_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ), Φ⁆ :
        smoothFunctions).val (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * (I * k * unitarySlash k g f UpperHalfPlane.I) := by
  rw [h.lie_map_algebraMap_apply _ γ hg u]
  simp

/-! ### The compact Cartan basis -/

/-- The value of a combination `c (Φ₁ + d Φ₂)`. -/
private theorem smul_add_smul_val (c d : ℂ) (Φ₁ Φ₂ : smoothFunctions)
    (p : GL (Fin 2) ℝ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    (c • (Φ₁ + d • Φ₂) : smoothFunctions).val p = c * (Φ₁.val p + d * Φ₂.val p) := by
  rw [Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, Subalgebra.coe_add, Pi.add_apply,
    Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The zero function of finite level is an adelic lift of `0`. -/
private theorem isAdelicLift_zero_val :
    IsAdelicLift J η k 0 fun x ↦ (0 : smoothFunctions).val (glEquiv x) := by
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  exact IsAdelicLift.zero

/-- If `Φ` is an adelic lift of `f`, then `c • Φ` is an adelic lift of `c • f`. -/
private theorem isAdelicLift_smul_val (c : ℂ) (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x)) :
    IsAdelicLift J η k (c • f) fun x ↦ (c • Φ : smoothFunctions).val (glEquiv x) := by
  simp only [Subalgebra.coe_smul, Pi.smul_apply]
  exact h.smul c

/-- `U = (H + i (X + Y)) / 2`, with `H` and `X + Y` images of real matrices. -/
private theorem compactCartanX_eq_map :
    compactCartanX = (1 / 2 : ℂ) • ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ) + I • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  rw [compactCartanX_eq, compactCartanReflection_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `L = (H - i (X + Y)) / 2`, with `H` and `X + Y` images of real matrices. -/
private theorem compactCartanY_eq_map :
    compactCartanY = (1 / 2 : ℂ) • ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ) +
        -I • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) := by
  rw [compactCartanY_eq, compactCartanReflection_def, sub_eq_add_neg, ← _root_.neg_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `W = -i (X - Y)`, with `X - Y` the image of a real matrix. -/
private theorem compactCartanH_eq_map :
    compactCartanH =
      -I • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) := by
  rw [compactCartanH_eq, gl2RotationGenerator_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The value of `U Φ` at `γ g u`. -/
private theorem lie_compactCartanX_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅compactCartanX, Φ⁆ : smoothFunctions).val (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * unitarySlash (k + 2) g ((2 * I) • raisingOperator k f) UpperHalfPlane.I := by
  rw [unitarySlash_smul _ hg, Pi.smul_apply, smul_eq_mul,
    ← raisingOperator_unitarySlash k hg (h.isSmoothOnUpperHalfPlane.differentiableAt _),
    raisingOperator_apply_I, compactCartanX_eq_map, smul_lie, add_lie, smul_lie, smul_add_smul_val,
    lie_diagonal_apply h γ hg u, lie_symmetric_apply h γ hg u]
  linear_combination ((η u : ℂ) * k * unitarySlash k g f UpperHalfPlane.I / 2 +
    (η u : ℂ) * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I I) * I_sq

/-- The value of `L Φ` at `γ g u`. -/
private theorem lie_compactCartanY_apply (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (u : J) :
    (⁅compactCartanY, Φ⁆ : smoothFunctions).val (glEquiv (ofRat γ * ofReal g * ofFinite u)) =
      η u * unitarySlash (k - 2) g ((-2 * I) • loweringOperator f) UpperHalfPlane.I := by
  rw [unitarySlash_smul _ hg, Pi.smul_apply, smul_eq_mul,
    ← loweringOperator_unitarySlash k hg, loweringOperator_apply_I,
    compactCartanY_eq_map, smul_lie, add_lie, smul_lie, smul_add_smul_val,
    lie_diagonal_apply h γ hg u, lie_symmetric_apply h γ hg u]
  linear_combination ((η u : ℂ) * k * unitarySlash k g f UpperHalfPlane.I / 2 +
    (η u : ℂ) * fderiv ℝ (unitarySlash k g f ∘ ofComplex) I I) * I_sq

section Equations

variable (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
  (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
  (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)

include h hJ hdet

/-- **The weight equation** `W Φ = k Φ`, for `W = -i (X - Y)`: the infinitesimal form of the
transformation by `e^{ikθ}` under rotations. -/
theorem IsAdelicLift.lie_compactCartanH : ⁅compactCartanH, Φ⁆ = (k : ℂ) • Φ := by
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨x, rfl⟩ := glEquiv.surjective p
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
  rw [compactCartanH_eq_map, smul_lie, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
    lie_rotation_apply h γ hg u, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
    h.apply_mul γ hg u]
  linear_combination -((η u : ℂ) * k * unitarySlash k g f UpperHalfPlane.I) * I_sq

/-- **The centre of `𝔤𝔩₂(ℂ)` kills an adelic lift**: the scalar matrices of positive real numbers
act trivially on it, by the normalization of the slash operator. -/
theorem IsAdelicLift.lie_one : ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), Φ⁆ = 0 := by
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨x, rfl⟩ := glEquiv.surjective p
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq hJ hdet x
  simpa using h.lie_map_algebraMap_apply 1 γ hg u

/-- **The raising formula**: `U Φ` is the adelic lift in weight `k + 2` of `2i δ_k f`, for
`U = (H + i (X + Y)) / 2`. -/
theorem IsAdelicLift.lie_compactCartanX :
    IsAdelicLift J η (k + 2) ((2 * I) • raisingOperator k f)
      fun x ↦ (⁅compactCartanX, Φ⁆ : smoothFunctions).val (glEquiv x) :=
  .of_apply_mul hJ hdet fun γ _ u hg ↦ lie_compactCartanX_apply h γ hg u

/-- **The lowering formula**: `L Φ` is the adelic lift in weight `k - 2` of `-2i λ f`, for
`L = (H - i (X + Y)) / 2` and `λ f = y² \bar∂ f`. -/
theorem IsAdelicLift.lie_compactCartanY :
    IsAdelicLift J η (k - 2) ((-2 * I) • loweringOperator f)
      fun x ↦ (⁅compactCartanY, Φ⁆ : smoothFunctions).val (glEquiv x) :=
  .of_apply_mul hJ hdet fun γ _ u hg ↦ lie_compactCartanY_apply h γ hg u

/-- **Holomorphy is the lowering equation**: a function `f` on the upper half-plane with a smooth
adelic lift `Φ` is holomorphic exactly when `L Φ = 0`, with `L = (H - i (X + Y)) / 2`. -/
theorem IsAdelicLift.lie_compactCartanY_eq_zero_iff :
    ⁅compactCartanY, Φ⁆ = 0 ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have hL := h.lie_compactCartanY hJ hdet
  rw [← loweringOperator_eq_zero_iff h.isSmoothOnUpperHalfPlane.differentiableAt]
  constructor
  · intro h0
    rw [h0] at hL
    -- The zero function lifts `-2i λ f` and `0`, and a lift determines the function on `ℍ`.
    have hzero : (-2 * I) • loweringOperator f = 0 :=
      hL.deadelize_eq.symm.trans (isAdelicLift_zero_val (J := J) (η := η)).deadelize_eq
    exact (smul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero)
  · intro h0
    rw [h0, smul_zero] at hL
    exact smoothFunctions_eq_of_isAdelicLift hJ hdet hL isAdelicLift_zero_val

end Equations

/-- **The Casimir equation**: if `f` is holomorphic, then the Casimir operator
`Ω = (H² + 2XY + 2YX) / 4` acts on its adelic lift `Φ` in weight `k` by `k (k - 2) / 4`. -/
theorem IsAdelicLift.gl2Casimir_eq (h : IsAdelicLift J η k f fun x ↦ Φ.val (glEquiv x))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    gl2Casimir smoothFunctions Φ = ((k : ℂ) * (k - 2) / 4) • Φ :=
  gl2Casimir_apply_of_lie_compactCartanY_eq_zero
    (h.lie_compactCartanH hJ hdet)
    ((h.lie_compactCartanY_eq_zero_iff hJ hdet).mpr hf)

/-! ### The equations for the smooth adelization -/

section SmoothAdelize

variable (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
  (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
  (hf : f ∈ levelFunctions J η k) (hs : IsSmoothOnUpperHalfPlane f)

/-- **The raising formula** `U Φ_f = 2i Φ_{δ_k f}`, with the adelization of `δ_k f` in weight
`k + 2`. -/
theorem lie_compactCartanX_smoothAdelize :
    ⁅compactCartanX, smoothAdelize hJ hdet hη hf hs⁆ =
      (2 * I) • smoothAdelize hJ hdet hη (raisingOperator_mem_levelFunctions hf hs)
        (hs.raisingOperator k) :=
  smoothFunctions_eq_of_isAdelicLift hJ hdet
    ((isAdelicLift_smoothAdelize hJ hdet hη hf hs).lie_compactCartanX hJ hdet)
    (isAdelicLift_smul_val (2 * I) (isAdelicLift_smoothAdelize hJ hdet hη
      (raisingOperator_mem_levelFunctions hf hs) (hs.raisingOperator k)))

/-- **The lowering formula** `L Φ_f = -2i Φ_{λ f}`, with the adelization of `λ f = y² \bar∂ f` in
weight `k - 2`. -/
theorem lie_compactCartanY_smoothAdelize :
    ⁅compactCartanY, smoothAdelize hJ hdet hη hf hs⁆ =
      (-2 * I) • smoothAdelize hJ hdet hη (loweringOperator_mem_levelFunctions hf)
        hs.loweringOperator :=
  smoothFunctions_eq_of_isAdelicLift hJ hdet
    ((isAdelicLift_smoothAdelize hJ hdet hη hf hs).lie_compactCartanY hJ hdet)
    (isAdelicLift_smul_val (-2 * I) (isAdelicLift_smoothAdelize hJ hdet hη
      (loweringOperator_mem_levelFunctions hf) hs.loweringOperator))

end SmoothAdelize

end AdelicGL2

end TauCeti
