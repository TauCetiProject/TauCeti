/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The open unit ball is diffeomorphic to the whole space

The open unit ball of a real inner product space `F` is an open subset of `F`, hence a manifold
modelled on `F`. It is diffeomorphic to `F` itself, by `v ↦ v / √(1 - ‖v‖²)`, with inverse
`v ↦ v / √(1 + ‖v‖²)`. This is Mathlib's `OpenPartialHomeomorph.univUnitBall`, read as a
diffeomorphism of manifolds.

In particular, a subset of a manifold that is the image of a smooth embedding of `ℝᵏ` is also the
image of a smooth embedding of the open unit disc of `ℝᵏ`. Conversely, every interior point of a
finite-dimensional smooth real manifold has arbitrarily small open neighbourhoods diffeomorphic to
the whole model vector space, sending the point to `0`.

## Main definitions

* `TauCeti.unitBallDiffeomorph`: the diffeomorphism between the open unit ball and the whole space.
* `TauCeti.ballDiffeomorph`: the radial diffeomorphism onto an open ball of positive radius,
  with `coe_ballDiffeomorph_apply` and `ballDiffeomorph_symm_apply` giving both radial formulas.
* `TauCeti.doubleBallDiffeomorph`: a radial diffeomorphism to the open ball of radius two
  fixing the unit sphere.

## Main results

* `TauCeti.exists_isSmoothEmbedding_unitBall`: the image of a smooth embedding of a real vector
  space of dimension `k` is the image of a smooth embedding of the open unit disc of `ℝᵏ`, with
  the centre going to the image of `0`.
* `TauCeti.exists_diffeomorph_opens_of_isInteriorPoint` and `TauCeti.exists_diffeomorph_opens`:
  every interior point (hence every point of a boundaryless manifold) has an open neighbourhood
  inside any given neighbourhood that is smoothly diffeomorphic to the whole model vector space,
  sending the point to `0`.
-/

public section

noncomputable section

open Filter Manifold Metric OpenPartialHomeomorph Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The open unit ball is diffeomorphic to the whole space**, by `v ↦ v / √(1 - ‖v‖²)`, with
inverse `v ↦ v / √(1 + ‖v‖²)`. -/
def unitBallDiffeomorph : unitBallOpens F ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ F where
  toFun v := univUnitBall.symm v
  invFun v := ⟨univUnitBall v, by
    rw [← SetLike.mem_coe, coe_unitBallOpens, ← univUnitBall_target]
    exact univUnitBall.map_source (mem_univ v)⟩
  left_inv v := Subtype.ext (univUnitBall.right_inv (by
    rw [univUnitBall_target, ← coe_unitBallOpens]; exact v.property))
  right_inv v := univUnitBall.left_inv (mem_univ v)
  contMDiff_toFun :=
    contDiffOn_univUnitBall_symm.contMDiffOn.comp_contMDiff contMDiff_subtypeVal fun v ↦ by
      rw [← coe_unitBallOpens]; exact v.property
  contMDiff_invFun :=
    (ContMDiff.subtypeVal_comp_iff (unitBallOpens F) _).1 contDiff_univUnitBall.contMDiff

variable {F}

/-- The diffeomorphism from the open unit ball to the whole space is `univUnitBall.symm`. -/
theorem unitBallDiffeomorph_apply (v : unitBallOpens F) :
    unitBallDiffeomorph F v = univUnitBall.symm (v : F) := by
  rw [unitBallDiffeomorph]
  rfl

/-- The inverse diffeomorphism is `univUnitBall`. -/
theorem coe_unitBallDiffeomorph_symm_apply (v : F) :
    ((unitBallDiffeomorph F).symm v : F) = univUnitBall v := by
  rw [unitBallDiffeomorph]
  rfl

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial diffeomorphism onto the open ball of positive radius `r`. -/
def ballDiffeomorph {r : ℝ} (hr : 0 < r) :
    E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ballOpens E r :=
  (unitBallDiffeomorph E).symm.trans
    ((Diffeomorph.smulAdd ∞ r 0 hr.ne').subtype fun x ↦ by
      simp only [mem_unitBallOpens, mem_ballOpens, Diffeomorph.smulAdd_apply, add_zero,
        norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_iff_right₀ hr).symm.trans (by rw [mul_one]))

/-- The radial diffeomorphism onto a ball is `OpenPartialHomeomorph.univBall`. -/
@[simp]
theorem coe_ballDiffeomorph_apply {r : ℝ} (hr : 0 < r) (x : E) :
    (ballDiffeomorph hr x : E) = OpenPartialHomeomorph.univBall 0 r x := by
  simp only [ballDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.subtype_apply_coe, Diffeomorph.smulAdd_apply, add_zero,
    coe_unitBallDiffeomorph_symm_apply]
  rw [OpenPartialHomeomorph.univBall_apply hr]
  simp only [vadd_eq_add, add_zero, OpenPartialHomeomorph.univUnitBall_apply, smul_smul,
    div_eq_mul_inv]

/-- The inverse of the radial diffeomorphism onto the ball of radius `r`, in explicit coordinates:
`y ↦ (√(r ^ 2 - ‖y‖ ^ 2))⁻¹ • y`. -/
@[simp]
theorem ballDiffeomorph_symm_apply {r : ℝ} (hr : 0 < r) (y : ballOpens E r) :
    (ballDiffeomorph hr).symm y =
      (√(r ^ 2 - ‖(y : E)‖ ^ 2))⁻¹ • (y : E) := by
  apply (ballDiffeomorph hr).injective
  apply Subtype.ext
  simp only [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply,
    coe_ballDiffeomorph_apply]
  have h := (OpenPartialHomeomorph.univBall (0 : E) r).right_inv (by
    rw [OpenPartialHomeomorph.univBall_target (0 : E) hr]
    exact mem_ball_zero_iff.mpr (mem_ballOpens.mp y.property))
  rw [OpenPartialHomeomorph.univBall_symm_apply hr] at h
  simpa only [dist_zero_right, vsub_eq_sub, sub_zero] using h.symm

/-- A radial diffeomorphism onto the open ball of radius two fixing the unit sphere. -/
def doubleBallDiffeomorph : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ballOpens E 2 :=
  (Diffeomorph.smulAdd ∞ (Real.sqrt 3)⁻¹ 0 (by positivity)).trans
    (ballDiffeomorph (E := E) (two_pos : 0 < (2 : ℝ)))

/-- The radial formula for the diffeomorphism onto the ball of radius two. -/
theorem coe_doubleBallDiffeomorph_apply (v : E) :
    (doubleBallDiffeomorph v : E) = (2 / Real.sqrt (3 + ‖v‖ ^ 2)) • v := by
  have h₃ : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hnorm : ‖(Real.sqrt 3)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h₃), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), inv_mul_eq_div]
  have hsqrt : Real.sqrt (1 + ‖v‖ ^ 2 / 3) * Real.sqrt 3 = Real.sqrt (3 + ‖v‖ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  simp only [doubleBallDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.smulAdd_apply, add_zero, coe_ballDiffeomorph_apply,
    OpenPartialHomeomorph.univBall_apply two_pos, vadd_eq_add, add_zero, hnorm, smul_smul]
  rw [← hsqrt]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [mul_comm (Real.sqrt 3)⁻¹, mul_assoc]

/-- The radial diffeomorphism fixes the origin. -/
@[simp]
theorem coe_doubleBallDiffeomorph_zero : (doubleBallDiffeomorph (0 : E) : E) = 0 := by
  rw [coe_doubleBallDiffeomorph_apply, smul_zero]

/-- The radial diffeomorphism fixes every point of the unit sphere. -/
@[simp]
theorem coe_doubleBallDiffeomorph_of_mem_sphere (u : sphere (0 : E) 1) :
    (doubleBallDiffeomorph (u : E) : E) = (u : E) := by
  rw [coe_doubleBallDiffeomorph_apply, mem_sphere_zero_iff_norm.1 u.property]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hs]

/-- The radius of the image under the radial diffeomorphism onto the ball of radius two. -/
theorem norm_doubleBallDiffeomorph (v : E) :
    ‖(doubleBallDiffeomorph v : E)‖ = 2 * ‖v‖ / Real.sqrt (3 + ‖v‖ ^ 2) := by
  rw [coe_doubleBallDiffeomorph_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div]

/-- The squared radius after radial rescaling. -/
theorem norm_doubleBallDiffeomorph_sq (v : E) :
    ‖(doubleBallDiffeomorph v : E)‖ ^ 2 = 4 * ‖v‖ ^ 2 / (3 + ‖v‖ ^ 2) := by
  have h : 0 < 3 + ‖v‖ ^ 2 := by positivity
  rw [norm_doubleBallDiffeomorph, div_pow, mul_pow, Real.sq_sqrt h.le]
  ring

/-- The inverse radial diffeomorphism scales a point of the ball of radius two by the
factor `√3 / √(4 - ‖w‖²)`. -/
theorem doubleBallDiffeomorph_symm_apply (w : ballOpens E 2) :
    doubleBallDiffeomorph.symm w = (Real.sqrt 3 / Real.sqrt (4 - ‖(w : E)‖ ^ 2)) • (w : E) := by
  simp only [doubleBallDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.smulAdd_symm_apply, sub_zero,
    ballDiffeomorph_symm_apply, inv_inv, show (2 : ℝ) ^ 2 = 4 by norm_num,
    smul_smul, div_eq_mul_inv]

/-- Radial rescaling preserves the closed unit ball. -/
@[simp]
theorem norm_doubleBallDiffeomorph_le_one_iff {v : E} :
    ‖(doubleBallDiffeomorph v : E)‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by
  have hp : 0 < 3 + ‖v‖ ^ 2 := by positivity
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_doubleBallDiffeomorph_sq, div_le_one hp,
    ← sq_le_one_iff₀ (norm_nonneg v)]
  constructor <;> intro h <;> linarith

/-- Radial rescaling preserves the exterior of the open unit ball. -/
@[simp]
theorem one_le_norm_doubleBallDiffeomorph_iff {v : E} :
    1 ≤ ‖(doubleBallDiffeomorph v : E)‖ ↔ 1 ≤ ‖v‖ := by
  have hp : 0 < 3 + ‖v‖ ^ 2 := by positivity
  rw [← one_le_sq_iff₀ (norm_nonneg _), norm_doubleBallDiffeomorph_sq, le_div_iff₀ hp,
    one_mul, ← one_le_sq_iff₀ (norm_nonneg v)]
  constructor <;> intro h <;> linarith

/-- Radial rescaling preserves the open unit ball. -/
@[simp]
theorem norm_doubleBallDiffeomorph_lt_one_iff {v : E} :
    ‖(doubleBallDiffeomorph v : E)‖ < 1 ↔ ‖v‖ < 1 := by
  simpa only [not_le] using not_congr (one_le_norm_doubleBallDiffeomorph_iff (v := v))

end

/-- The centre of the ball goes to `0`. -/
@[simp]
theorem unitBallDiffeomorph_zero :
    unitBallDiffeomorph F ⟨0, zero_mem_unitBallOpens _⟩ = 0 := by
  rw [unitBallDiffeomorph_apply, univUnitBall_symm_apply_zero]

/-- The norm of the radial diffeomorphism is the original radius divided by
`sqrt (1 - r²)`. -/
theorem norm_unitBallDiffeomorph (p : unitBallOpens F) :
    ‖unitBallDiffeomorph F p‖ = ‖(p : F)‖ / Real.sqrt (1 - ‖(p : F)‖ ^ 2) := by
  have hp : ‖(p : F)‖ < 1 := mem_unitBallOpens.1 p.property
  have hd : 0 < Real.sqrt (1 - ‖(p : F)‖ ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg (p : F)])
  rw [unitBallDiffeomorph_apply, OpenPartialHomeomorph.univUnitBall_symm_apply,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, inv_mul_eq_div]

/-- Conjugating an orthogonal map by the unit-ball diffeomorphism retains its Euclidean action. -/
theorem coe_unitBallDiffeomorph_symm_linearIsometryEquiv_unitBallDiffeomorph (R : F ≃ₗᵢ[ℝ] F)
    (p : TauCeti.unitBallOpens F) :
    ((TauCeti.unitBallDiffeomorph F).symm (R (TauCeti.unitBallDiffeomorph F p)) : F) =
      R p := by
  have hR (x : F) : OpenPartialHomeomorph.univUnitBall (R x) =
      R (OpenPartialHomeomorph.univUnitBall x) := by
    simp only [OpenPartialHomeomorph.univUnitBall_apply, R.norm_map, R.map_smul]
  rw [TauCeti.coe_unitBallDiffeomorph_symm_apply, hR,
    ← TauCeti.coe_unitBallDiffeomorph_symm_apply, Diffeomorph.symm_apply_apply]


/-- **Discs instead of vector spaces.** The image of a smooth embedding `ι` of a real vector space
`V` of dimension `k` is also the image of a smooth embedding of the open unit disc of `ℝᵏ`, which
sends the centre to `ι 0`. -/
theorem exists_isSmoothEmbedding_unitBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {k : ℕ} (hk : Module.finrank ℝ V = k)
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {ι : V → N}
    (hι : IsSmoothEmbedding 𝓘(ℝ, V) J ∞ ι) :
    ∃ ι' : unitBallOpens (EuclideanSpace ℝ (Fin k)) → N,
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J ∞ ι' ∧ range ι' = range ι ∧
        ι' ⟨0, zero_mem_unitBallOpens _⟩ = ι 0 := by
  -- Identify `ℝᵏ` with `V` linearly, then the disc with `ℝᵏ`.
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hk])
  refine ⟨(ι ∘ e) ∘ unitBallDiffeomorph _, isSmoothEmbedding_comp_diffeomorph _
    (isSmoothEmbedding_comp_continuousLinearEquiv e hι), ?_, ?_⟩
  · exact (e.surjective.comp (unitBallDiffeomorph _).toHomeomorph.surjective).range_comp ι
  · simp

/-- Given an open subset `V` of a finite-dimensional real normed space `E` and `y₀ ∈ V`, there is a
smooth affine diffeomorphism `T : E ≃ₘ^∞ F` onto `F = EuclideanSpace ℝ (Fin (finrank ℝ E))` sending
`y₀` to `0` and pulling back the open unit ball inside `V`. -/
private theorem exists_diffeomorph_unitBallOpens_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : IsOpen V) {y₀ : E} (hy₀ : y₀ ∈ V) :
    ∃ T : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      T y₀ = 0 ∧ ∀ ⦃y : E⦄, T y ∈ unitBallOpens _ → y ∈ V := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let eF : E ≃L[ℝ] F :=
    (ContinuousLinearEquiv.ofFinrankEq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))).symm
  let T₁ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-y₀) one_ne_zero).trans (eF.toContDiffDiffeomorph ∞)
  have h0_tgt : (0 : F) ∈ T₁.symm ⁻¹' V := by
    rw [mem_preimage, T₁.injective (by simp [T₁] : T₁ (T₁.symm 0) = T₁ y₀)]
    exact hy₀
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 (hV.preimage T₁.symm.continuous) 0 h0_tgt
  refine ⟨T₁.trans (Diffeomorph.smulAdd ∞ r⁻¹ 0 (inv_ne_zero hr.ne')), by simp [T₁], fun y hy ↦ ?_⟩
  have hnorm : ‖T₁ y‖ < r := by
    have hTy : ‖r⁻¹ • T₁ y‖ < 1 := by simpa using mem_unitBallOpens.1 hy
    have hrT : r * ‖r⁻¹ • T₁ y‖ < r * 1 := mul_lt_mul_of_pos_left hTy hr
    simpa [norm_smul, abs_of_pos hr, mul_inv_cancel_left₀ hr.ne'] using hrT
  simpa only [mem_preimage, T₁.symm_apply_apply] using hr_sub (mem_ball_zero_iff.2 hnorm)

/-- **Every interior point has a coordinate neighbourhood diffeomorphic to the whole model space.**
Inside any neighbourhood `U` of an interior point `x₀` of a finite-dimensional `C^∞` real manifold,
there exist an open subset `W ⊆ U` containing `x₀` and a smooth diffeomorphism `Ψ : W ≃ₘ^∞ E` onto
the entire model vector space `E` sending `x₀` to `0`. -/
theorem exists_diffeomorph_opens_of_isInteriorPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ (W : Opens M) (hx₀W : x₀ ∈ W) (Ψ : W ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ E),
      (W : Set M) ⊆ U ∧ Ψ ⟨x₀, hx₀W⟩ = 0 := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let eF : F ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E))
  let φ₀ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ :=
    (extChartPartialDiffeomorph I ∞ x₀).restrOpen (interior U) isOpen_interior
  have hx₀_φ₀ : x₀ ∈ φ₀.source := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨(mem_extChartPartialDiffeomorph_source I ∞ x₀).2 hx₀, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨T, hT_x₀, hball_tgt⟩ :=
    exists_diffeomorph_unitBallOpens_subset φ₀.open_target (φ₀.map_source hx₀_φ₀)
  let S : Set M := φ₀.source ∩ φ₀ ⁻¹' (T ⁻¹' ball (0 : F) 1)
  have hS_open : IsOpen S :=
    φ₀.contMDiffOn.continuousOn.isOpen_inter_preimage φ₀.open_source
      (isOpen_ball.preimage T.continuous)
  let φ₁ := φ₀.restrOpen S hS_open
  have hx₀W : x₀ ∈ (⟨φ₁.source, φ₁.open_source⟩ : Opens M) := by
    rw [Opens.mem_mk, PartialDiffeomorph.restrOpen_source]
    exact ⟨hx₀_φ₀, hx₀_φ₀, by simp [hT_x₀]⟩
  have htgt (y : E) : y ∈ (⟨φ₁.target, φ₁.open_target⟩ : Opens E) ↔ T y ∈ unitBallOpens F := by
    rw [Opens.mem_mk, PartialDiffeomorph.restrOpen_target, mem_unitBallOpens]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hmem : T (φ₀ (φ₀.toPartialEquiv.symm y)) ∈ ball (0 : F) 1 := hy.2.2
      rwa [φ₀.right_inv hy.1, mem_ball_zero_iff] at hmem
    · have hy₀ : y ∈ φ₀.target := hball_tgt (mem_unitBallOpens.2 hy)
      exact ⟨hy₀, φ₀.map_target hy₀, by simp [φ₀.right_inv hy₀, hy]⟩
  refine ⟨⟨φ₁.source, φ₁.open_source⟩, hx₀W,
    ((φ₁.toDiffeomorphSourceTarget.trans (T.subtype htgt)).trans
      (unitBallDiffeomorph F)).trans (eF.toContDiffDiffeomorph ∞),
    fun y hy ↦ ?_, ?_⟩
  · rw [Opens.coe_mk, PartialDiffeomorph.restrOpen_source] at hy
    have hy₀ : y ∈ φ₀.source := hy.1
    rw [PartialDiffeomorph.restrOpen_source] at hy₀
    exact interior_subset hy₀.2
  · have h0 : T.subtype htgt (φ₁.toDiffeomorphSourceTarget ⟨x₀, hx₀W⟩) =
        ⟨0, zero_mem_unitBallOpens F⟩ :=
      Subtype.ext (by simp [φ₁, hT_x₀])
    simp [h0]

/-- **Every point of a boundaryless manifold has a coordinate neighbourhood diffeomorphic to the
whole model space.** -/
theorem exists_diffeomorph_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] (x₀ : M) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ (W : Opens M) (hx₀W : x₀ ∈ W) (Ψ : W ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ E),
      (W : Set M) ⊆ U ∧ Ψ ⟨x₀, hx₀W⟩ = 0 :=
  exists_diffeomorph_opens_of_isInteriorPoint BoundarylessManifold.isInteriorPoint hU

end TauCeti
