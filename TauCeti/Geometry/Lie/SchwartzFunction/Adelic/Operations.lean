/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Operations
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Operations on adelic Schwartz functions

Let `G` be a real Lie group with a height `H` and `Gf` a topological group. This file proves that
the following operations preserve the adelic Schwartz functions on `G × Gf` and are continuous on
`TauCeti.AdelicSchwartzFunction I H Gf`:

* the change of the height, so that the space depends on `H` only up to polynomial equivalence;
* left and right differentiation `L_X`, `R_X` in the archimedean variable;
* left translation `Φ ↦ Φ (y⁻¹ ·)` and right translation `Φ ↦ Φ (· y)` by an element `y` of
  `G × Gf`;
* complex conjugation, inversion `Φ ↦ Φ (·⁻¹)` and the involution `Φ^* p = conj (Φ p⁻¹)`.

Each of them applies an operation of `TauCeti.LieSchwartzFunction` to the slices and changes the
finite variable by a homeomorphism. The change of the height, the derivatives and the conjugation
preserve the stage of every support `C` and level `J`. Right translation by `y` maps it into the
stage of the support `C y⁻¹` and the level `J ∩ y J y⁻¹`, left translation into that of `y C` and
`J ∩ y J y⁻¹`, and inversion and the involution into that of `C⁻¹` and `J`, where `y` stands for the
finite component.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.changeHeight`, `TauCeti.AdelicSchwartzFunction.congrHeight`.
* `TauCeti.AdelicSchwartzFunction.leftDeriv`, `TauCeti.AdelicSchwartzFunction.rightDeriv`.
* `TauCeti.AdelicSchwartzFunction.leftTranslate`, `TauCeti.AdelicSchwartzFunction.rightTranslate`.
* `TauCeti.AdelicSchwartzFunction.conj`, `TauCeti.AdelicSchwartzFunction.inversion`,
  `TauCeti.AdelicSchwartzFunction.involution`.

## Main results

* `TauCeti.adelicSchwartzStage.comp_mul_right_mem`, `TauCeti.adelicSchwartzStage.comp_mul_left_mem`,
  `TauCeti.adelicSchwartzStage.comp_inv_mem`: the effect of translations and inversion of the finite
  variable on supports and levels.
* `TauCeti.AdelicSchwartzFunction.rightDeriv_rightTranslate`,
  `TauCeti.AdelicSchwartzFunction.leftDeriv_leftTranslate`: translations transform the derivatives
  through the adjoint representation of `G`.
* `TauCeti.AdelicSchwartzFunction.leftDeriv_involution`,
  `TauCeti.AdelicSchwartzFunction.rightDeriv_involution`: the involution exchanges left and right
  differentiation up to sign.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan-Gross-Prasad conjecture for
  unitary groups: the endoscopic case*, §2.5.2, p. 17.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold Pointwise

namespace TauCeti

open Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H H' : GroupHeight G} {Gf : Type*} [Group Gf]

/-! ### Supports and levels -/

namespace adelicSchwartzStage

variable {C : Set Gf} {J : Subgroup Gf} {φ : Gf → LieSchwartzFunction I H}

/-- A map between spaces of Schwartz functions that preserves zero, applied to all slices, preserves
supports and levels. -/
theorem comp_mem (hφ : φ ∈ adelicSchwartzStage I H C J)
    {T : LieSchwartzFunction I H → LieSchwartzFunction I H'} (hT : T 0 = 0) :
    T ∘ φ ∈ adelicSchwartzStage I H' C J := by
  rw [mem_adelicSchwartzStage] at hφ ⊢
  exact ⟨fun h hh ↦ by rw [comp_apply, hφ.1 h hh, hT], fun u hu h ↦ by
    simp only [comp_apply, (hφ.2 u hu h).1, (hφ.2 u hu h).2, and_self]⟩

/-- Right translation of the finite variable by `y` maps the stage of the support `C` and the level
`J` into that of `C y⁻¹` and `J ∩ y J y⁻¹`. -/
theorem comp_mul_right_mem (hφ : φ ∈ adelicSchwartzStage I H C J) (y : Gf) :
    (fun h ↦ φ (h * y)) ∈ adelicSchwartzStage I H ((· * y⁻¹) '' C) (J ⊓ MulAut.conj y • J) := by
  rw [mem_adelicSchwartzStage] at hφ ⊢
  refine ⟨fun h hh ↦ hφ.1 _ fun hmem ↦ hh ⟨_, hmem, by simp⟩, fun u hu h ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc, (hφ.2 u hu.1 _).1]
  · have hu' : y⁻¹ * u * y ∈ J := (mem_conj_smul y J u).1 hu.2
    simpa [mul_assoc] using (hφ.2 _ hu' (h * y)).2

/-- Left translation of the finite variable by `y` maps the stage of the support `C` and the level
`J` into that of `y C` and `J ∩ y J y⁻¹`. -/
theorem comp_mul_left_mem (hφ : φ ∈ adelicSchwartzStage I H C J) (y : Gf) :
    (fun h ↦ φ (y⁻¹ * h)) ∈ adelicSchwartzStage I H ((y * ·) '' C) (J ⊓ MulAut.conj y • J) := by
  rw [mem_adelicSchwartzStage] at hφ ⊢
  refine ⟨fun h hh ↦ hφ.1 _ fun hmem ↦ hh ⟨_, hmem, by simp⟩, fun u hu h ↦ ⟨?_, ?_⟩⟩
  · have hu' : y⁻¹ * u * y ∈ J := (mem_conj_smul y J u).1 hu.2
    simpa [mul_assoc] using (hφ.2 _ hu' (y⁻¹ * h)).1
  · rw [← mul_assoc, (hφ.2 u hu.1 _).2]

/-- Inversion of the finite variable maps the stage of the support `C` and the level `J` into that
of `C⁻¹` and `J`. -/
theorem comp_inv_mem (hφ : φ ∈ adelicSchwartzStage I H C J) :
    (fun h ↦ φ h⁻¹) ∈ adelicSchwartzStage I H C⁻¹ J := by
  rw [mem_adelicSchwartzStage] at hφ ⊢
  exact ⟨fun h hh ↦ hφ.1 _ hh, fun u hu h ↦ by
    simp only [mul_inv_rev, (hφ.2 _ (inv_mem hu) h⁻¹).1, (hφ.2 _ (inv_mem hu) h⁻¹).2, and_self]⟩

end adelicSchwartzStage

namespace AdelicSchwartzFunction

variable [TopologicalSpace Gf]

section MapSlices

variable {σ : ℂ →+* ℂ}

/-- The map `φ ↦ T ∘ φ ∘ θ` between the products of copies of the spaces of Schwartz functions. -/
private def compSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    (θ : Gf → Gf) :
    (Gf → LieSchwartzFunction I H) →SL[σ] Gf → LieSchwartzFunction I H' where
  toFun φ h := T (φ (θ h))
  map_add' φ ψ := funext fun h ↦ by simp
  map_smul' c φ := funext fun h ↦ by simp
  cont := continuous_pi fun h ↦ T.continuous.comp (continuous_apply (θ h))

omit [Group Gf] [TopologicalSpace Gf] in
private theorem compSlices_apply (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    (θ : Gf → Gf) (φ : Gf → LieSchwartzFunction I H) :
    compSlices T θ φ = T ∘ fun h ↦ φ (θ h) :=
  rfl

/-- The operation on adelic Schwartz functions given by a continuous semilinear map `T` on the
slices and a homeomorphism `θ` of the finite variable: `Φ ↦ ((g, h) ↦ T (Φ (·, θ h)) g)`. The
homeomorphism has to map functions of every level to functions of some level. -/
private def mapSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H') (θ : Gf ≃ₜ Gf)
    (hθ : ∀ (C : Compacts Gf) (J : OpenSubgroup Gf), ∃ (C' : Compacts Gf) (J' : OpenSubgroup Gf),
      ∀ φ ∈ adelicSchwartzStage I H (C : Set Gf) (J : Subgroup Gf),
        φ ∘ θ ∈ adelicSchwartzStage I H (C' : Set Gf) (J' : Subgroup Gf)) :
    AdelicSchwartzFunction I H Gf →SL[σ] AdelicSchwartzFunction I H' Gf :=
  mkCLM (compSlices T θ) fun C J ↦
    let ⟨C', J', h⟩ := hθ C J
    ⟨C', J', fun φ hφ ↦ adelicSchwartzStage.comp_mem (h φ hφ) (map_zero T)⟩

private theorem slices_mapSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    (θ : Gf ≃ₜ Gf) (hθ) (Φ : AdelicSchwartzFunction I H Gf) :
    slices I H' Gf (mapSlices T θ hθ Φ) = T ∘ fun h ↦ slices I H Gf Φ (θ h) := by
  rw [mapSlices, slices_mkCLM, compSlices_apply]

private theorem slice_mapSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    (θ : Gf ≃ₜ Gf) (hθ) (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H' h (mapSlices T θ hθ Φ) = T (slice I H (θ h) Φ) := by
  rw [slice_eq_slices, slices_mapSlices, comp_apply, slice_eq_slices]

/-- A continuous semilinear map between spaces of Schwartz functions, applied to all slices of an
adelic Schwartz function: `Φ ↦ ((g, h) ↦ T (Φ (·, h)) g)`. -/
def onSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H') :
    AdelicSchwartzFunction I H Gf →SL[σ] AdelicSchwartzFunction I H' Gf :=
  mapSlices T (.refl Gf) fun C J ↦ ⟨C, J, fun _ hφ ↦ hφ⟩

@[simp]
theorem slice_onSlices (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H') (h : Gf)
    (Φ : AdelicSchwartzFunction I H Gf) : slice I H' h (onSlices T Φ) = T (slice I H h Φ) :=
  slice_mapSlices T (.refl Gf) _ h Φ

@[simp]
theorem onSlices_apply (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    onSlices T Φ p = T (slice I H p.2 Φ) p.1 := by
  rw [← slice_apply, slice_onSlices]

/-- Operations on the slices preserve every support and level. -/
theorem slices_onSlices_mem (T : LieSchwartzFunction I H →SL[σ] LieSchwartzFunction I H')
    {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf} {J : Subgroup Gf}
    (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) :
    slices I H' Gf (onSlices T Φ) ∈ adelicSchwartzStage I H' C J := by
  rw [onSlices, slices_mapSlices]
  exact adelicSchwartzStage.comp_mem hΦ (map_zero _)

end MapSlices

/-! ### Independence of the height -/

/-- If the height `H'` is polynomially dominated by `H`, then an adelic Schwartz function relative
to `H` is one relative to `H'`, and this inclusion is continuous. -/
def changeHeight (h : HasModerateGrowth ⇑H ⇑H') :
    AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H' Gf :=
  onSlices (LieSchwartzFunction.changeHeight h)

@[simp]
theorem slice_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (y : Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H' y (changeHeight h Φ) = LieSchwartzFunction.changeHeight h (slice I H y Φ) :=
  slice_onSlices _ y Φ

@[simp]
theorem changeHeight_apply (h : HasModerateGrowth ⇑H ⇑H') (Φ : AdelicSchwartzFunction I H Gf)
    (p : G × Gf) : changeHeight h Φ p = Φ p := by
  rw [← slice_apply, slice_changeHeight, LieSchwartzFunction.changeHeight_apply, slice_apply]

/-- **The space of adelic Schwartz functions depends on the height only up to polynomial
equivalence**, as a topological vector space. -/
def congrHeight (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H) :
    AdelicSchwartzFunction I H Gf ≃L[ℂ] AdelicSchwartzFunction I H' Gf :=
  .ofContinuousLinearMap (changeHeight h) (changeHeight h')
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)
    (ContinuousLinearMap.ext fun _ ↦ ext fun _ ↦ by simp)

@[simp]
theorem congrHeight_apply (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H)
    (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) : congrHeight h h' Φ p = Φ p := by
  rw [congrHeight, ContinuousLinearEquiv.coe_ofContinuousLinearMap, changeHeight_apply]

@[simp]
theorem congrHeight_symm (h : HasModerateGrowth ⇑H ⇑H') (h' : HasModerateGrowth ⇑H' ⇑H) :
    (congrHeight (I := I) (Gf := Gf) h h').symm = congrHeight h' h := by
  rw [congrHeight, ContinuousLinearEquiv.symm_ofContinuousLinearMap, congrHeight]

/-! ### Differentiation -/

/-- **Right differentiation** `R_X Φ (g, h) = d/dt|₀ Φ (g exp(tX), h)` in the archimedean variable,
a continuous linear map. -/
def rightDeriv (X : GroupLieAlgebra I G) :
    AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H Gf :=
  onSlices (LieSchwartzFunction.rightDeriv X)

@[simp]
theorem slice_rightDeriv (X : GroupLieAlgebra I G) (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (rightDeriv X Φ) = LieSchwartzFunction.rightDeriv X (slice I H h Φ) :=
  slice_onSlices _ h Φ

@[simp]
theorem rightDeriv_apply (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf)
    (p : G × Gf) :
    rightDeriv X Φ p = frameDeriv I mulInvariantVectorField X (fun g ↦ Φ (g, p.2)) p.1 := by
  rw [← slice_apply, slice_rightDeriv, LieSchwartzFunction.coe_rightDeriv, coe_slice]

/-- Right differentiation is additive in the Lie algebra element. -/
theorem rightDeriv_add (X Y : GroupLieAlgebra I G) :
    rightDeriv (X + Y) = rightDeriv (H := H) (Gf := Gf) X + rightDeriv Y :=
  ContinuousLinearMap.ext fun Φ ↦ ext_slice fun h ↦ by
    simp [LieSchwartzFunction.rightDeriv_add]

/-- Right differentiation is real homogeneous in the Lie algebra element. -/
theorem rightDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    rightDeriv (c • X) = (c : ℂ) • rightDeriv (H := H) (Gf := Gf) X :=
  ContinuousLinearMap.ext fun Φ ↦ ext_slice fun h ↦ by
    simp only [slice_rightDeriv, LieSchwartzFunction.rightDeriv_smul, smul_apply, map_smul]

theorem rightDeriv_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (X : GroupLieAlgebra I G)
    (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (changeHeight h Φ) = changeHeight h (rightDeriv X Φ) :=
  ext_slice fun y ↦ by simp only [slice_rightDeriv, slice_changeHeight,
    LieSchwartzFunction.rightDeriv_changeHeight]

section LeftDeriv

variable [CompleteSpace E]

/-- **Left differentiation** `L_X Φ (g, h) = d/dt|₀ Φ (exp(tX) g, h)` in the archimedean variable, a
continuous linear map. -/
def leftDeriv (X : GroupLieAlgebra I G) :
    AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H Gf :=
  onSlices (LieSchwartzFunction.leftDeriv X)

@[simp]
theorem slice_leftDeriv (X : GroupLieAlgebra I G) (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (leftDeriv X Φ) = LieSchwartzFunction.leftDeriv X (slice I H h Φ) :=
  slice_onSlices _ h Φ

@[simp]
theorem leftDeriv_apply (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf)
    (p : G × Gf) :
    leftDeriv X Φ p = frameDeriv I mulRightInvariantVectorField X (fun g ↦ Φ (g, p.2)) p.1 := by
  rw [← slice_apply, slice_leftDeriv, LieSchwartzFunction.coe_leftDeriv, coe_slice]

/-- Left and right differentiation commute. -/
theorem leftDeriv_rightDeriv (X Y : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (rightDeriv Y Φ) = rightDeriv Y (leftDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [slice_leftDeriv, slice_rightDeriv,
    LieSchwartzFunction.leftDeriv_rightDeriv]

/-- Left differentiation is additive in the Lie algebra element. -/
theorem leftDeriv_add (X Y : GroupLieAlgebra I G) :
    leftDeriv (X + Y) = leftDeriv (H := H) (Gf := Gf) X + leftDeriv Y :=
  ContinuousLinearMap.ext fun Φ ↦ ext_slice fun h ↦ by
    simp [LieSchwartzFunction.leftDeriv_add]

/-- Left differentiation is real homogeneous in the Lie algebra element. -/
theorem leftDeriv_smul (c : ℝ) (X : GroupLieAlgebra I G) :
    leftDeriv (c • X) = (c : ℂ) • leftDeriv (H := H) (Gf := Gf) X :=
  ContinuousLinearMap.ext fun Φ ↦ ext_slice fun h ↦ by
    simp only [slice_leftDeriv, LieSchwartzFunction.leftDeriv_smul, smul_apply, map_smul]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Right differentiation respects brackets: `R_⁅X, Y⁆ Φ = R_X (R_Y Φ) - R_Y (R_X Φ)`. -/
theorem rightDeriv_lie (X Y : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv ⁅X, Y⁆ Φ = rightDeriv X (rightDeriv Y Φ) - rightDeriv Y (rightDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [map_sub, slice_rightDeriv, LieSchwartzFunction.rightDeriv_lie]

/-- Left differentiation reverses brackets: `L_⁅X, Y⁆ Φ = L_Y (L_X Φ) - L_X (L_Y Φ)`. -/
theorem leftDeriv_lie (X Y : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv ⁅X, Y⁆ Φ = leftDeriv Y (leftDeriv X Φ) - leftDeriv X (leftDeriv Y Φ) :=
  ext_slice fun h ↦ by simp only [map_sub, slice_leftDeriv, LieSchwartzFunction.leftDeriv_lie]

theorem leftDeriv_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (X : GroupLieAlgebra I G)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (changeHeight h Φ) = changeHeight h (leftDeriv X Φ) :=
  ext_slice fun y ↦ by simp only [slice_leftDeriv, slice_changeHeight,
    LieSchwartzFunction.leftDeriv_changeHeight]

end LeftDeriv

/-! ### Conjugation -/

/-- **Complex conjugation** of adelic Schwartz functions, a continuous conjugate-linear map. -/
def conj : AdelicSchwartzFunction I H Gf →L⋆[ℂ] AdelicSchwartzFunction I H Gf :=
  onSlices LieSchwartzFunction.conj

@[simp]
theorem slice_conj (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (conj Φ) = LieSchwartzFunction.conj (slice I H h Φ) :=
  slice_onSlices _ h Φ

@[simp]
theorem conj_apply (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    conj Φ p = starRingEnd ℂ (Φ p) := by
  rw [← slice_apply, slice_conj, LieSchwartzFunction.conj_apply, slice_apply]

@[simp]
theorem conj_conj (Φ : AdelicSchwartzFunction I H Gf) : conj (conj Φ) = Φ :=
  ext fun p ↦ by simp

theorem conj_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (Φ : AdelicSchwartzFunction I H Gf) :
    conj (changeHeight h Φ) = changeHeight h (conj Φ) :=
  ext fun p ↦ by simp

/-- Right differentiation commutes with complex conjugation. -/
theorem rightDeriv_conj (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (conj Φ) = conj (rightDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [slice_rightDeriv, slice_conj, LieSchwartzFunction.rightDeriv_conj]

/-- Left differentiation commutes with complex conjugation. -/
theorem leftDeriv_conj [CompleteSpace E] (X : GroupLieAlgebra I G)
    (Φ : AdelicSchwartzFunction I H Gf) : leftDeriv X (conj Φ) = conj (leftDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [slice_leftDeriv, slice_conj, LieSchwartzFunction.leftDeriv_conj]

/-! ### Translation -/

variable [IsTopologicalGroup Gf]

/-- The level `J ∩ y J y⁻¹` of a translate by `y`, as an open subgroup. -/
private def translateLevel (J : OpenSubgroup Gf) (y : Gf) : OpenSubgroup Gf :=
  J ⊓ ⟨MulAut.conj y • (J : Subgroup Gf), J.isOpen.smul (ConjAct.toConjAct y)⟩

/-- **Right translation** `Φ ↦ Φ (· y)` by an element `y` of `G × Gf`, a continuous linear map. -/
def rightTranslate (y : G × Gf) :
    AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H Gf :=
  mapSlices (LieSchwartzFunction.rightTranslate y.1) (.mulRight y.2) fun C J ↦
    ⟨C.map (· * y.2⁻¹) (by fun_prop), translateLevel J y.2, fun _ hφ ↦
      adelicSchwartzStage.comp_mul_right_mem hφ y.2⟩

@[simp]
theorem slice_rightTranslate (y : G × Gf) (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (rightTranslate y Φ) =
      LieSchwartzFunction.rightTranslate y.1 (slice I H (h * y.2) Φ) :=
  slice_mapSlices _ (.mulRight y.2) _ h Φ

@[simp]
theorem rightTranslate_apply (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    rightTranslate y Φ p = Φ (p * y) := by
  rw [← slice_apply, slice_rightTranslate, LieSchwartzFunction.rightTranslate_apply, slice_apply,
    Prod.mul_def]

/-- Right translation by `y` maps the support `C` to `C y⁻¹` and the level `J` to `J ∩ y J y⁻¹`. -/
theorem slices_rightTranslate_mem {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf}
    {J : Subgroup Gf} (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) (y : G × Gf) :
    slices I H Gf (rightTranslate y Φ) ∈
      adelicSchwartzStage I H ((· * y.2⁻¹) '' C) (J ⊓ MulAut.conj y.2 • J) := by
  rw [rightTranslate, slices_mapSlices]
  exact adelicSchwartzStage.comp_mem (adelicSchwartzStage.comp_mul_right_mem hΦ y.2) (map_zero _)

@[simp]
theorem rightTranslate_one (Φ : AdelicSchwartzFunction I H Gf) : rightTranslate 1 Φ = Φ :=
  ext fun p ↦ by simp

theorem rightTranslate_mul (x y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    rightTranslate (x * y) Φ = rightTranslate x (rightTranslate y Φ) :=
  ext fun p ↦ by simp [mul_assoc]

/-- **Left translation** `Φ ↦ Φ (y⁻¹ ·)` by an element `y` of `G × Gf`, a continuous linear map. -/
def leftTranslate (y : G × Gf) :
    AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H Gf :=
  mapSlices (LieSchwartzFunction.leftTranslate y.1) (.mulLeft y.2⁻¹) fun C J ↦
    ⟨C.map (y.2 * ·) (by fun_prop), translateLevel J y.2, fun _ hφ ↦
      adelicSchwartzStage.comp_mul_left_mem hφ y.2⟩

@[simp]
theorem slice_leftTranslate (y : G × Gf) (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (leftTranslate y Φ) =
      LieSchwartzFunction.leftTranslate y.1 (slice I H (y.2⁻¹ * h) Φ) :=
  slice_mapSlices _ (.mulLeft y.2⁻¹) _ h Φ

@[simp]
theorem leftTranslate_apply (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    leftTranslate y Φ p = Φ (y⁻¹ * p) := by
  rw [← slice_apply, slice_leftTranslate, LieSchwartzFunction.leftTranslate_apply, slice_apply,
    Prod.mul_def, Prod.fst_inv, Prod.snd_inv]

/-- Left translation by `y` maps the support `C` to `y C` and the level `J` to `J ∩ y J y⁻¹`. -/
theorem slices_leftTranslate_mem {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf}
    {J : Subgroup Gf} (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) (y : G × Gf) :
    slices I H Gf (leftTranslate y Φ) ∈
      adelicSchwartzStage I H ((y.2 * ·) '' C) (J ⊓ MulAut.conj y.2 • J) := by
  rw [leftTranslate, slices_mapSlices]
  exact adelicSchwartzStage.comp_mem (adelicSchwartzStage.comp_mul_left_mem hΦ y.2) (map_zero _)

@[simp]
theorem leftTranslate_one (Φ : AdelicSchwartzFunction I H Gf) : leftTranslate 1 Φ = Φ :=
  ext fun p ↦ by simp

theorem leftTranslate_mul (x y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    leftTranslate (x * y) Φ = leftTranslate x (leftTranslate y Φ) :=
  ext fun p ↦ by simp [mul_assoc]

theorem leftTranslate_rightTranslate (x y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    leftTranslate x (rightTranslate y Φ) = rightTranslate y (leftTranslate x Φ) :=
  ext fun p ↦ by simp [mul_assoc]

theorem leftTranslate_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftTranslate y (changeHeight h Φ) = changeHeight h (leftTranslate y Φ) :=
  ext fun p ↦ by simp

theorem rightTranslate_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    rightTranslate y (changeHeight h Φ) = changeHeight h (rightTranslate y Φ) :=
  ext fun p ↦ by simp

theorem conj_leftTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    conj (leftTranslate y Φ) = leftTranslate y (conj Φ) :=
  ext fun p ↦ by simp

theorem conj_rightTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    conj (rightTranslate y Φ) = rightTranslate y (conj Φ) :=
  ext fun p ↦ by simp

/-- Right differentiation commutes with left translation. -/
theorem rightDeriv_leftTranslate (X : GroupLieAlgebra I G) (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (leftTranslate y Φ) = leftTranslate y (rightDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [slice_rightDeriv, slice_leftTranslate,
    LieSchwartzFunction.rightDeriv_leftTranslate]

/-- **Right differentiation of a right translate**: `R_X (Φ (· y)) = (R_{Ad(y₁⁻¹) X} Φ) (· y)`,
where `y₁` is the archimedean component of `y`. -/
theorem rightDeriv_rightTranslate (X : GroupLieAlgebra I G) (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (rightTranslate y Φ) =
      rightTranslate y (rightDeriv (adjointContinuousLinearMap (I := I) y.1⁻¹ X) Φ) :=
  ext_slice fun h ↦ by simp only [slice_rightDeriv, slice_rightTranslate,
    LieSchwartzFunction.rightDeriv_rightTranslate]

section LeftDerivTranslate

variable [CompleteSpace E]

/-- **Left differentiation of a left translate**: `L_X (Φ (y⁻¹ ·)) = (L_{Ad(y₁⁻¹) X} Φ) (y⁻¹ ·)`,
where `y₁` is the archimedean component of `y`. -/
theorem leftDeriv_leftTranslate (X : GroupLieAlgebra I G) (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (leftTranslate y Φ) =
      leftTranslate y (leftDeriv (adjointContinuousLinearMap (I := I) y.1⁻¹ X) Φ) :=
  ext_slice fun h ↦ by simp only [slice_leftDeriv, slice_leftTranslate,
    LieSchwartzFunction.leftDeriv_leftTranslate]

/-- Left differentiation commutes with right translation. -/
theorem leftDeriv_rightTranslate (X : GroupLieAlgebra I G) (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (rightTranslate y Φ) = rightTranslate y (leftDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [slice_leftDeriv, slice_rightTranslate,
    LieSchwartzFunction.leftDeriv_rightTranslate]

end LeftDerivTranslate

/-! ### Inversion and the involution -/

variable [CompleteSpace E]

/-- **Inversion** `Φ ↦ Φ (·⁻¹)` of adelic Schwartz functions, a continuous linear map. -/
def inversion : AdelicSchwartzFunction I H Gf →L[ℂ] AdelicSchwartzFunction I H Gf :=
  mapSlices LieSchwartzFunction.inversion (.inv Gf) fun C J ↦
    ⟨C.map (·⁻¹) continuous_inv, J, fun _ hφ ↦ by
      rw [Compacts.coe_map, image_inv_eq_inv]
      exact adelicSchwartzStage.comp_inv_mem hφ⟩

@[simp]
theorem slice_inversion (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (inversion Φ) = LieSchwartzFunction.inversion (slice I H h⁻¹ Φ) :=
  slice_mapSlices _ (.inv Gf) _ h Φ

@[simp]
theorem inversion_apply (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    inversion Φ p = Φ p⁻¹ := by
  rw [← slice_apply, slice_inversion, LieSchwartzFunction.inversion_apply, slice_apply,
    ← Prod.inv_mk]

/-- **Inversion maps the stage of the support `C` to that of `C⁻¹`**, with the same level. -/
theorem slices_inversion_mem {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf} {J : Subgroup Gf}
    (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) :
    slices I H Gf (inversion Φ) ∈ adelicSchwartzStage I H C⁻¹ J := by
  rw [inversion, slices_mapSlices]
  exact adelicSchwartzStage.comp_mem (adelicSchwartzStage.comp_inv_mem hΦ) (map_zero _)

@[simp]
theorem inversion_inversion (Φ : AdelicSchwartzFunction I H Gf) : inversion (inversion Φ) = Φ :=
  ext fun p ↦ by simp

theorem inversion_leftTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    inversion (leftTranslate y Φ) = rightTranslate y (inversion Φ) :=
  ext fun p ↦ by simp

theorem inversion_rightTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    inversion (rightTranslate y Φ) = leftTranslate y (inversion Φ) :=
  ext fun p ↦ by simp

theorem conj_inversion (Φ : AdelicSchwartzFunction I H Gf) :
    conj (inversion Φ) = inversion (conj Φ) :=
  ext fun p ↦ by simp

theorem inversion_changeHeight (h : HasModerateGrowth ⇑H ⇑H') (Φ : AdelicSchwartzFunction I H Gf) :
    inversion (changeHeight h Φ) = changeHeight h (inversion Φ) :=
  ext fun p ↦ by simp

/-- **Inversion exchanges left and right differentiation**: `L_X (Φ (·⁻¹)) = -(R_X Φ) (·⁻¹)`. -/
theorem leftDeriv_inversion (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (inversion Φ) = -inversion (rightDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [map_neg, slice_leftDeriv, slice_inversion, slice_rightDeriv,
    LieSchwartzFunction.leftDeriv_inversion]

/-- **Inversion exchanges right and left differentiation**: `R_X (Φ (·⁻¹)) = -(L_X Φ) (·⁻¹)`. -/
theorem rightDeriv_inversion (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (inversion Φ) = -inversion (leftDeriv X Φ) :=
  ext_slice fun h ↦ by simp only [map_neg, slice_leftDeriv, slice_inversion, slice_rightDeriv,
    LieSchwartzFunction.rightDeriv_inversion]

/-- **The involution** `Φ^* p = conj (Φ p⁻¹)` of adelic Schwartz functions, a continuous
conjugate-linear map. -/
def involution : AdelicSchwartzFunction I H Gf →L⋆[ℂ] AdelicSchwartzFunction I H Gf :=
  conj.comp inversion

theorem involution_eq_conj_inversion (Φ : AdelicSchwartzFunction I H Gf) :
    involution Φ = conj (inversion Φ) :=
  (rfl)

@[simp]
theorem slice_involution (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    slice I H h (involution Φ) = LieSchwartzFunction.involution (slice I H h⁻¹ Φ) := by
  rw [involution_eq_conj_inversion, slice_conj, slice_inversion,
    LieSchwartzFunction.involution_eq_conj_inversion]

@[simp]
theorem involution_apply (Φ : AdelicSchwartzFunction I H Gf) (p : G × Gf) :
    involution Φ p = starRingEnd ℂ (Φ p⁻¹) := by
  rw [involution_eq_conj_inversion, conj_apply, inversion_apply]

/-- The involution maps the stage of the support `C` to that of `C⁻¹`, with the same level. -/
theorem slices_involution_mem {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf} {J : Subgroup Gf}
    (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) :
    slices I H Gf (involution Φ) ∈ adelicSchwartzStage I H C⁻¹ J :=
  -- The involution is `conj` after `inversion`, and `conj` acts on the slices.
  slices_onSlices_mem LieSchwartzFunction.conj (slices_inversion_mem hΦ)

@[simp]
theorem involution_involution (Φ : AdelicSchwartzFunction I H Gf) :
    involution (involution Φ) = Φ :=
  ext fun p ↦ by simp

theorem involution_leftTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    involution (leftTranslate y Φ) = rightTranslate y (involution Φ) :=
  ext fun p ↦ by simp

theorem involution_rightTranslate (y : G × Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    involution (rightTranslate y Φ) = leftTranslate y (involution Φ) :=
  ext fun p ↦ by simp

theorem involution_changeHeight (h : HasModerateGrowth ⇑H ⇑H')
    (Φ : AdelicSchwartzFunction I H Gf) :
    involution (changeHeight h Φ) = changeHeight h (involution Φ) :=
  ext fun p ↦ by simp

/-- **The involution exchanges left and right differentiation**: `L_X (Φ^*) = -(R_X Φ)^*`. -/
theorem leftDeriv_involution (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    leftDeriv X (involution Φ) = -involution (rightDeriv X Φ) := by
  rw [involution_eq_conj_inversion, involution_eq_conj_inversion, leftDeriv_conj,
    leftDeriv_inversion, map_neg]

/-- **The involution exchanges right and left differentiation**: `R_X (Φ^*) = -(L_X Φ)^*`. -/
theorem rightDeriv_involution (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    rightDeriv X (involution Φ) = -involution (leftDeriv X Φ) := by
  rw [involution_eq_conj_inversion, involution_eq_conj_inversion, rightDeriv_conj,
    rightDeriv_inversion, map_neg]

end AdelicSchwartzFunction

end TauCeti
