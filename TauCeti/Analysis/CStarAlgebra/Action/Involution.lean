/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# The twisted involution on compactly supported coefficient functions

For a point-norm continuous action `α` on a possibly nonunital C⋆-algebra, the twisted
involution sends `f` to `s ↦ c(s) • α s (star (f s⁻¹))`, where `c` is Mathlib's modular
character. On arbitrary coefficient functions `G → A` this is `twistedInvolutionFun`; on
compactly supported continuous functions `C_c(G, A)` it preserves continuity and compact support, is
conjugate-linear, squares to the identity, and has support equal to the inverse of the original
support (`twistedInvolution`).

The operation is named rather than installed as a `Star` instance: compactly supported
continuous maps already carry a different, pointwise star operation. These functions and
this involution are the dense coefficient space for crossed-product convolution algebras.
Compatibility with twisted convolution is proved in
`TauCeti.Analysis.CStarAlgebra.Action.Convolution.Algebra`; this file says nothing about the
`L¹` norm.

The convention follows Dana Williams, *Crossed Products of C*-Algebras*, Chapter 2:
Mathlib's `c(s)` is Williams's `Δ(s)⁻¹`.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal Pointwise CompactlySupported

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [NonUnitalCStarAlgebra A]

/-- Pointwise twisted involution `(f*) s = c(s) • α s (star (f s⁻¹))` of an arbitrary coefficient
function `f : G → A`, where `c` is `MeasureTheory.Measure.modularCharacter`. -/
def twistedInvolutionFun (α : CStarAction G A) (f : G → A) (s : G) : A :=
  ((Measure.modularCharacter s : ℝ) : ℂ) • α s (star (f s⁻¹))

/-- Evaluation of `twistedInvolutionFun` at a group element. -/
theorem twistedInvolutionFun_apply (α : CStarAction G A) (f : G → A) (s : G) :
    α.twistedInvolutionFun f s = ((Measure.modularCharacter s : ℝ) : ℂ) • α s (star (f s⁻¹)) :=
  (rfl)

/-- `twistedInvolutionFun` maps `0` to `0`. -/
@[simp]
theorem twistedInvolutionFun_zero (α : CStarAction G A) :
    α.twistedInvolutionFun 0 = 0 := by
  ext s
  simp [twistedInvolutionFun_apply]

/-- `twistedInvolutionFun` is additive. -/
@[simp]
theorem twistedInvolutionFun_add (α : CStarAction G A) (f g : G → A) :
    α.twistedInvolutionFun (f + g) = α.twistedInvolutionFun f + α.twistedInvolutionFun g := by
  ext s
  simp [twistedInvolutionFun_apply, smul_add]

/-- `twistedInvolutionFun` is conjugate-linear over `ℂ`. -/
@[simp]
theorem twistedInvolutionFun_smul (α : CStarAction G A) (c : ℂ) (f : G → A) :
    α.twistedInvolutionFun (c • f) = star c • α.twistedInvolutionFun f := by
  ext s
  simp only [twistedInvolutionFun_apply, Pi.smul_apply, star_smul, map_smul]
  exact smul_comm _ _ _

/-- Applying `twistedInvolutionFun` twice recovers the original function pointwise. -/
@[simp]
theorem twistedInvolutionFun_twistedInvolutionFun (α : CStarAction G A) (f : G → A) :
    α.twistedInvolutionFun (α.twistedInvolutionFun f) = f := by
  ext s
  have hc' : ((Measure.modularCharacter s : ℝ) : ℂ) *
      ((Measure.modularCharacter s⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast TauCeti.modularCharacter_mul_inv s
  simp only [twistedInvolutionFun_apply, inv_inv, star_smul, map_star, star_star, map_smul,
    Complex.star_def, Complex.conj_ofReal, apply_inv_apply, smul_smul, hc', one_smul]

/-- The norm of `twistedInvolutionFun f s` is weighted by the modular character at `s`. -/
@[simp]
theorem norm_twistedInvolutionFun_apply (α : CStarAction G A) (f : G → A) (s : G) :
    ‖α.twistedInvolutionFun f s‖ = (Measure.modularCharacter s : ℝ) * ‖f s⁻¹‖ := by
  simp [twistedInvolutionFun_apply, norm_smul, StarAlgEquiv.norm_map]

/-- The twisted, conjugate-linear involution on compactly supported coefficient functions. -/
def twistedInvolution (α : CStarAction G A) : C_c(G, A) →ₗ⋆[ℂ] C_c(G, A) where
  toFun f :=
    { toFun := α.twistedInvolutionFun f
      continuous_toFun :=
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
          continuous_modularCharacter)).smul
            (α.continuous_apply continuous_id (f.continuous.comp continuous_inv).star)
      hasCompactSupport' :=
        (f.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).mono (by
          intro s hs
          have hz : f s⁻¹ ≠ 0 := by
            intro hz
            exact hs (by simp [twistedInvolutionFun_apply, hz])
          exact hz) }
  map_add' f g := CompactlySupportedContinuousMap.ext fun s =>
    congrFun (α.twistedInvolutionFun_add f g) s
  map_smul' z f := CompactlySupportedContinuousMap.ext fun s =>
    congrFun (α.twistedInvolutionFun_smul z f) s

/-- The pointwise formula, using the inverse of Williams's modular function. -/
@[simp]
theorem twistedInvolution_apply (α : CStarAction G A) (f : C_c(G, A)) (s : G) :
    α.twistedInvolution f s = ((Measure.modularCharacter s : ℝ) : ℂ) •
      α s (star (f s⁻¹)) :=
  (rfl)

/-- On compactly supported continuous functions, `twistedInvolutionFun` agrees with
`twistedInvolution`. -/
@[simp]
theorem twistedInvolutionFun_coe (α : CStarAction G A) (f : C_c(G, A)) :
    α.twistedInvolutionFun f = α.twistedInvolution f :=
  (rfl)

/-- Applying the twisted involution twice recovers the original coefficient function. -/
@[simp]
theorem twistedInvolution_twistedInvolution (α : CStarAction G A) (f : C_c(G, A)) :
    α.twistedInvolution (α.twistedInvolution f) = f :=
  CompactlySupportedContinuousMap.ext (congrFun (α.twistedInvolutionFun_twistedInvolutionFun f))

/-- The norm of an involuted coefficient includes precisely the modular weight. -/
@[simp↓]
theorem norm_twistedInvolution_apply (α : CStarAction G A) (f : C_c(G, A)) (s : G) :
    ‖α.twistedInvolution f s‖ = (Measure.modularCharacter s : ℝ) * ‖f s⁻¹‖ :=
  α.norm_twistedInvolutionFun_apply f s

/-- Involution vanishes at `s` exactly when the original function vanishes at `s⁻¹`. -/
@[simp↓]
theorem twistedInvolution_apply_eq_zero_iff (α : CStarAction G A) (f : C_c(G, A)) (s : G) :
    α.twistedInvolution f s = 0 ↔ f s⁻¹ = 0 := by
  rw [← norm_eq_zero, norm_twistedInvolution_apply]
  have hc : (Measure.modularCharacter s : ℝ) ≠ 0 := by
    rw [modularCharacter_apply]
    exact NNReal.coe_ne_zero.mpr (Measure.modularCharacterFun_pos s).ne'
  simp [hc]

/-- The support of the twisted involution is the inverse support. -/
@[simp]
theorem support_twistedInvolution (α : CStarAction G A) (f : C_c(G, A)) :
    Function.support (α.twistedInvolution f) = (Function.support f)⁻¹ := by
  ext s
  exact not_congr (α.twistedInvolution_apply_eq_zero_iff f s)

/-- The topological support of the twisted involution is the inverse topological support. -/
@[simp]
theorem tsupport_twistedInvolution (α : CStarAction G A) (f : C_c(G, A)) :
    tsupport (α.twistedInvolution f) = (tsupport f)⁻¹ := by
  simp only [tsupport, support_twistedInvolution, ← inv_closure]

end TauCeti.CStarAction
