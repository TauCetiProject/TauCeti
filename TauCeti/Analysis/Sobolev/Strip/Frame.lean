/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.Analysis.Sobolev.JetOperator
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.Strip.MovingBoundary
import TauCeti.MeasureTheory.Function.Holder

/-!
# Changes of frame acting on jets and on Sobolev spaces of sections

Let `Φ : ℝ × ℝ → L(V, W)` be a differentiable family of linear maps, a *frame* in which sections
of the trivial bundle with fibre `V` over a domain of the plane are read as sections with fibre
`W`. By the product rule the jet of `w ↦ Φ w (ξ w)` is
`(Φ ξ, Φ ∂s ξ + (∂s Φ) ξ, Φ ∂t ξ + (∂t Φ) ξ)`, a pointwise linear function of the jet
`(ξ, ∂s ξ, ∂t ξ)` of `ξ`. This file names that coefficient field,
`TauCeti.StripSobolev.frameJetCoeff Φ` (`TauCeti.StripSobolev.jet_frame_eq_frameJetCoeff`), and
proves the properties that let it act on Sobolev spaces of jets:

* composing two changes of frame is the change of frame by the pointwise composite
  (`TauCeti.StripSobolev.frameJetCoeff_comp_frameJetCoeff`), and the constant identity frame acts
  as the identity (`TauCeti.StripSobolev.frameJetCoeff_const_id`);
* the coefficient field is bounded by `‖Φ‖ + ‖dΦ‖`
  (`TauCeti.StripSobolev.norm_frameJetCoeff_le`), so it is essentially bounded on the strip when `Φ`
  is `C¹` with `Φ` and `dΦ` bounded (`TauCeti.StripSobolev.memLp_frameJetCoeff`);
* first-order operators `∂s + A ∂t + C` (`TauCeti.firstOrderJetCoeff`) are carried to operators of
  the same form: if `Ψ z` is a left inverse of `Φ z`, then reading `∂s + A ∂t + C` in the frame
  gives `∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)`
  (`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff`), with an essentially
  bounded coefficient field when `∂s + A ∂t + C` has one, `Φ` is `C¹` with `Φ` and `dΦ` bounded
  and `Ψ` is essentially bounded (`TauCeti.StripSobolev.memLp_firstOrderJetCoeff_frame`). For
  `A = J` the new zeroth-order coefficient is the one that `TauCeti.frameCoeff` records for
  Cauchy–Riemann operators on domains of `ℂ`;
* the zeroth-order coefficients of two such operators read in the same frame differ by at most
  `‖Ψ‖ (‖C₁ - C₂‖ ‖Φ‖ + ‖A₁ - A₂‖ ‖dΦ‖)`
  (`TauCeti.StripSobolev.norm_frame_zerothOrder_sub_le`).

Multiplication by a differentiable function `β(s)`, `TauCeti.StripSobolev.cutoffCoeff`, is the
change of frame by the scalar frame `β(s) • id`
(`TauCeti.StripSobolev.cutoffCoeff_eq_frameJetCoeff`).

On a Sobolev space of sections, the closure `TauCeti.StripSobolev.jetClosure p S` of the `Lᵖ` jets
of a space `S` of sections, a `C²` frame `Φ`, bounded together with its derivative, which carries
the sections in `S` to sections in a space `T` acts as a bounded operator
`jetClosure p S → jetClosure p T` for every exponent `p ≥ 1` (`TauCeti.StripSobolev.frameL`).
Composing a first-order operator with it composes the coefficient fields
(`TauCeti.StripSobolev.jetOperator_comp_subtypeL_comp_frameL`). A constant frame acts on each
component of the jet (`TauCeti.StripSobolev.constFrameL`,
`TauCeti.StripSobolev.coeFn_constFrameL`). If the pointwise inverse `Ψ` of
`Φ` is `C²`, bounded together with its derivative, and carries `T` back to `S`, the two changes of
frame are mutually inverse isomorphisms (`TauCeti.StripSobolev.frameEquiv`), and the operator
`∂s + A ∂t + C` read in the frame is `∂s + A ∂t + C` composed with isomorphisms on both sides
(`TauCeti.StripSobolev.exists_jetOperator_firstOrderJetCoeff_frame_eq_comp`). On the strip with
boundary conditions, a frame which carries `F₀` into `G₀` along the line `t = 0` and `F₁` into
`G₁` along `t = 1` maps test sections with boundary values in `F₀` and `F₁` to test sections with
boundary values in `G₀` and `G₁` (`TauCeti.StripSobolev.frame_mem_testSection_of_mapsTo`), and so
maps `W^{1,p}_F(ℝ × [0, 1], V)` into `W^{1,p}_G(ℝ × [0, 1], W)`: the change of frame moves the
boundary conditions with it. For instance a frame `Φ(s, t)` that rotates with `t` replaces a
boundary condition `F₁` at `t = 1` by its image `Φ(s, 1) F₁`.

Changes of frame are how a linearized Floer operator along a map is read in a trivialization of
the pulled-back tangent bundle, and how two trivializations are compared; the action of frames
on the Sobolev space of the cylinder is in `TauCeti.Analysis.Sobolev.Cylinder.Frame`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on real Cauchy–Riemann operators read in trivializations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace StripSobolev

/-- The coefficient field of the change of frame `ξ ↦ (w ↦ Φ w (ξ w))`, acting on jets:
`(a, b, c) ↦ (Φ a, Φ b + (∂s Φ) a, Φ c + (∂t Φ) a)`. On the jet of a section `ξ` it is the jet of
`w ↦ Φ w (ξ w)` (`TauCeti.StripSobolev.jet_frame_eq_frameJetCoeff`). -/
def frameJetCoeff (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ) : V × V × V →L[ℝ] W × W × W :=
  (Φ z).prodMap ((Φ z).prodMap (Φ z)) +
    (ContinuousLinearMap.inr ℝ W (W × W)).comp
      (((fderiv ℝ Φ z (1, 0)).prod (fderiv ℝ Φ z (0, 1))).comp
        (ContinuousLinearMap.fst ℝ V (V × V)))

/-- The components of `frameJetCoeff Φ z v`. -/
@[simp]
theorem frameJetCoeff_apply (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ) (v : V × V × V) :
    frameJetCoeff Φ z v = (Φ z v.1, Φ z v.2.1 + fderiv ℝ Φ z (1, 0) v.1,
      Φ z v.2.2 + fderiv ℝ Φ z (0, 1) v.1) := by
  obtain ⟨a, b, c⟩ := v
  simp [frameJetCoeff]

/-- **The jet in a frame.** The jet of `w ↦ Φ w (ξ w)` is `frameJetCoeff Φ` applied to the jet of
`ξ`. -/
theorem jet_frame_eq_frameJetCoeff {Φ : ℝ × ℝ → V →L[ℝ] W} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hΦ : DifferentiableAt ℝ Φ z) (hξ : DifferentiableAt ℝ ξ z) :
    jet (fun w ↦ Φ w (ξ w)) z = frameJetCoeff Φ z (jet ξ z) := by
  simp [jet_apply, fderiv_clm_apply hΦ hξ]

/-- **Composition of changes of frame.** Changing the frame by `Φ` and then by `Ψ` is changing it
by the pointwise composite `Ψ Φ`. -/
theorem frameJetCoeff_comp_frameJetCoeff {Ψ : ℝ × ℝ → W →L[ℝ] U} {Φ : ℝ × ℝ → V →L[ℝ] W}
    {z : ℝ × ℝ} (hΨ : DifferentiableAt ℝ Ψ z) (hΦ : DifferentiableAt ℝ Φ z) :
    (frameJetCoeff Ψ z).comp (frameJetCoeff Φ z) = frameJetCoeff (fun w ↦ (Ψ w).comp (Φ w)) z := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, fderiv_clm_comp hΨ hΦ,
    add_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, map_add, Prod.mk.injEq, true_and]
  constructor <;> abel

/-- The change of frame by a constant family of maps `A` acts on each component of a jet by `A`. -/
@[simp]
theorem frameJetCoeff_const (A : V →L[ℝ] W) (z : ℝ × ℝ) :
    frameJetCoeff (fun _ ↦ A) z = A.prodMap (A.prodMap A) := by
  refine ContinuousLinearMap.ext fun ⟨a, b, c⟩ ↦ ?_
  simp

/-- The change of frame by the constant identity frame is the identity. -/
theorem frameJetCoeff_const_id (z : ℝ × ℝ) :
    frameJetCoeff (fun _ ↦ ContinuousLinearMap.id ℝ V) z =
      ContinuousLinearMap.id ℝ (V × V × V) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- **Multiplication by `β(s)` is a change of frame.** For `β` differentiable at `s`, the
coefficient field of multiplication by `β(s)` is that of the change of frame by `β(s) • id`. -/
theorem cutoffCoeff_eq_frameJetCoeff {β : ℝ → ℝ} {z : ℝ × ℝ} (hβ : DifferentiableAt ℝ β z.1) :
    cutoffCoeff V β z = frameJetCoeff (fun w ↦ β w.1 • ContinuousLinearMap.id ℝ V) z := by
  have hd := (hβ.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ V)).fderiv
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [fderiv_comp_fst (fun s ↦ β s • ContinuousLinearMap.id ℝ V), hd]

/-- The coefficient field of a change of frame has norm at most `‖Φ z‖ + ‖dΦ z‖`. -/
theorem norm_frameJetCoeff_le (Φ : ℝ × ℝ → V →L[ℝ] W) (z : ℝ × ℝ) :
    ‖frameJetCoeff Φ z‖ ≤ ‖Φ z‖ + ‖fderiv ℝ Φ z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- The jet `v` bounds each of its components, and `(1, 0)`, `(0, 1)` have norm `1`.
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  have hd (e : ℝ × ℝ) (he : ‖e‖ ≤ 1) : ‖fderiv ℝ Φ z e v.1‖ ≤ ‖fderiv ℝ Φ z‖ * ‖v‖ :=
    calc ‖fderiv ℝ Φ z e v.1‖ ≤ ‖fderiv ℝ Φ z e‖ * ‖v.1‖ := (fderiv ℝ Φ z e).le_opNorm _
      _ ≤ (‖fderiv ℝ Φ z‖ * ‖e‖) * ‖v‖ :=
          mul_le_mul ((fderiv ℝ Φ z).le_opNorm e) h₁ (norm_nonneg _) (by positivity)
      _ ≤ ‖fderiv ℝ Φ z‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) he) (norm_nonneg _)
  have hΦv (a : V) (ha : ‖a‖ ≤ ‖v‖) : ‖Φ z a‖ ≤ ‖Φ z‖ * ‖v‖ :=
    ((Φ z).le_opNorm a).trans (by gcongr)
  have hd₁ := hd (1, 0) (by simp [Prod.norm_def])
  have hd₂ := hd (0, 1) (by simp [Prod.norm_def])
  rw [frameJetCoeff_apply, add_mul]
  refine norm_prod_le_iff.2 ⟨(hΦv _ h₁).trans (le_add_of_nonneg_right (by positivity)),
    norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add (hΦv _ h₂) hd₁)
  · exact (norm_add_le _ _).trans (add_le_add (hΦv _ h₃) hd₂)

/-- The coefficient field of a change of frame by a `C¹` family is continuous. -/
theorem continuous_frameJetCoeff {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (frameJetCoeff Φ) := by
  have hd := hΦ.continuous_fderiv one_ne_zero
  refine ((hΦ.continuous.prod_mapL ℝ) (hΦ.continuous.prod_mapL ℝ hΦ.continuous)).add ?_
  have hprod : Continuous fun z ↦ (fderiv ℝ Φ z (1, 0)).prod (fderiv ℝ Φ z (0, 1)) :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      ((hd.clm_apply continuous_const).prodMk (hd.clm_apply continuous_const))
  exact continuous_const.clm_comp (hprod.clm_comp continuous_const)

/-- For a `C¹` frame `Φ` with `Φ` and `dΦ` bounded, the coefficient field of the change of frame
is essentially bounded. -/
theorem memLp_frameJetCoeff {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ) {B B' : ℝ}
    (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B') :
    MemLp (frameJetCoeff Φ) ∞ stripMeasure :=
  memLp_top_of_bound (continuous_frameJetCoeff hΦ).aestronglyMeasurable (B + B')
    (ae_of_all _ fun z ↦ (norm_frameJetCoeff_le Φ z).trans (add_le_add (hΦB z) (hΦ'B z)))

/-- **First-order operators in a frame.** Let `Ψ z` be a left inverse of `Φ z`. Reading the
operator `∂s + A ∂t + C` in the frame `Φ`, that is, composing its coefficient field with the change
of frame by `Φ` and then applying `Ψ`, gives the operator
`∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)`. -/
theorem comp_firstOrderJetCoeff_comp_frameJetCoeff {Φ : ℝ × ℝ → V →L[ℝ] W}
    {Ψ : ℝ × ℝ → W →L[ℝ] V} {A C : ℝ × ℝ → W →L[ℝ] W} {z : ℝ × ℝ}
    (hΨΦ : (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V) :
    ((Ψ z).comp (firstOrderJetCoeff (A z) (C z))).comp (frameJetCoeff Φ z) =
      firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1)))) := by
  have h (v : V) : Ψ z (Φ z v) = v := by
    rw [← ContinuousLinearMap.comp_apply, hΨΦ, ContinuousLinearMap.id_apply]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, frameJetCoeff_apply, firstOrderJetCoeff_apply,
    add_apply, map_add, h]
  abel

/-- The zeroth-order terms `Ψ (C Φ + ∂s Φ + A ∂t Φ)` of two operators `∂s + A₁ ∂t + C₁` and
`∂s + A₂ ∂t + C₂` read in the same frame differ by `Ψ ((C₁ - C₂) Φ + (A₁ - A₂) ∂t Φ)`: the
derivative `∂s Φ` cancels. -/
theorem frame_zerothOrder_sub_eq (Φ : ℝ × ℝ → V →L[ℝ] W) (Ψ : W →L[ℝ] V) (A₁ A₂ C₁ C₂ : W →L[ℝ] W)
    (z : ℝ × ℝ) :
    Ψ.comp (C₁.comp (Φ z) + fderiv ℝ Φ z (1, 0) + A₁.comp (fderiv ℝ Φ z (0, 1))) -
        Ψ.comp (C₂.comp (Φ z) + fderiv ℝ Φ z (1, 0) + A₂.comp (fderiv ℝ Φ z (0, 1))) =
      Ψ.comp ((C₁ - C₂).comp (Φ z) + (A₁ - A₂).comp (fderiv ℝ Φ z (0, 1))) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, map_add, map_sub]
  abel

/-- **Comparing two operators in a frame.** The zeroth-order terms of `∂s + A₁ ∂t + C₁` and
`∂s + A₂ ∂t + C₂` read in the same frame differ by at most
`‖Ψ‖ (‖C₁ - C₂‖ ‖Φ‖ + ‖A₁ - A₂‖ ‖dΦ‖)`. -/
theorem norm_frame_zerothOrder_sub_le (Φ : ℝ × ℝ → V →L[ℝ] W) (Ψ : W →L[ℝ] V)
    (A₁ A₂ C₁ C₂ : W →L[ℝ] W) (z : ℝ × ℝ) :
    ‖Ψ.comp (C₁.comp (Φ z) + fderiv ℝ Φ z (1, 0) + A₁.comp (fderiv ℝ Φ z (0, 1))) -
        Ψ.comp (C₂.comp (Φ z) + fderiv ℝ Φ z (1, 0) + A₂.comp (fderiv ℝ Φ z (0, 1)))‖ ≤
      ‖Ψ‖ * (‖C₁ - C₂‖ * ‖Φ z‖ + ‖A₁ - A₂‖ * ‖fderiv ℝ Φ z‖) := by
  have hd : ‖fderiv ℝ Φ z (0, 1)‖ ≤ ‖fderiv ℝ Φ z‖ :=
    ((fderiv ℝ Φ z).le_opNorm _).trans_eq (by simp [Prod.norm_def])
  rw [frame_zerothOrder_sub_eq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) ?_))
    (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

/-- **Bounded first-order operators in a frame.** If `∂s + A ∂t + C` has an essentially bounded
coefficient field, `Φ` is `C¹` with `Φ` and `dΦ` bounded, and `Ψ` is an essentially bounded field
of left inverses of `Φ`, then the operator read in the frame,
`∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)`, has an essentially bounded coefficient field. -/
theorem memLp_firstOrderJetCoeff_frame {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ) {B B' : ℝ}
    (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B') {Ψ : ℝ × ℝ → W →L[ℝ] V}
    (hΨ : MemLp Ψ ∞ stripMeasure) (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    {A C : ℝ × ℝ → W →L[ℝ] W}
    (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure) :
    MemLp (fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
      ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (A z).comp (fderiv ℝ Φ z (0, 1))))) ∞ stripMeasure := by
  have h := (hΨ.clm_comp ∞ hAC).clm_comp ∞ (memLp_frameJetCoeff hΦ hΦB hΦ'B)
  rwa [funext fun z ↦ comp_firstOrderJetCoeff_comp_frameJetCoeff (hΨΦ z)] at h

/-! ### Changes of frame on Sobolev spaces of sections -/

section Sobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} {T : Submodule ℝ (ℝ × ℝ → W)}
  [HasLpJets p S] [HasLpJets p T] {Φ : ℝ × ℝ → V →L[ℝ] W}

/-- Reading a test section with boundary values in `F₀` and `F₁` in a `C²` frame `Φ` which carries
`F₀` into `G₀` along the line `t = 0` and `F₁` into `G₁` along the line `t = 1` gives a test
section with boundary values in `G₀` and `G₁`. This is the case of constant boundary conditions of
`TauCeti.StripSobolev.clm_apply_mem_movingTestSection`. -/
theorem frame_mem_testSection_of_mapsTo {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}
    (hΦ : ContDiff ℝ 2 Φ) (hΦ₀ : ∀ s, Set.MapsTo (Φ (s, 0)) F₀ G₀)
    (hΦ₁ : ∀ s, Set.MapsTo (Φ (s, 1)) F₁ G₁) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection F₀ F₁) :
    (fun w ↦ Φ w (ξ w)) ∈ testSection G₀ G₁ := by
  simpa using clm_apply_mem_movingTestSection (ℓ₀ := fun _ ↦ F₀) (ℓ₁ := fun _ ↦ F₁)
    (m₀ := fun _ ↦ G₀) (m₁ := fun _ ↦ G₁) hΦ hΦ₀ hΦ₁ (by simpa using hξ)

variable {B B' : ℝ} (hΦ : ContDiff ℝ 2 Φ) (hST : ∀ ξ ∈ S, (fun w ↦ Φ w (ξ w)) ∈ T)
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')

include hΦ in
/-- On the `Lᵖ` jet of a section `ξ ∈ S`, the change of frame by a frame `Φ` which carries `S`
into `T` gives the `Lᵖ` jet of the section `w ↦ Φ w (ξ w) ∈ T`. -/
theorem jetOperator_frameJetCoeff_jetLp (hN : MemLp (frameJetCoeff Φ) ∞ stripMeasure) (ξ : S) :
    jetOperator p stripMeasure (frameJetCoeff Φ) (jetLp p S ξ) =
      jetLp p T ⟨_, hST _ ξ.property⟩ := by
  have hξd : Differentiable ℝ (ξ : ℝ × ℝ → V) := HasLpJets.differentiable p _ ξ.property
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hN (jetLp p S ξ), coeFn_jetLp p ξ,
    coeFn_jetLp p (S := T) ⟨_, hST _ ξ.property⟩] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, jet_frame_eq_frameJetCoeff ((hΦ.differentiable (by norm_num)) z) (hξd z)]

include hΦ hST in
/-- **Changes of frame preserve Sobolev spaces.** For a `C²` frame `Φ` which carries the sections
in `S` to sections in `T`, and whose coefficient field `frameJetCoeff Φ` is essentially bounded
(for instance when `Φ` and `dΦ` are bounded, `TauCeti.StripSobolev.memLp_frameJetCoeff`), the
operator of `frameJetCoeff Φ` maps `jetClosure p S` into `jetClosure p T`, for every exponent
`p ≥ 1`. -/
theorem jetOperator_frameJetCoeff_mem_jetClosure (hN : MemLp (frameJetCoeff Φ) ∞ stripMeasure)
    {f : Lp (V × V × V) p stripMeasure} (hf : f ∈ jetClosure p S) :
    jetOperator p stripMeasure (frameJetCoeff Φ) f ∈ jetClosure p T := by
  refine jetClosure_subset_of_isClosed
    (s := jetOperator p stripMeasure (frameJetCoeff Φ) ⁻¹'
      (jetClosure p T : Set (Lp (W × W × W) p stripMeasure)))
    ((isClosed_jetClosure p _).preimage (jetOperator p stripMeasure _).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, jetOperator_frameJetCoeff_jetLp hΦ hST hN ξ]
  exact jetLp_mem_jetClosure _

/-- Reading sections in a `C²` frame `Φ`, with `Φ` and `dΦ` bounded, which carries the sections in
`S` to sections in `T`, as an operator from `jetClosure p S` to `jetClosure p T`: the operator of
the coefficient field `frameJetCoeff Φ`, restricted to these spaces
(`TauCeti.StripSobolev.coe_frameL`). For instance `S` and `T` are spaces of test sections of the
strip with boundary conditions (`TauCeti.StripSobolev.frame_mem_testSection_of_mapsTo`) or of the
cylinder (`TauCeti.CylinderSobolev.frame_mem_testSection`). -/
def frameL : jetClosure p S →L[ℝ] jetClosure p T :=
  ((jetOperator p stripMeasure (frameJetCoeff Φ)).comp (jetClosure p S).subtypeL).codRestrict
    (jetClosure p T) fun x ↦ jetOperator_frameJetCoeff_mem_jetClosure hΦ hST
      (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B) x.property

/-- As an `Lᵖ` jet, `frameL` is the operator of the coefficient field `frameJetCoeff Φ`. -/
@[simp]
theorem coe_frameL (x : jetClosure p S) :
    (frameL hΦ hST hΦB hΦ'B x : Lp (W × W × W) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Φ) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- **First-order operators in a frame.** A first-order operator with coefficient field `M`,
composed with the change of frame by `Φ`, is the first-order operator with coefficient field
`M ∘ frameJetCoeff Φ`. -/
theorem jetOperator_comp_subtypeL_comp_frameL {M : ℝ × ℝ → W × W × W →L[ℝ] U}
    (hM : MemLp M ∞ stripMeasure) :
    ((jetOperator p stripMeasure M).comp (jetClosure p T).subtypeL).comp
        (frameL hΦ hST hΦB hΦ'B) =
      (jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (jetClosure p S).subtypeL := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_frameL,
    ← jetOperator_comp_jetOperator hM (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B)]

private theorem norm_fderiv_const_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : G)
    (z : ℝ × ℝ) : ‖fderiv ℝ (fun _ : ℝ × ℝ ↦ A) z‖ ≤ 0 := by
  simp

/-- **Constant changes of frame.** A linear map `A` which carries the sections in `S` to sections in
`T` acts on their Sobolev spaces: `frameL` for the constant frame `A`. -/
def constFrameL (A : V →L[ℝ] W) (hA : ∀ ξ ∈ S, (fun w ↦ A (ξ w)) ∈ T) :
    jetClosure p S →L[ℝ] jetClosure p T :=
  frameL (Φ := fun _ ↦ A) contDiff_const hA (fun _ ↦ le_rfl) (B' := 0) fun _ ↦
    norm_fderiv_const_le A _

/-- As an `Lᵖ` jet, `constFrameL A` is the operator which applies `A` to each component. -/
@[simp]
theorem coe_constFrameL (A : V →L[ℝ] W) (hA : ∀ ξ ∈ S, (fun w ↦ A (ξ w)) ∈ T)
    (x : jetClosure p S) :
    (constFrameL A hA x : Lp (W × W × W) p stripMeasure) =
      jetOperator p stripMeasure (fun _ ↦ A.prodMap (A.prodMap A))
        (x : Lp (V × V × V) p stripMeasure) := by
  rw [constFrameL, coe_frameL]
  exact congrArg (fun M ↦ jetOperator p stripMeasure M (x : Lp (V × V × V) p stripMeasure))
    (funext (frameJetCoeff_const A))

/-- A constant frame `A` acts on each component of a jet by `A`, almost everywhere. -/
theorem coeFn_constFrameL (A : V →L[ℝ] W) (hA : ∀ ξ ∈ S, (fun w ↦ A (ξ w)) ∈ T)
    (x : jetClosure p S) :
    (constFrameL A hA x : Lp (W × W × W) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ (A ((x : Lp (V × V × V) p stripMeasure) z).1,
        A ((x : Lp (V × V × V) p stripMeasure) z).2.1,
        A ((x : Lp (V × V × V) p stripMeasure) z).2.2) := by
  rw [coe_constFrameL]
  filter_upwards [coeFn_jetOperator (memLp_top_const (A.prodMap (A.prodMap A)))
    (x : Lp (V × V × V) p stripMeasure)] with z h
  rw [h, ContinuousLinearMap.coe_prodMap', Prod.map_apply, ContinuousLinearMap.coe_prodMap',
    Prod.map_apply]

end Sobolev

section SobolevInverse

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} {T : Submodule ℝ (ℝ × ℝ → W)}
  [HasLpJets p S] [HasLpJets p T]
  {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D D' : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hST : ∀ ξ ∈ S, (fun w ↦ Φ w (ξ w)) ∈ T) (hΦB : ∀ z, ‖Φ z‖ ≤ B)
  (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hTS : ∀ η ∈ T, (fun w ↦ Ψ w (η w)) ∈ S) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
  (hΨ'B : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ D')

include hΦ hΨ in
/-- **Inverse frames give inverse operators.** If `Ψ z` is a left inverse of `Φ z` for every `z`,
reading in the frame `Φ` and then in the frame `Ψ` is the identity of `jetClosure p S`. -/
theorem frameL_comp_frameL_eq_id_of_comp_eq_id
    (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V) :
    (frameL hΨ hTS hΨB hΨ'B).comp (frameL hΦ hST hΦB hΦ'B) =
      ContinuousLinearMap.id ℝ (jetClosure p S) := by
  -- The composite coefficient field is the change of frame by the identity frame.
  have hcoeff : (fun z ↦ (frameJetCoeff Ψ z).comp (frameJetCoeff Φ z)) =
      fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V) := by
    funext z
    rw [frameJetCoeff_comp_frameJetCoeff ((hΨ.differentiable (by norm_num)) z)
      ((hΦ.differentiable (by norm_num)) z), funext hΨΦ, frameJetCoeff_const_id]
  ext1 x
  refine Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, coe_frameL, ContinuousLinearMap.id_apply]
  rw [← ContinuousLinearMap.comp_apply,
    jetOperator_comp_jetOperator (memLp_frameJetCoeff (hΨ.of_le one_le_two) hΨB hΨ'B)
      (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B), hcoeff, jetOperator_id,
    ContinuousLinearMap.id_apply]

/-- **Reading in a frame is an isomorphism of Sobolev spaces.** Let `Φ` be a `C²` frame, bounded
together with its derivative, with a pointwise inverse `Ψ` which is `C²` and bounded together with
its derivative, such that `Φ` carries the sections in `S` to sections in `T` and `Ψ` carries those
in `T` back to `S`. Then reading sections in the frame `Φ` is an isomorphism
`jetClosure p S ≃ jetClosure p T`, with inverse reading them in the frame `Ψ`. For spaces of test
sections of the strip with boundary conditions, this is an isomorphism
`W^{1,p}_F(ℝ × [0, 1], V) ≃ W^{1,p}_G(ℝ × [0, 1], W)`, which moves the boundary conditions with
the frame. -/
def frameEquiv (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) :
    jetClosure p S ≃L[ℝ] jetClosure p T :=
  .ofContinuousLinearMap (frameL hΦ hST hΦB hΦ'B) (frameL hΨ hTS hΨB hΨ'B)
    (frameL_comp_frameL_eq_id_of_comp_eq_id hΨ hTS hΨB hΨ'B hΦ hST hΦB hΦ'B hΦΨ)
    (frameL_comp_frameL_eq_id_of_comp_eq_id hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ)

/-- The isomorphism `frameEquiv` is reading sections in the frame `Φ`. -/
@[simp]
theorem coe_frameEquiv (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) :
    (frameEquiv (p := p) hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ hΦΨ :
        jetClosure p S →L[ℝ] jetClosure p T) =
      frameL hΦ hST hΦB hΦ'B :=
  (rfl)

/-- As an `Lᵖ` jet, `frameEquiv` is the operator of the coefficient field `frameJetCoeff Φ`. -/
@[simp]
theorem coe_frameEquiv_apply (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (x : jetClosure p S) :
    (frameEquiv hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ hΦΨ x : Lp (W × W × W) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Φ) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- The inverse of `frameEquiv` is reading sections in the inverse frame `Ψ`: as an `Lᵖ` jet, it is
the operator of the coefficient field `frameJetCoeff Ψ`. -/
@[simp]
theorem coe_frameEquiv_symm_apply (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (y : jetClosure p T) :
    ((frameEquiv hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ hΦΨ).symm y :
        Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Ψ) (y : Lp (W × W × W) p stripMeasure) :=
  (rfl)

end SobolevInverse

/-! ### Operators `∂s + A ∂t + C` in a frame -/

section FirstOrder

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} {T : Submodule ℝ (ℝ × ℝ → W)}
  [HasLpJets p S] [HasLpJets p T]
  {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hST : ∀ ξ ∈ S, (fun w ↦ Φ w (ξ w)) ∈ T) (hΦB : ∀ z, ‖Φ z‖ ≤ B)
  (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hTS : ∀ η ∈ T, (fun w ↦ Ψ w (η w)) ∈ S) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
  (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
  (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W)
  {A C : ℝ × ℝ → W →L[ℝ] W}
  (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure)

include hΨΦ hAC in
/-- The operator `∂s + A ∂t + C` read in the frame `Φ`, with `Ψ` applied to its values, factors as
multiplication by `Ψ` after `∂s + A ∂t + C` after the change of frame. -/
private theorem jetOperator_firstOrderJetCoeff_frame_eq (hΨL : MemLp Ψ ∞ stripMeasure) :
    (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (jetClosure p S).subtypeL =
      (Lp.operatorMultiplication p (hΨL.toLp Ψ)).comp
        (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
          (jetClosure p T).subtypeL).comp (frameL hΦ hST hΦB hΦ'B)) := by
  rw [jetOperator_comp_subtypeL_comp_frameL hΦ hST hΦB hΦ'B hAC,
    ← ContinuousLinearMap.comp_assoc,
    ← jetOperator_comp_eq_operatorMultiplication_comp hΨL
      (hAC.clm_comp ∞ (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B))]
  congr 2
  funext z
  rw [← comp_firstOrderJetCoeff_comp_frameJetCoeff (hΨΦ z)]
  exact ContinuousLinearMap.comp_assoc _ _ _

include hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨΦ hΦΨ hAC in
/-- **First-order operators in a frame, on Sobolev spaces.** Let `Φ` be a `C²` frame, bounded
together with its derivative, with a bounded `C²` inverse frame `Ψ`, such that `Φ` carries the
sections in `S` to sections in `T` and `Ψ` carries those in `T` back to `S`. The reading of the
operator `∂s + A ∂t + C` on `jetClosure p T` in the frame, the operator
`∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)` on `jetClosure p S`, is `∂s + A ∂t + C` composed with
isomorphisms on both sides. So the two operators share the properties invariant under such
compositions, such as being Fredholm (`ContinuousLinearMap.isFredholm_equiv_comp`,
`ContinuousLinearMap.isFredholm_comp_equiv`) or invertible. -/
theorem exists_jetOperator_firstOrderJetCoeff_frame_eq_comp :
    ∃ (e : Lp W p stripMeasure ≃L[ℝ] Lp V p stripMeasure)
      (e' : jetClosure p S ≃L[ℝ] jetClosure p T),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
          ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
            (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (jetClosure p S).subtypeL =
        (e : Lp W p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
            (jetClosure p T).subtypeL).comp (e' : jetClosure p S →L[ℝ] jetClosure p T)) := by
  have hΦL : MemLp Φ ∞ stripMeasure :=
    memLp_top_of_bound hΦ.continuous.aestronglyMeasurable B (ae_of_all _ hΦB)
  have hΨL : MemLp Ψ ∞ stripMeasure :=
    memLp_top_of_bound hΨ.continuous.aestronglyMeasurable D (ae_of_all _ hΨB)
  have hΨ'B z := norm_fderiv_le_of_comp_eq_id (hΦ.differentiable (by norm_num) z)
    (hΨ.differentiable (by norm_num) z) (hΨB z) (hΦ'B z) hΨΦ hΦΨ
  obtain ⟨e, he⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := p) hΨL hΦL
    (ae_of_all _ hΦΨ) (ae_of_all _ hΨΦ)
  refine ⟨e, frameEquiv hΦ hST hΦB hΦ'B hΨ hTS hΨB hΨ'B hΨΦ hΦΨ, ?_⟩
  rw [jetOperator_firstOrderJetCoeff_frame_eq hΦ hST hΦB hΦ'B hΨΦ hAC hΨL, he, coe_frameEquiv]

end FirstOrder

end StripSobolev

end TauCeti
