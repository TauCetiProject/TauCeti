/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Frame
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Analysis.ODE.FrameTrivialization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Changes of frame on the Sobolev space of the cylinder

Let `Φ : ℝ × ℝ → L(V, W)` be a frame on the cylinder `ℝ × S¹`: a `C²` family of linear maps of
period one in `t`, bounded together with its derivative. Reading sections of the trivial bundle
with fibre `V` in the frame, `ξ ↦ (w ↦ Φ w (ξ w))`, acts on jets through the coefficient field
`TauCeti.StripSobolev.frameJetCoeff Φ`, and this file shows that it acts on the Sobolev spaces of
the cylinder:

* it maps `W^{1,p}(ℝ × S¹, V)` into `W^{1,p}(ℝ × S¹, W)` for every exponent `p ≥ 1`
  (`TauCeti.CylinderSobolev.jetOperator_frameJetCoeff_mem_W1p`), giving the bounded operator
  `TauCeti.CylinderSobolev.frameL`;
* if `Ψ z` is a two-sided inverse of `Φ z` and `Ψ` is `C²` and bounded, then `Ψ` is a frame as
  well, the two operators are mutually inverse
  (`TauCeti.CylinderSobolev.frameL_comp_frameL_eq_id_of_comp_eq_id`), and reading in a frame is an
  isomorphism of Sobolev spaces `W^{1,p}(ℝ × S¹, V) ≃ W^{1,p}(ℝ × S¹, W)`
  (`TauCeti.CylinderSobolev.frameEquiv`).

Consequently Fredholmness and the index of first-order operators on the cylinder do not depend on
the frame in which they are written, for any exponent `p ≥ 1`. If
`D : W^{1,p}(ℝ × S¹, W) → Lᵖ(ℝ × S¹, U)` has coefficient
field `M`, then `D` composed with the change of frame is the operator of the coefficient field
`M ∘ frameJetCoeff Φ`, which is Fredholm exactly when `D` is, with the same index
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_frameJetCoeff_iff`,
`TauCeti.CylinderSobolev.index_jetOperator_comp_frameJetCoeff`). For operators `∂s + A ∂t + C`
(`TauCeti.firstOrderJetCoeff`), reading in the frame `Φ` and applying `Ψ = Φ⁻¹` gives the operator
`∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)` of the same form
(`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff`), and the two are Fredholm
together, with equal indices
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_frame_iff`,
`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_frame`). The multiplication by `Ψ` on
`Lᵖ` used for the target is invertible by
`MeasureTheory.Lp.isInvertible_operatorMultiplication_of_comp_eq_id`.
A `C¹` frame of invertible maps that, far out on each end, does not depend on `s` is bounded
together with its derivative and its inverses
(`TauCeti.CylinderSobolev.exists_forall_norm_le_of_eq_comp_snd`), as these bounds require, and so
is one whose values, inverses and derivatives converge uniformly at both ends
(`TauCeti.CylinderSobolev.exists_forall_norm_le_of_tendstoUniformlyOn_frame`), or one equal near
each end to `G±(t, u)` along a map `u` whose loops and derivative converge uniformly to those of
stationary cylinders (`TauCeti.CylinderSobolev.exists_forall_norm_le_of_tendstoUniformlyOn_fderiv`).

For a linearized Floer operator `∂s + J ∂t + C` written in a trivialization along a cylinder, this
says that its Fredholm property and index do not depend on the trivialization. For a loop of
frames `Φ_t` that does not depend on `s` and intertwines `J₀_t` with `J_t`, the operator
`∂s + J_t (∂t - S(s, t))` becomes `∂s + J₀_t (∂t - S_Φ(s, t))` with
`S_Φ(s, ·) = Φ⁻¹ (S(s, ·) Φ - Φ')` the trivialized coefficient (`TauCeti.trivializedCoeff`), and the
two operators are Fredholm together, with equal indices
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff`,
`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_trivializedCoeff`), and one is an
isomorphism exactly when the other is
(`TauCeti.CylinderSobolev.isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff`).
The ends `∂s + J (∂t - S_±)` are trivialized along the same loop, so when two trivializations
differ by a loop `g` of symplectic maps the Conley–Zehnder indices of both ends shift by the same
amount `2 μ(g)` (`TauCeti.SymplecticForm.conleyZehnderIndex_frameChange`), while the index of the
cylinder operator does not change.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C, on real Cauchy–Riemann operators in trivializations and their Fredholm theory.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Filter Function Topology
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Reading sections in a frame -/

section Frame

variable {Φ : ℝ × ℝ → V →L[ℝ] W}

/-- Reading a test section in a `C²` frame of period one in `t` gives a test section. -/
theorem frame_mem_testSection (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V) : (fun w ↦ Φ w (ξ w)) ∈ testSection W := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hΦ.clm_apply hξ2, fun s t ↦ by simp only [hΦp, hξp],
    R, fun s t hs ↦ by simp only [hR s t hs, map_zero]⟩

variable {B B' : ℝ} (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')

include hΦ in
/-- On the `Lᵖ` jet of a test section `ξ`, the change of frame gives the `Lᵖ` jet of the test
section `w ↦ Φ w (ξ w)`. -/
theorem jetOperator_frameJetCoeff_jetLp (hN : MemLp (frameJetCoeff Φ) ∞ stripMeasure)
    (ξ : testSection V) :
    jetOperator p stripMeasure (frameJetCoeff Φ) (jetLp p (testSection V) ξ) =
      jetLp p (testSection W) ⟨_, frame_mem_testSection hΦ hΦp ξ.property⟩ := by
  have hξd : Differentiable ℝ (ξ : ℝ × ℝ → V) :=
    (mem_testSection_iff.1 ξ.property).1.differentiable (by norm_num)
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hN (jetLp p (testSection V) ξ), coeFn_jetLp p ξ,
    coeFn_jetLp p (S := testSection W) ⟨_, frame_mem_testSection hΦ hΦp ξ.property⟩]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, jet_frame_eq_frameJetCoeff ((hΦ.differentiable (by norm_num)) z) (hξd z)]

include hΦ hΦp in
/-- **Changes of frame preserve `W^{1,p}`.** For a `C²` frame `Φ` of period one in `t` whose
coefficient field `frameJetCoeff Φ` is essentially bounded (for instance when `Φ` and `dΦ` are
bounded, `TauCeti.StripSobolev.memLp_frameJetCoeff`), the operator of `frameJetCoeff Φ`, which reads
a section in the frame `Φ`, maps `W1p V p` into `W1p W p`, for every exponent `p ≥ 1`. -/
theorem jetOperator_frameJetCoeff_mem_W1p (hN : MemLp (frameJetCoeff Φ) ∞ stripMeasure)
    {f : Lp (V × V × V) p stripMeasure} (hf : f ∈ W1p V p) :
    jetOperator p stripMeasure (frameJetCoeff Φ) f ∈ W1p W p := by
  refine jetClosure_subset_of_isClosed
    (s := jetOperator p stripMeasure (frameJetCoeff Φ) ⁻¹'
      (W1p W p : Set (Lp (W × W × W) p stripMeasure)))
    ((isClosed_jetClosure p _).preimage (jetOperator p stripMeasure _).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  simp only [Set.mem_preimage, SetLike.mem_coe, jetOperator_frameJetCoeff_jetLp hΦ hΦp hN ξ]
  exact jetLp_mem_jetClosure _

/-- Reading sections in a `C²` frame `Φ` of period one in `t`, with `Φ` and `dΦ` bounded, as an
operator `W1p V p →L[ℝ] W1p W p`: the operator of the coefficient field `frameJetCoeff Φ`,
restricted to `W1p V p` (`TauCeti.CylinderSobolev.coe_frameL`). -/
def frameL : W1p V p →L[ℝ] W1p W p :=
  ((jetOperator p stripMeasure (frameJetCoeff Φ)).comp (W1p V p).subtypeL).codRestrict (W1p W p)
    fun x ↦ jetOperator_frameJetCoeff_mem_W1p hΦ hΦp
      (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B) x.property

/-- As an `Lᵖ` jet, `frameL` is the operator of the coefficient field `frameJetCoeff Φ`. -/
@[simp]
theorem coe_frameL (x : W1p V p) :
    (frameL hΦ hΦp hΦB hΦ'B x : Lp (W × W × W) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Φ) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- **First-order operators in a frame.** A first-order operator with coefficient field `M`,
composed with the change of frame by `Φ`, is the first-order operator with coefficient field
`M ∘ frameJetCoeff Φ`. -/
theorem jetOperator_comp_subtypeL_comp_frameL {M : ℝ × ℝ → W × W × W →L[ℝ] U}
    (hM : MemLp M ∞ stripMeasure) :
    ((jetOperator p stripMeasure M).comp (W1p W p).subtypeL).comp (frameL hΦ hΦp hΦB hΦ'B) =
      (jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (W1p V p).subtypeL := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_frameL,
    ← jetOperator_comp_jetOperator hM (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B)]

end Frame

/-! ### Inverse frames -/

section Inverse

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D D' : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hΨp : ∀ s t, Ψ (s, t + 1) = Ψ (s, t))
  (hΨB : ∀ z, ‖Ψ z‖ ≤ D) (hΨ'B : ∀ z, ‖fderiv ℝ Ψ z‖ ≤ D')

include hΦ hΨ in
/-- **Inverse frames give inverse operators.** If `Ψ z` is a left inverse of `Φ z` for every `z`,
reading in the frame `Φ` and then in the frame `Ψ` is the identity of `W1p V p`. -/
theorem frameL_comp_frameL_eq_id_of_comp_eq_id
    (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V) :
    (frameL hΨ hΨp hΨB hΨ'B).comp (frameL hΦ hΦp hΦB hΦ'B) =
      ContinuousLinearMap.id ℝ (W1p V p) := by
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

/-- A pointwise two-sided inverse of a frame of period one in `t` has period one in `t`. -/
private theorem periodic_of_comp_eq_id (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (s t : ℝ) :
    Ψ (s, t + 1) = Ψ (s, t) := by
  rw [← ContinuousLinearMap.inverse_eq (hΦΨ (s, t + 1)) (hΨΦ (s, t + 1)),
    ← ContinuousLinearMap.inverse_eq (hΦΨ (s, t)) (hΨΦ (s, t)), hΦp]

/-- **Reading in a frame is an isomorphism of Sobolev spaces.** For a `C²` frame `Φ` of period one
in `t`, bounded together with its derivative, whose pointwise inverse `Ψ` is `C²` and bounded,
reading sections in the frame `Φ` is an isomorphism `W^{1,p}(ℝ × S¹, V) ≃ W^{1,p}(ℝ × S¹, W)`, with
inverse reading them in the frame `Ψ`. The inverse frame `Ψ` has period one in `t` and a bounded
derivative `dΨ = -Ψ dΦ Ψ` automatically. -/
def frameEquiv (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) : W1p V p ≃L[ℝ] W1p W p :=
  have hΨp := periodic_of_comp_eq_id hΦp hΨΦ hΦΨ
  have hΨ'B z := norm_fderiv_le_of_comp_eq_id (hΦ.differentiable (by norm_num) z)
    (hΨ.differentiable (by norm_num) z) (hΨB z) (hΦ'B z) hΨΦ hΦΨ
  .ofContinuousLinearMap (frameL hΦ hΦp hΦB hΦ'B) (frameL hΨ hΨp hΨB hΨ'B)
    (frameL_comp_frameL_eq_id_of_comp_eq_id hΨ hΨp hΨB hΨ'B hΦ hΦp hΦB hΦ'B hΦΨ)
    (frameL_comp_frameL_eq_id_of_comp_eq_id hΦ hΦp hΦB hΦ'B hΨ hΨp hΨB hΨ'B hΨΦ)

/-- The isomorphism `frameEquiv` is reading sections in the frame `Φ`. -/
@[simp]
theorem coe_frameEquiv (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) :
    (frameEquiv (p := p) hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ : W1p V p →L[ℝ] W1p W p) =
      frameL hΦ hΦp hΦB hΦ'B :=
  (rfl)

/-- As an `Lᵖ` jet, `frameEquiv` is the operator of the coefficient field `frameJetCoeff Φ`. -/
@[simp]
theorem coe_frameEquiv_apply (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (x : W1p V p) :
    (frameEquiv hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ x : Lp (W × W × W) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Φ) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- The inverse of `frameEquiv` is reading sections in the inverse frame `Ψ`: as an `Lᵖ` jet, it is
the operator of the coefficient field `frameJetCoeff Ψ`. -/
@[simp]
theorem coe_frameEquiv_symm_apply (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (y : W1p W p) :
    ((frameEquiv hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ).symm y : Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (frameJetCoeff Ψ) (y : Lp (W × W × W) p stripMeasure) :=
  (rfl)

end Inverse

/-- A `C¹` family `Φ` of invertible maps on the cylinder, of period one in `t`, whose values,
inverses and derivatives in `s` and `t` converge uniformly on `[0, 1]` at both ends, is bounded
together with its derivative and its inverses. Frames that do not depend on `s` far out are
`TauCeti.CylinderSobolev.exists_forall_norm_le_of_eq_comp_snd`. -/
theorem exists_forall_norm_le_of_tendstoUniformlyOn_frame [CompleteSpace V]
    {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ) (hΦi : ∀ z, (Φ z).IsInvertible)
    (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    {fm fp : ℝ → (V →L[ℝ] W) × (W →L[ℝ] V) × (V →L[ℝ] W) × (V →L[ℝ] W)}
    (hfm : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fm atBot (Set.Icc 0 1))
    (hfp : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fp atTop (Set.Icc 0 1)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  have hdΦ := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    (f := fun z ↦ (Φ z, (Φ z).inverse, fderiv ℝ Φ z (1, 0), fderiv ℝ Φ z (0, 1)))
    (hΦ.continuous.prodMk ((hΦ.clm_inverse hΦi).continuous.prodMk
      ((hdΦ.clm_apply continuous_const).prodMk (hdΦ.clm_apply continuous_const))))
    (fun s t ↦ by simp only [hΦp, fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) hΦp]) hfm hfp
  refine ⟨C, C + C, C, fun z ↦ (_root_.norm_fst_le _).trans (hC z), fun z ↦ ?_,
    fun z ↦ ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans (hC z)⟩
  exact (fderiv ℝ Φ z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one.trans (add_le_add
    ((((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z))
    ((((_root_.norm_snd_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z)))

/-- A `C¹` family `Φ` of invertible maps on the cylinder, of period one in `t`, which for `s ≤ -R`
and for `s ≥ R` does not depend on `s`, is bounded together with its derivative and its inverses. -/
theorem exists_forall_norm_le_of_eq_comp_snd [CompleteSpace V] {Φ : ℝ × ℝ → V →L[ℝ] W}
    (hΦ : ContDiff ℝ 1 Φ) (hΦi : ∀ z, (Φ z).IsInvertible)
    (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) {R : ℝ} (hm : ∀ s ≤ -R, ∀ t, Φ (s, t) = Φ (-R, t))
    (hp : ∀ s, R ≤ s → ∀ t, Φ (s, t) = Φ (R, t)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  -- Far out, `dΦ` is the derivative of a function of `t` alone.
  have hd (b : ℝ) (z : ℝ × ℝ) (hz : Φ =ᶠ[𝓝 z] fun w ↦ Φ (b, w.2)) :
      fderiv ℝ Φ z = fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, z.2) := by
    rw [hz.fderiv_eq, ← Function.comp_def (fun t ↦ Φ (b, t)) Prod.snd, fderiv_comp_snd,
      fderiv_comp_snd]
  -- So far out the values, inverses and derivatives are a constant loop in `s`.
  have hlim (b : ℝ) {l : Filter ℝ} (h : ∀ᶠ s in l, ∀ t, Φ =ᶠ[𝓝 (s, t)] fun w ↦ Φ (b, w.2)) :
      TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
        fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1)))
        (fun t ↦ (Φ (b, t), (Φ (b, t)).inverse,
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, t) (1, 0),
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, t) (0, 1))) l (Set.Icc 0 1) :=
    (tendstoUniformlyOn_const _ l _).congr (h.mono fun s hs t _ ↦ by
      simp only [hd b (s, t) (hs t), (hs t).eq_of_nhds])
  exact exists_forall_norm_le_of_tendstoUniformlyOn_frame hΦ hΦi hΦp
    (hlim (-R) (eventually_atBot.2 ⟨-R - 1, fun s hs t ↦
      eventuallyEq_comp_snd_of_lt hm (by simp only; linarith)⟩))
    (hlim R (eventually_atTop.2 ⟨R + 1, fun s hs t ↦
      eventuallyEq_comp_snd_of_gt hp (by simp only; linarith)⟩))

/-- **Bounds on frames along a map whose derivative converges.** Let `Φ` be a `C¹` family of
invertible maps on the cylinder, of period one in `t`, equal near the points of each end to
`G±(t, u)` for `C¹` families `G±` of invertible maps. If the loops of `u` and its derivative
converge uniformly on `[0, 1]` at the ends to `C¹` loops `x±` and to the derivatives
`(a, b) ↦ b x±'(t)` of the stationary cylinders over them, then `Φ` is bounded together with its
derivative and its inverses. -/
theorem exists_forall_norm_le_of_tendstoUniformlyOn_fderiv [CompleteSpace V] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ)
    (hΦi : ∀ z, (Φ z).IsInvertible) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) {u : ℝ × ℝ → X}
    (hu : ContDiff ℝ 1 u) {Gm Gp : ℝ × X → V →L[ℝ] W} (hGm : ContDiff ℝ 1 Gm)
    (hGmi : ∀ q, (Gm q).IsInvertible) (hGp : ContDiff ℝ 1 Gp) (hGpi : ∀ q, (Gp q).IsInvertible)
    (hm : ∀ᶠ s in atBot, ∀ t, ∀ᶠ w in 𝓝 (s, t), Φ w = Gm (w.2, u w))
    (hp : ∀ᶠ s in atTop, ∀ t, ∀ᶠ w in 𝓝 (s, t), Φ w = Gp (w.2, u w)) {xm xp : ℝ → X}
    (hxm : ContDiff ℝ 1 xm)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Set.Icc 0 1))
    (hduxm : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ xm t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) atBot (Set.Icc 0 1))
    (hxp : ContDiff ℝ 1 xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Set.Icc 0 1))
    (hduxp : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ xp t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) atTop (Set.Icc 0 1)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  -- Far out, `Φ`, its inverses and its derivative are continuous functions of `(t, u, du)`, and
  -- the loops of `(u, du)` converge to those of the stationary cylinders.
  have hjet {x : ℝ → X} (hx : ContDiff ℝ 1 x) : ContinuousOn
      (fun t ↦ (x t, (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) (Set.Icc 0 1) :=
    (hx.continuous.prodMk
      ((hx.continuous_fderiv one_ne_zero).clm_comp continuous_const)).continuousOn
  have hpr : Continuous fun q : ℝ × X × (ℝ × ℝ →L[ℝ] X) ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hdc {G : ℝ × X → V →L[ℝ] W} (hG : ContDiff ℝ 1 G) :
      Continuous fun q : ℝ × X × (ℝ × ℝ →L[ℝ] X) ↦
        (fderiv ℝ G (q.1, q.2.1)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod q.2.2) :=
    ((hG.continuous_fderiv one_ne_zero).comp hpr).clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk continuous_snd.snd))
  have hvm := huxm.prodMk_same hduxm
  have hvp := huxp.prodMk_same hduxp
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp hΦ.continuous hΦp
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp (hGm.continuous.comp hpr)
    (hGp.continuous.comp hpr) (hm.mono fun s hs t ↦ (hs t).self_of_nhds)
    (hp.mono fun s hs t ↦ (hs t).self_of_nhds)
  obtain ⟨D, hD⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp
    (hΦ.clm_inverse hΦi).continuous (fun s t ↦ by simp only [hΦp])
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp
    ((hGm.clm_inverse hGmi).continuous.comp hpr) ((hGp.clm_inverse hGpi).continuous.comp hpr)
    (hm.mono fun s hs t ↦ by simp only [(hs t).self_of_nhds, Function.comp_apply])
    (hp.mono fun s hs t ↦ by simp only [(hs t).self_of_nhds, Function.comp_apply])
  obtain ⟨B', hB'⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp
    (hΦ.continuous_fderiv one_ne_zero) (fun s t ↦ fderiv_add_snd_of_periodic_snd hΦp s t)
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp (hdc hGm) (hdc hGp)
    (hm.mono fun s hs t ↦ (EventuallyEq.fderiv_eq (hs t)).trans (fderiv_comp_snd_prodMk
      (hGm.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _)))
    (hp.mono fun s hs t ↦ (EventuallyEq.fderiv_eq (hs t)).trans (fderiv_comp_snd_prodMk
      (hGp.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _)))
  exact ⟨B, B', D, hB, hB', hD⟩

/-! ### Fredholm operators in a frame -/

section Fredholm

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
  (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
  (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W)
  {M : ℝ × ℝ → W × W × W →L[ℝ] U} (hM : MemLp M ∞ stripMeasure)

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hM in
/-- **Fredholmness does not depend on the frame.** A first-order operator with coefficient field
`M` on `W^{1,p}(ℝ × S¹, W)` is Fredholm exactly when the operator with coefficient field
`M ∘ frameJetCoeff Φ` on `W^{1,p}(ℝ × S¹, V)`, its reading in the frame `Φ`, is Fredholm. -/
theorem isFredholm_jetOperator_comp_frameJetCoeff_iff :
    ((jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure M).comp (W1p W p).subtypeL).IsFredholm := by
  rw [← jetOperator_comp_subtypeL_comp_frameL hΦ hΦp hΦB hΦ'B hM,
    ← coe_frameEquiv hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ,
    ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hM in
/-- **The index does not depend on the frame.** A first-order operator with coefficient field `M`
on `W^{1,p}(ℝ × S¹, W)` and its reading in the frame `Φ`, the operator with coefficient field
`M ∘ frameJetCoeff Φ` on `W^{1,p}(ℝ × S¹, V)`, have the same index. -/
theorem index_jetOperator_comp_frameJetCoeff :
    ((jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure M).comp (W1p W p).subtypeL).index := by
  rw [← jetOperator_comp_subtypeL_comp_frameL hΦ hΦp hΦB hΦ'B hM,
    ← coe_frameEquiv hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ,
    ContinuousLinearMap.index_comp_equiv]

end Fredholm

/-! ### Operators `∂s + A ∂t + C` in a frame -/

section FirstOrder

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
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
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL =
      (Lp.operatorMultiplication p (hΨL.toLp Ψ)).comp
        (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
          (W1p W p).subtypeL).comp (frameL hΦ hΦp hΦB hΦ'B)) := by
  rw [jetOperator_comp_subtypeL_comp_frameL hΦ hΦp hΦB hΦ'B hAC, ← ContinuousLinearMap.comp_assoc,
    ← jetOperator_comp_eq_operatorMultiplication_comp hΨL
      (hAC.clm_comp ∞ (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B))]
  congr 2
  funext z
  rw [← comp_firstOrderJetCoeff_comp_frameJetCoeff (hΨΦ z)]
  exact ContinuousLinearMap.comp_assoc _ _ _

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- The operator `∂s + A ∂t + C` read in the frame `Φ` is `∂s + A ∂t + C` composed with
isomorphisms on both sides. -/
private theorem exists_jetOperator_firstOrderJetCoeff_frame_eq_comp :
    ∃ (e : Lp W p stripMeasure ≃L[ℝ] Lp V p stripMeasure) (e' : W1p V p ≃L[ℝ] W1p W p),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
          ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
            (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL =
        (e : Lp W p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
            (W1p W p).subtypeL).comp (e' : W1p V p →L[ℝ] W1p W p)) := by
  have hΦL : MemLp Φ ∞ stripMeasure :=
    memLp_top_of_bound hΦ.continuous.aestronglyMeasurable B (ae_of_all _ hΦB)
  have hΨL : MemLp Ψ ∞ stripMeasure :=
    memLp_top_of_bound hΨ.continuous.aestronglyMeasurable D (ae_of_all _ hΨB)
  obtain ⟨e, he⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := p) hΨL hΦL
    (ae_of_all _ hΦΨ) (ae_of_all _ hΨΦ)
  refine ⟨e, frameEquiv hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ, ?_⟩
  rw [jetOperator_firstOrderJetCoeff_frame_eq hΦ hΦp hΦB hΦ'B hΨΦ hAC hΨL, he, coe_frameEquiv]

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- **Fredholmness of `∂s + A ∂t + C` does not depend on the frame.** For a frame `Φ` with inverse
frame `Ψ`, the operator `∂s + A ∂t + C` on `W^{1,p}(ℝ × S¹, W)` is Fredholm exactly when its
reading in the frame, `∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)` on `W^{1,p}(ℝ × S¹, V)`, is. -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_frame_iff :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
        (W1p W p).subtypeL).IsFredholm := by
  obtain ⟨e, e', h⟩ := exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (p := p) hΦ hΦp hΦB hΦ'B
    hΨ hΨB hΨΦ hΦΨ hAC
  rw [h, ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- **The index of `∂s + A ∂t + C` does not depend on the frame.** For a frame `Φ` with inverse
frame `Ψ`, the operator `∂s + A ∂t + C` on `W^{1,p}(ℝ × S¹, W)` and its reading in the frame,
`∂s + (Ψ A Φ) ∂t + Ψ (C Φ + ∂s Φ + A ∂t Φ)` on `W^{1,p}(ℝ × S¹, V)`, have the same index. -/
theorem index_jetOperator_firstOrderJetCoeff_frame :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
        (W1p W p).subtypeL).index := by
  obtain ⟨e, e', h⟩ := exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (p := p) hΦ hΦp hΦB hΦ'B
    hΨ hΨB hΨΦ hΦΨ hAC
  rw [h, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

end FirstOrder

/-! ### Loops of frames -/

section Loop

variable [CompleteSpace V] {Φ : ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 2 Φ) (hΦp : Periodic Φ 1)
  (hΦi : ∀ t, (Φ t).IsInvertible) {J : ℝ → W →L[ℝ] W} {J₀ : ℝ → V →L[ℝ] V}
  (hJ : ∀ t, (J t).comp (Φ t) = (Φ t).comp (J₀ t)) {S : ℝ × ℝ → W →L[ℝ] W}

omit [CompleteSpace V] in
include hΦi hJ in
/-- **Cylinder operators in a loop of frames.** Reading `∂s + J_t (∂t - S)` in a loop of frames
`Φ_t` intertwining `J₀_t` with `J_t` gives `∂s + J₀_t (∂t - S_Φ)`, with `S_Φ = Φ⁻¹ (S Φ - Φ')` the
trivialized coefficient: the coefficient field of
`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff` for the frame `(s, t) ↦ Φ_t`. -/
theorem firstOrderJetCoeff_frame_loop_eq (z : ℝ × ℝ) :
    firstOrderJetCoeff ((Φ z.2).inverse.comp ((J z.2).comp (Φ z.2)))
        ((Φ z.2).inverse.comp ((-(J z.2).comp (S z)).comp (Φ z.2) +
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ w.2) z (1, 0) +
          (J z.2).comp (fderiv ℝ (fun w : ℝ × ℝ ↦ Φ w.2) z (0, 1)))) =
      firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2)) := by
  have hinv (v : V) : (Φ z.2).inverse (Φ z.2 v) = v := (hΦi z.2).inverse_apply_self v
  -- `Φ⁻¹ J = J₀ Φ⁻¹`, from `J Φ = Φ J₀`.
  have hJ' (w : W) : (Φ z.2).inverse (J z.2 w) = J₀ z.2 ((Φ z.2).inverse w) := by
    conv_lhs => rw [← (hΦi z.2).self_apply_inverse w]
    rw [← ContinuousLinearMap.comp_apply (J z.2), hJ, ContinuousLinearMap.comp_apply, hinv]
  rw [← Function.comp_def Φ Prod.snd, fderiv_comp_snd]
  congr 1 <;> refine ContinuousLinearMap.ext fun v ↦ ?_
  · simp [hJ', hinv]
  · simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', fderiv_eq_smul_deriv, zero_smul, add_zero, one_smul,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg, add_apply, neg_apply, hJ',
      trivializedCoeff_apply, Prod.mk.eta, map_sub, neg_sub]
    abel

include hΦ hΦp hΦi hJ in
/-- In a loop of frames, `∂s + J₀_t (∂t - S_Φ)` is `∂s + J_t (∂t - S)` composed with isomorphisms
on both sides. -/
private theorem exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ∃ (e : Lp W p stripMeasure ≃L[ℝ] Lp V p stripMeasure) (e' : W1p V p ≃L[ℝ] W1p W p),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
          (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp (W1p V p).subtypeL =
        (e : Lp W p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦
              firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
            (W1p W p).subtypeL).comp (e' : W1p V p →L[ℝ] W1p W p)) := by
  have hΨ : ContDiff ℝ 2 fun t ↦ (Φ t).inverse := hΦ.clm_inverse hΦi
  have hΨp : Periodic (fun t ↦ (Φ t).inverse) 1 := fun t ↦ by simp only [hΦp t]
  obtain ⟨B₁, hB₁⟩ :=
    hΦp.exists_forall_norm_le_comp_snd (E := ℝ) one_ne_zero (hΦ.of_le one_le_two)
  obtain ⟨B₂, hB₂⟩ := (hΨp.isBounded_of_continuous one_ne_zero hΨ.continuous).exists_norm_le
  rw [← funext (firstOrderJetCoeff_frame_loop_eq hΦi hJ (S := S))]
  exact exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (hΦ.comp contDiff_snd)
    (fun _ t ↦ hΦp t) (fun z ↦ (hB₁ z).1) (fun z ↦ (hB₁ z).2) (hΨ.comp contDiff_snd)
    (fun z ↦ hB₂ _ (Set.mem_range_self z.2)) (fun z ↦ (hΦi z.2).inverse_comp_self)
    (fun z ↦ (hΦi z.2).self_comp_inverse) hM

include hΦ hΦp hΦi hJ in
/-- **Fredholmness of cylinder operators in a loop of frames.** Let `Φ_t` be a `C²` loop of
invertible maps `V → W` of period one, intertwining loops of operators `J₀_t` on `V` and `J_t` on
`W`. The operator `∂s + J_t (∂t - S(s, t))` on `W^{1,p}(ℝ × S¹, W)` is Fredholm exactly when the
operator `∂s + J₀_t (∂t - S_Φ(s, t))` on `W^{1,p}(ℝ × S¹, V)` is, where
`S_Φ(s, ·) = Φ⁻¹ (S(s, ·) Φ - Φ')` is the trivialization of `S(s, ·)` along `Φ`
(`TauCeti.trivializedCoeff`). -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).IsFredholm := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦi hJ in
/-- **The index of cylinder operators in a loop of frames.** Let `Φ_t` be a `C²` loop of
invertible maps `V → W` of period one, intertwining loops of operators `J₀_t` on `V` and `J_t` on
`W`. The operator `∂s + J_t (∂t - S(s, t))` on `W^{1,p}(ℝ × S¹, W)` and the operator
`∂s + J₀_t (∂t - S_Φ(s, t))` on `W^{1,p}(ℝ × S¹, V)`, where `S_Φ(s, ·) = Φ⁻¹ (S(s, ·) Φ - Φ')` is
the trivialization of `S(s, ·)` along `Φ` (`TauCeti.trivializedCoeff`), have the same index. -/
theorem index_jetOperator_firstOrderJetCoeff_trivializedCoeff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).index := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

include hΦ hΦp hΦi hJ in
/-- **Invertibility of cylinder operators in a loop of frames.** Let `Φ_t` be a `C²` loop of
invertible maps `V → W` of period one, intertwining loops of operators `J₀_t` on `V` and `J_t` on
`W`. The operator `∂s + J_t (∂t - S(s, t))` from `W^{1,p}(ℝ × S¹, W)` to `Lᵖ(ℝ × S¹, W)` is an
isomorphism exactly when the operator `∂s + J₀_t (∂t - S_Φ(s, t))` from `W^{1,p}(ℝ × S¹, V)` to
`Lᵖ(ℝ × S¹, V)` is, where `S_Φ(s, ·) = Φ⁻¹ (S(s, ·) Φ - Φ')` is the trivialization of `S(s, ·)`
along `Φ` (`TauCeti.trivializedCoeff`). -/
theorem isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).IsInvertible ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).IsInvertible := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

end Loop

end TauCeti.CylinderSobolev
