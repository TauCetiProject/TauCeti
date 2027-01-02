/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.W1p
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ConstNearInfinity
import TauCeti.Analysis.Sobolev.Strip.Frame
import TauCeti.Analysis.Sobolev.Strip.Parametrix
import TauCeti.Analysis.Sobolev.Strip.Rellich
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Truncation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.UniformLimitApprox
import TauCeti.Geometry.Symplectic.JHolomorphic.StripSobolev.W1p
import TauCeti.Geometry.Symplectic.Lagrangian.AdaptedFrame
import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Tube

/-!
# Cauchy--Riemann operators of tame structures on the strip are Fredholm on `W^{1,p}`

Let `(V, ω)` be a finite-dimensional symplectic vector space and `L₀`, `L₁` transverse Lagrangian
subspaces. This file proves that the operator

`∂s + J(s, t) ∂t + C(s, t) : W^{1,p}_L(ℝ × [0, 1], V) → Lᵖ(ℝ × [0, 1], V)`

on the sections of the strip with boundary values in `L₀` and `L₁` is Fredholm for `2 ≤ p < ∞`
(`TauCeti.StripSobolev.isFredholm_jetOperator_firstOrderJetCoeff_comp_subtypeL_of_tames`). Here `J`
is a continuous family of almost complex structures tamed by `ω`, converging uniformly to structures
`J₋` and `J₊` compatible with `ω` as `s → ∓∞`, and `C` is essentially bounded and tends to zero at
both ends. No regularity of `J` beyond continuity is needed, no convergence of its derivatives, and
no relation between the norm of `V` and the metrics of the structures. The linearizations of the
Cauchy--Riemann equation along holomorphic strips have this form when the boundary conditions are
constant, as for affine Lagrangians or after a trivialization, and the structures at the ends are
independent of `t` and compatible with `ω`.

## The proof

* **The models.** At each end the operator is close to `∂s + J± ∂t`, which is an isomorphism, by
  `TauCeti.StripSobolev.isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL_of_compatible`.
* **The frame.** The coefficient of `∂t` varies, while a parametrix can be spliced from the inverses
  of the models only if all operators have the same principal part. The frames
  `Φ_K(t) = P(t) - K P(t) J₋` of
  `TauCeti.SymplecticForm.Compatible.exists_contDiff_forall_isInvertible_sub_comp` preserve the
  boundary conditions and carry `J₋` to `K`. Read in the frames `Φ_{J(s, t)}(t)`, the operator would
  have the coefficient `J₋` of `∂t`. Since `J` is only continuous, the frames are taken along a `C²`
  family `κ` of linear maps close to `J` and equal to `J±` for `|s|` large
  (`TauCeti.exists_contDiff_forall_norm_sub_lt_of_tendstoUniformly`).
* **The parametrix.** In the frames `Φ_{κ(s, t)}(t)` the coefficient of `∂t` differs from `J₋` by a
  term which is small on the whole strip, and the zeroth-order term converges to those of the models
  read in their frames. An operator with these properties is Fredholm by
  `TauCeti.StripSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL` and Rellich's
  theorem `TauCeti.StripSobolev.isCompactOperator_restrictValue_comp_subtypeL`. The bound for the
  small term depends on the models only, so `κ` can be chosen afterwards.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix C (Fredholm theory of real linear Cauchy--Riemann operators with totally real
  boundary conditions).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the parametrix from the operators at the ends).
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513--547.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

/-! ### The frames along a family of complex structures -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The frame `P(t) - K P(t) J₀`. -/
private def frameAt (P : ℝ → V →L[ℝ] V) (J₀ : V →L[ℝ] V) (q : (V →L[ℝ] V) × ℝ) : V →L[ℝ] V :=
  P q.2 - q.1 ∘L P q.2 ∘L J₀

private theorem frameAt_def (P : ℝ → V →L[ℝ] V) (J₀ : V →L[ℝ] V) (q : (V →L[ℝ] V) × ℝ) :
    frameAt P J₀ q = P q.2 - q.1 ∘L P q.2 ∘L J₀ :=
  rfl

variable {P : ℝ → V →L[ℝ] V} {J₀ : V →L[ℝ] V}

private theorem contDiff_frameAt (hP : ContDiff ℝ 2 P) : ContDiff ℝ 2 (frameAt P J₀) :=
  (hP.comp contDiff_snd).sub
    (contDiff_fst.clm_comp ((hP.comp contDiff_snd).clm_comp contDiff_const))

/-- The frame field `(s, t) ↦ P(τ(t)) - κ(s, τ(t)) P(τ(t)) J₀`. -/
private def frameField (P : ℝ → V →L[ℝ] V) (J₀ : V →L[ℝ] V) (τ : ℝ → ℝ)
    (κ : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) : V →L[ℝ] V :=
  frameAt P J₀ (κ (z.1, τ z.2), τ z.2)

private theorem frameField_def (P : ℝ → V →L[ℝ] V) (J₀ : V →L[ℝ] V) (τ : ℝ → ℝ)
    (κ : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    frameField P J₀ τ κ z = frameAt P J₀ (κ (z.1, τ z.2), τ z.2) :=
  rfl

/-- The conditions under which `frameField P J₀ τ κ` is a frame that preserves the boundary
conditions `L₀` and `L₁`, and is bounded with its derivative and its inverse. -/
private structure IsAdapted (P : ℝ → V →L[ℝ] V) (J₀ : V →L[ℝ] V) (τ : ℝ → ℝ)
    (L₀ L₁ : Submodule ℝ V) (κ : ℝ × ℝ → V →L[ℝ] V) (eneg epos : V →L[ℝ] V) (R : ℝ) : Prop where
  contDiff_P : ContDiff ℝ 2 P
  P_zero : ∀ v ∈ L₀, P 0 v = v ∧ P 0 (J₀ v) = 0
  P_one : ∀ v ∈ L₁, P 1 v = v ∧ P 1 (J₀ v) = 0
  contDiff_τ : ContDiff ℝ 2 τ
  τ_eq : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t
  exists_τ_eq : ∃ c d, (∀ t ≤ -R, τ t = c) ∧ ∀ t, R ≤ t → τ t = d
  contDiff : ContDiff ℝ 2 κ
  nonneg : 0 ≤ R
  eq_neg : ∀ s ≤ -R, ∀ t, κ (s, t) = eneg
  eq_pos : ∀ s, R ≤ s → ∀ t, κ (s, t) = epos
  isInvertible : ∀ z, (frameField P J₀ τ κ z).IsInvertible

namespace IsAdapted

variable {τ : ℝ → ℝ} {L₀ L₁ : Submodule ℝ V} {κ : ℝ × ℝ → V →L[ℝ] V} {eneg epos : V →L[ℝ] V}
  {R : ℝ}

private theorem contDiff_frameField (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) :
    ContDiff ℝ 2 (frameField P J₀ τ κ) :=
  have hτ : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ τ z.2 := h.contDiff_τ.comp contDiff_snd
  (contDiff_frameAt h.contDiff_P).comp ((h.contDiff.comp (contDiff_fst.prodMk hτ)).prodMk hτ)

private theorem contDiff_inverse [CompleteSpace V] (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) :
    ContDiff ℝ 2 fun z ↦ (frameField P J₀ τ κ z).inverse :=
  h.contDiff_frameField.clm_inverse h.isInvertible

private theorem exists_bounds [CompleteSpace V] (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) :
    ∃ B B' D : ℝ, (∀ z, ‖frameField P J₀ τ κ z‖ ≤ B) ∧
      (∀ z, ‖fderiv ℝ (frameField P J₀ τ κ) z‖ ≤ B') ∧
        ∀ z, ‖(frameField P J₀ τ κ z).inverse‖ ≤ D := by
  obtain ⟨c, d, hc, hd⟩ := h.exists_τ_eq
  have key := exists_mem_Icc_prod_Icc_eq_and_fderiv_eq h.nonneg h.eq_neg h.eq_pos hc hd
    (frameAt P J₀)
  have hK := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
    (isCompact_Icc (a := -(R + 1)) (b := R + 1))
  obtain ⟨B, hB⟩ := hK.exists_forall_norm_le_of_forall_exists_eq
    h.contDiff_frameField.continuous.continuousOn fun z ↦ (key z).imp fun _ hz ↦ ⟨hz.1, hz.2.1⟩
  obtain ⟨B', hB'⟩ := hK.exists_forall_norm_le_of_forall_exists_eq
    (h.contDiff_frameField.continuous_fderiv two_ne_zero).continuousOn
    fun z ↦ (key z).imp fun _ hz ↦ ⟨hz.1, hz.2.2⟩
  obtain ⟨D, hD⟩ := hK.exists_forall_norm_le_of_forall_exists_eq
    h.contDiff_inverse.continuous.continuousOn
    fun z ↦ (key z).imp fun _ hz ↦ ⟨hz.1, congrArg ContinuousLinearMap.inverse hz.2.1⟩
  exact ⟨B, B', D, hB, hB', hD⟩

/-- The family `κ`, read along `τ`, is bounded. -/
private theorem exists_forall_norm_le (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) :
    ∃ B : ℝ, ∀ z : ℝ × ℝ, ‖κ (z.1, τ z.2)‖ ≤ B := by
  obtain ⟨c, d, hc, hd⟩ := h.exists_τ_eq
  refine (isCompact_Icc.prod isCompact_Icc).exists_forall_norm_le_of_forall_exists_eq
    (h.contDiff.continuous.comp (continuous_fst.prodMk
      (h.contDiff_τ.continuous.comp continuous_snd))).continuousOn fun z ↦
      (exists_mem_Icc_prod_Icc_eq_and_fderiv_eq h.nonneg h.eq_neg h.eq_pos hc hd Prod.fst
        z).imp fun _ hz ↦ ⟨hz.1, hz.2.1⟩

/-- A continuous family at bounded distance from `κ` is essentially bounded on the strip. -/
private theorem memLp_of_norm_sub_lt
    (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {c : ℝ}
    (hκA : ∀ z, ‖κ z - A z‖ < c) : MemLp A ∞ stripMeasure := by
  obtain ⟨B, hB⟩ := h.exists_forall_norm_le
  refine memLp_top_of_bound hA.aestronglyMeasurable (c + B) (ae_mem_openStrip.mono fun z hz ↦ ?_)
  have h₁ := hB z
  rw [h.τ_eq _ (Ioo_subset_Icc_self hz.2)] at h₁
  linarith [norm_le_norm_add_norm_sub (κ z) (A z), hκA z]

/-- Far out on the negative end the frames are those of the limit. -/
private theorem eventuallyEq_neg (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) {z : ℝ × ℝ}
    (hz : z.1 < -R) : frameField P J₀ τ κ =ᶠ[𝓝 z] frameField P J₀ τ fun _ ↦ eneg := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
  rw [frameField_def, h.eq_neg w.1 (le_of_lt hw), frameField_def]

/-- Far out on the positive end the frames are those of the limit. -/
private theorem eventuallyEq_pos (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) {z : ℝ × ℝ}
    (hz : R < z.1) : frameField P J₀ τ κ =ᶠ[𝓝 z] frameField P J₀ τ fun _ ↦ epos := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
  rw [frameField_def, h.eq_pos w.1 (le_of_lt hw), frameField_def]

private theorem frameField_zero_apply (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) (s : ℝ) {v : V}
    (hv : v ∈ L₀) : frameField P J₀ τ κ (s, 0) v = v := by
  simp [frameField_def, frameAt_def, h.τ_eq 0 (by simp), h.P_zero v hv]

private theorem frameField_one_apply (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R) (s : ℝ) {v : V}
    (hv : v ∈ L₁) : frameField P J₀ τ κ (s, 1) v = v := by
  simp [frameField_def, frameAt_def, h.τ_eq 1 (by simp), h.P_one v hv]

/-- Read in an adapted frame, a first-order operator with essentially bounded coefficient field has
an essentially bounded coefficient field. -/
private theorem memLp_frame [CompleteSpace V] (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R)
    {A C : ℝ × ℝ → V →L[ℝ] V}
    (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure) :
    MemLp (fun z ↦ firstOrderJetCoeff
      ((frameField P J₀ τ κ z).inverse.comp ((A z).comp (frameField P J₀ τ κ z)))
      ((frameField P J₀ τ κ z).inverse.comp ((C z).comp (frameField P J₀ τ κ z) +
        fderiv ℝ (frameField P J₀ τ κ) z (1, 0) +
          (A z).comp (fderiv ℝ (frameField P J₀ τ κ) z (0, 1))))) ∞ stripMeasure := by
  obtain ⟨B, B', D, hB, hB', hD⟩ := h.exists_bounds
  exact memLp_firstOrderJetCoeff_frame (h.contDiff_frameField.of_le one_le_two) hB hB'
    (memLp_top_of_bound h.contDiff_inverse.continuous.aestronglyMeasurable D (ae_of_all _ hD))
    (fun z ↦ (h.isInvertible z).inverse_comp_self) hAC

/-- Read in an adapted frame, a first-order operator on the sections with boundary values in `L₀`
and `L₁` is the operator composed with isomorphisms on both sides. -/
private theorem exists_eq_comp [CompleteSpace V] (h : IsAdapted P J₀ τ L₀ L₁ κ eneg epos R)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A C : ℝ × ℝ → V →L[ℝ] V}
    (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure) :
    ∃ (e : Lp V p stripMeasure ≃L[ℝ] Lp V p stripMeasure) (e' : W1p L₀ L₁ p ≃L[ℝ] W1p L₀ L₁ p),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff
          ((frameField P J₀ τ κ z).inverse.comp ((A z).comp (frameField P J₀ τ κ z)))
          ((frameField P J₀ τ κ z).inverse.comp ((C z).comp (frameField P J₀ τ κ z) +
            fderiv ℝ (frameField P J₀ τ κ) z (1, 0) +
              (A z).comp (fderiv ℝ (frameField P J₀ τ κ) z (0, 1))))).comp
          (W1p L₀ L₁ p).subtypeL =
        (e : Lp V p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
            (W1p L₀ L₁ p).subtypeL).comp (e' : W1p L₀ L₁ p →L[ℝ] W1p L₀ L₁ p)) := by
  obtain ⟨B, B', D, hB, hB', hD⟩ := h.exists_bounds
  have hinv {z : ℝ × ℝ} {v : V} (hv : frameField P J₀ τ κ z v = v) :
      (frameField P J₀ τ κ z).inverse v = v := by
    conv_lhs => rw [← hv]
    exact (h.isInvertible z).inverse_apply_self v
  refine exists_jetOperator_firstOrderJetCoeff_frame_eq_comp h.contDiff_frameField
    (fun ξ hξ ↦ frame_mem_testSection_of_mapsTo h.contDiff_frameField (fun s v hv ↦ ?_)
      (fun s v hv ↦ ?_) hξ) hB hB' h.contDiff_inverse
    (fun ξ hξ ↦ frame_mem_testSection_of_mapsTo h.contDiff_inverse (fun s v hv ↦ ?_)
      (fun s v hv ↦ ?_) hξ) hD (fun z ↦ (h.isInvertible z).inverse_comp_self)
    (fun z ↦ (h.isInvertible z).self_comp_inverse) hAC
  · rwa [h.frameField_zero_apply s hv]
  · rwa [h.frameField_one_apply s hv]
  · rwa [hinv (h.frameField_zero_apply s hv)]
  · rwa [hinv (h.frameField_one_apply s hv)]

end IsAdapted

end Frame

/-! ### The Fredholm property -/

section Fredholm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {L₀ L₁ : Submodule ℝ V} {J₀ : AlmostComplexStructure V}

/-- An almost complex structure as a continuous linear map. -/
private abbrev opL (J : AlmostComplexStructure V) : V →L[ℝ] V :=
  J.toLinearMap.toContinuousLinearMap

/-- The zeroth-order term of the operator `∂s + A ∂t + C` read in the frame `Φ`. -/
private def frameZeroOrder (Φ : ℝ × ℝ → V →L[ℝ] V) (A C : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    V →L[ℝ] V :=
  (Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) + (A z).comp (fderiv ℝ Φ z (0, 1)))

omit [FiniteDimensional ℝ V] in
private theorem frameZeroOrder_def (Φ : ℝ × ℝ → V →L[ℝ] V) (A C : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    frameZeroOrder Φ A C z = (Φ z).inverse.comp
      ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) + (A z).comp (fderiv ℝ Φ z (0, 1))) :=
  rfl

omit [FiniteDimensional ℝ V] in
/-- If the coefficient field of the operator `∂s + A ∂t + C` read in the frame `Φ` is essentially
bounded, then so is its zeroth-order term. -/
private theorem memLp_frameZeroOrder {Φ A C : ℝ × ℝ → V →L[ℝ] V}
    (h : MemLp (fun z ↦ firstOrderJetCoeff ((Φ z).inverse.comp ((A z).comp (Φ z)))
      ((Φ z).inverse.comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
        (A z).comp (fderiv ℝ Φ z (0, 1))))) ∞ stripMeasure) :
    MemLp (frameZeroOrder Φ A C) ∞ stripMeasure :=
  (h.clm_comp ∞ (memLp_top_const (ContinuousLinearMap.inl ℝ V (V × V)))).ae_eq <|
    ae_of_all _ fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [frameZeroOrder_def]

omit [FiniteDimensional ℝ V] in
/-- If the frames `Φ` and `Φe` agree near `z`, the zeroth-order terms of `∂s + A ∂t + C` and of
`∂s + Ae ∂t` read in them differ by the difference of the coefficients. -/
private theorem norm_frameZeroOrder_sub_le {Φ Φe A C : ℝ × ℝ → V →L[ℝ] V} {Ae : V →L[ℝ] V}
    {z : ℝ × ℝ} (h : Φ =ᶠ[𝓝 z] Φe) {B B' D : ℝ} (hB : ‖Φ z‖ ≤ B) (hB' : ‖fderiv ℝ Φ z‖ ≤ B')
    (hD : ‖(Φ z).inverse‖ ≤ D) :
    ‖frameZeroOrder Φ A C z - frameZeroOrder Φe (fun _ ↦ Ae) 0 z‖ ≤
      D * (‖C z‖ * B + ‖A z - Ae‖ * B') := by
  rw [frameZeroOrder_def, frameZeroOrder_def, ← h.eq_of_nhds, ← h.fderiv_eq]
  have hD₀ := (norm_nonneg _).trans hD
  calc _ ≤ ‖(Φ z).inverse‖ * (‖C z - 0‖ * ‖Φ z‖ + ‖A z - Ae‖ * ‖fderiv ℝ Φ z‖) :=
        norm_frame_zerothOrder_sub_le _ _ _ _ _ _ _
    _ ≤ D * (‖C z‖ * B + ‖A z - Ae‖ * B') := by
        rw [sub_zero]
        gcongr

/-- **Frames for all tame structures.** For `J₀` compatible with `ω` and `L₀`, `L₁` Lagrangian there
are a path `P` and a cutoff `τ` of the time variable with which the frame of every constant tame
structure is adapted to the boundary conditions. -/
private theorem exists_forall_isAdapted (hJ₀ : ω.Compatible J₀) (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) :
    ∃ (P : ℝ → V →L[ℝ] V) (τ : ℝ → ℝ), (∀ t, τ t ∈ Icc (-1 : ℝ) 2) ∧
      ∀ K : AlmostComplexStructure V, ω.Tames K →
        (∀ t, (frameAt P (opL J₀) (opL K, t)).IsInvertible) ∧
          IsAdapted P (opL J₀) τ L₀ L₁ (fun _ ↦ opL K) (opL K) (opL K) 2 := by
  obtain ⟨P, hP, hP₀, hP₁, hPi⟩ := hJ₀.exists_contDiff_forall_isInvertible_sub_comp hL₀ hL₁
  have hPf (K : AlmostComplexStructure V) (hK : ω.Tames K) (t : ℝ) :
      (frameAt P (opL J₀) (opL K, t)).IsInvertible := by
    rw [frameAt_def]
    exact hPi t K hK
  obtain ⟨τ, hτ, hτm, hτ₀, hτ₁, hτid⟩ := exists_contDiff_monotone_truncation
    (a := 0) (b := 1) (c := -1) (d := 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨P, τ, fun t ↦ ⟨?_, ?_⟩, fun K hK ↦ ⟨hPf K hK, hP 2, hP₀, hP₁,
    hτ.of_le (WithTop.coe_le_coe.2 le_top), hτid, ⟨-1, 2, fun t ht ↦ hτ₀ t (by linarith), hτ₁⟩,
    contDiff_const, zero_le_two, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun z ↦ by rw [frameField_def]; exact hPf K hK _⟩⟩
  · rw [← hτ₀ (min t (-1)) (min_le_right _ _)]
    exact hτm (min_le_left _ _)
  · rw [← hτ₁ (max t 2) (le_max_right _ _)]
    exact hτm (le_max_left _ _)

variable {P : ℝ → V →L[ℝ] V} {τ : ℝ → ℝ} {Je Jneg Jpos : AlmostComplexStructure V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- In the frame of `K`, the structure `K` is `J₀`. -/
private theorem inverse_comp_comp_frameAt {K : AlmostComplexStructure V} {t : ℝ}
    (h : (frameAt P (opL J₀) (opL K, t)).IsInvertible) :
    (frameAt P (opL J₀) (opL K, t)).inverse ∘L opL K ∘L frameAt P (opL J₀) (opL K, t) =
      opL J₀ := by
  have hK : opL K ∘L frameAt P (opL J₀) (opL K, t) = frameAt P (opL J₀) (opL K, t) ∘L opL J₀ := by
    -- The frame is twice the complex-linear part of `P t`.
    have hlin := (isComplexLinear_complexLinearPart J₀.square_neg K.square_neg
      (P t).toLinearMap).smul (2 : ℝ)
    rw [complexLinearPart_def, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hlin
    ext v
    simpa [frameAt_def] using (hlin.apply v).symm
  rw [hK, ← ContinuousLinearMap.comp_assoc, h.inverse_comp_self, ContinuousLinearMap.id_comp]

/-- The coefficient field of the operator `∂s + Je ∂t` of a constant structure, read in the frame of
`Je`. Its coefficient of `∂t` is `J₀`. -/
private def endModel (P : ℝ → V →L[ℝ] V) (J₀ : AlmostComplexStructure V) (τ : ℝ → ℝ)
    (Je : AlmostComplexStructure V) (z : ℝ × ℝ) : V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (opL J₀)
    (frameZeroOrder (frameField P (opL J₀) τ fun _ ↦ opL Je) (fun _ ↦ opL Je) 0 z)

private theorem endModel_def (P : ℝ → V →L[ℝ] V) (J₀ : AlmostComplexStructure V) (τ : ℝ → ℝ)
    (Je : AlmostComplexStructure V) (z : ℝ × ℝ) :
    endModel P J₀ τ Je z = firstOrderJetCoeff (opL J₀)
      (frameZeroOrder (frameField P (opL J₀) τ fun _ ↦ opL Je) (fun _ ↦ opL Je) 0 z) :=
  rfl

/-- **The models at the ends.** The operator `∂s + Je ∂t` of a constant compatible structure, read
in its frame, has the coefficient `J₀` of `∂t`, is essentially bounded, and is an isomorphism. -/
private theorem isInvertible_model (hJe : ω.Compatible Je) (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) (hp : 2 ≤ p) (hpt : p ≠ ∞) {R : ℝ}
    (h : IsAdapted P (opL J₀) τ L₀ L₁ (fun _ ↦ opL Je) (opL Je) (opL Je) R) :
    MemLp (endModel P J₀ τ Je) ∞ stripMeasure ∧
      ((jetOperator p stripMeasure (endModel P J₀ τ Je)).comp
        (W1p L₀ L₁ p).subtypeL).IsInvertible := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hAC : MemLp (fun _ : ℝ × ℝ ↦ firstOrderJetCoeff (opL Je) 0) ∞ stripMeasure :=
    memLp_top_const _
  have hM := h.memLp_frame hAC
  obtain ⟨e, e', he⟩ := h.exists_eq_comp (p := p) hAC
  have hcoeff (z : ℝ × ℝ) : (frameField P (opL J₀) τ (fun _ ↦ opL Je) z).inverse.comp
      ((opL Je).comp (frameField P (opL J₀) τ (fun _ ↦ opL Je) z)) = opL J₀ := by
    have hz := h.isInvertible z
    rw [frameField_def] at hz ⊢
    exact inverse_comp_comp_frameAt hz
  simp only [hcoeff] at hM he
  -- The coefficient field that the change of frame produced is the model.
  have hmodel : endModel P J₀ τ Je = fun z ↦ firstOrderJetCoeff (opL J₀)
      ((frameField P (opL J₀) τ (fun _ ↦ opL Je) z).inverse.comp
        ((0 : V →L[ℝ] V).comp (frameField P (opL J₀) τ (fun _ ↦ opL Je) z) +
          fderiv ℝ (frameField P (opL J₀) τ fun _ ↦ opL Je) z (1, 0) +
            (opL Je).comp (fderiv ℝ (frameField P (opL J₀) τ fun _ ↦ opL Je) z (0, 1)))) :=
    funext fun z ↦ by rw [endModel_def, frameZeroOrder_def, Pi.zero_apply]
  rw [hmodel]
  refine ⟨hM, ?_⟩
  have hinv := isInvertible_jetOperator_cauchyRiemannJetCoeff_comp_subtypeL_of_compatible
    hJe hL₀ hL₁ hL hp hpt
  rw [cauchyRiemannJetCoeff_def] at hinv
  rw [he]
  exact ContinuousLinearMap.isInvertible_equiv_comp.2
    (ContinuousLinearMap.isInvertible_comp_equiv.2 hinv)

variable {J : ℝ × ℝ → AlmostComplexStructure V}

/-- **The frame along a nearby smooth family.** Let `J` be a continuous family of tame structures
converging to `Jneg` and `Jpos` at the ends. For every `ε > 0` there is an adapted frame field equal
to the frames of `Jneg` and `Jpos` far out in which `J` differs from `J₀` by less than `ε`. -/
private theorem exists_isAdapted_forall_norm_lt (hJ₀ : ω.Tames J₀)
    (hJc : Continuous fun z ↦ opL (J z)) (hJ : ∀ z, ω.Tames (J z)) (hJneg : ω.Tames Jneg)
    (hJpos : ω.Tames Jpos)
    (hneg : TendstoUniformly (fun s t ↦ opL (J (s, t))) (fun _ ↦ opL Jneg) atBot)
    (hpos : TendstoUniformly (fun s t ↦ opL (J (s, t))) (fun _ ↦ opL Jpos) atTop)
    (hτ : ∀ t, τ t ∈ Icc (-1 : ℝ) 2)
    (hP : ∀ K : AlmostComplexStructure V, ω.Tames K →
      (∀ t, (frameAt P (opL J₀) (opL K, t)).IsInvertible) ∧
        IsAdapted P (opL J₀) τ L₀ L₁ (fun _ ↦ opL K) (opL K) (opL K) 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ R, IsAdapted P (opL J₀) τ L₀ L₁ κ (opL Jneg) (opL Jpos) R ∧
      (∀ z, ‖κ z - opL (J z)‖ < 1) ∧
      ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖(frameField P (opL J₀) τ κ z).inverse.comp
        ((opL (J z)).comp (frameField P (opL J₀) τ κ z)) - opL J₀‖ < ε := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have h₀ := (hP J₀ hJ₀).2
  have hΦ := (contDiff_frameAt (J₀ := opL J₀) h₀.contDiff_P).continuous
  -- The pairs of a time and a structure `K` for which the frame of `K` is invertible and carries
  -- `A` to a map near `J₀` form an open set.
  let S : Set (ℝ × (V →L[ℝ] V) × (V →L[ℝ] V)) :=
    {q | (frameAt P (opL J₀) (q.2.2, q.1)).IsInvertible}
  let G : ℝ × (V →L[ℝ] V) × (V →L[ℝ] V) → V →L[ℝ] V := fun q ↦
    (frameAt P (opL J₀) (q.2.2, q.1)).inverse.comp (q.2.1.comp (frameAt P (opL J₀) (q.2.2, q.1)))
  have hF : Continuous fun q : ℝ × (V →L[ℝ] V) × (V →L[ℝ] V) ↦ frameAt P (opL J₀) (q.2.2, q.1) :=
    hΦ.comp (by fun_prop)
  have hS : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hF
  have hG : ContinuousOn G S := fun q hq ↦ ContinuousAt.continuousWithinAt <|
    (ContinuousAt.comp (f := fun q : ℝ × (V →L[ℝ] V) × (V →L[ℝ] V) ↦
      frameAt P (opL J₀) (q.2.2, q.1)) (hq.contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt
        hF.continuousAt).clm_comp (continuous_snd.fst.continuousAt.clm_comp hF.continuousAt)
  have hmem (K : AlmostComplexStructure V) (hK : ω.Tames K) (t : ℝ) :
      (t, opL K, opL K) ∈ S ∩ G ⁻¹' ball (opL J₀) ε :=
    ⟨(hP K hK).1 t, by simpa [G, inverse_comp_comp_frameAt ((hP K hK).1 t)] using hε⟩
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen_of_tendstoUniformlyOn
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) hJc.continuousOn hneg.tendstoUniformlyOn
    hpos.tendstoUniformlyOn (hG.isOpen_inter_preimage hS isOpen_ball)
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)) (fun t _ s x _ ↦ hmem _ (hJ (s, x)) t)
    (fun t _ _ _ ↦ hmem _ hJneg t) fun t _ _ _ ↦ hmem _ hJpos t
  obtain ⟨κ, hκ, hκJ, R, hR, hκneg, hκpos⟩ := exists_contDiff_forall_norm_sub_lt_of_tendstoUniformly
    (n := 2) hJc contDiff_const contDiff_const hneg hpos (lt_min hδ one_pos)
  have hκU (z : ℝ × ℝ) : (τ z.2, opL (J (z.1, τ z.2)), κ (z.1, τ z.2)) ∈
      S ∩ G ⁻¹' ball (opL J₀) ε :=
    hδU _ (hτ _) _ _ (hτ _) _ (by
      rw [dist_eq_norm]
      exact (hκJ _).trans_le (min_le_left _ _))
  obtain ⟨c, d, hc, hd⟩ := h₀.exists_τ_eq
  refine ⟨κ, max R 2, ⟨h₀.contDiff_P, h₀.P_zero, h₀.P_one, h₀.contDiff_τ, h₀.τ_eq,
    ⟨c, d, fun t ht ↦ hc t (by linarith [le_max_right R 2]),
      fun t ht ↦ hd t ((le_max_right _ _).trans ht)⟩, hκ, hR.trans (le_max_left _ _),
    fun s hs ↦ hκneg s (by linarith [le_max_left R 2]),
    fun s hs ↦ hκpos s ((le_max_left _ _).trans hs), fun z ↦ ?_⟩,
    fun z ↦ (hκJ z).trans_le (min_le_right _ _), fun z hz ↦ ?_⟩
  · simpa only [S, mem_ofPred_eq, frameField_def] using (hκU z).1
  · have h := (hκU z).2
    rw [mem_preimage, mem_ball, dist_eq_norm] at h
    simpa only [G, frameField_def, h₀.τ_eq z.2 hz] using h

omit [FiniteDimensional ℝ V] in
/-- **The end asymptotics.** Let the sets `S R` shrink to an end as `R` grows. If the frames `Φ` and
`Φe` agree near the points of `S R₀`, and `C` tends to zero and `A` to `Ae` along the sets `S R`,
then `∂s + A ∂t + C` and `∂s + Ae ∂t`, read in the frames, have asymptotic zeroth-order terms. -/
private theorem forall_exists_ae_norm_sub_le {Φ Φe A C : ℝ × ℝ → V →L[ℝ] V} {Ae A₀ : V →L[ℝ] V}
    {B B' D : ℝ} (hB : ∀ z, ‖Φ z‖ ≤ B) (hB' : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
    (hD : ∀ z, ‖(Φ z).inverse‖ ≤ D) {S : ℝ → Set (ℝ × ℝ)} (hS : Antitone S) {R₀ : ℝ}
    (hΦ : ∀ z ∈ S R₀, Φ =ᶠ[𝓝 z] Φe)
    (hC : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z ∈ S R → ‖C z‖ ≤ ε)
    (hA : ∀ ε > 0, ∃ R, ∀ z ∈ S R, ‖A z - Ae‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᵐ z ∂stripMeasure, z ∈ S R → ‖firstOrderJetCoeff A₀ (frameZeroOrder Φ A C z) -
      firstOrderJetCoeff A₀ (frameZeroOrder Φe (fun _ ↦ Ae) 0 z)‖ ≤ ε := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hB'₀ : 0 ≤ B' := (norm_nonneg (fderiv ℝ Φ 0)).trans (hB' 0)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hη : 0 < ε / (D * (B + B') + 1) := by positivity
  obtain ⟨R₁, h₁⟩ := hC _ hη
  obtain ⟨R₂, h₂⟩ := hA _ hη
  refine ⟨max R₀ (max R₁ R₂), h₁.mono fun z hz hzS ↦ ?_⟩
  refine (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans <|
    (norm_frameZeroOrder_sub_le (hΦ z (hS (le_max_left _ _) hzS)) (hB z) (hB' z) (hD z)).trans ?_
  have hz₁ := hz (hS ((le_max_left _ _).trans (le_max_right _ _)) hzS)
  have hz₂ := h₂ z (hS ((le_max_right _ _).trans (le_max_right _ _)) hzS)
  calc D * (‖C z‖ * B + ‖A z - Ae‖ * B')
      ≤ D * (ε / (D * (B + B') + 1) * B + ε / (D * (B + B') + 1) * B') := by gcongr
    _ = D * (B + B') * (ε / (D * (B + B') + 1)) := by ring
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- The Fredholm property for a family of tame structures on the whole plane. -/
private theorem isFredholm_of_continuous (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁)
    (hL : Disjoint L₀ L₁) (hp : 2 ≤ p) (hpt : p ≠ ∞) (hJc : Continuous fun z ↦ opL (J z))
    (hJ : ∀ z, ω.Tames (J z))
    (hJneg : ω.Compatible Jneg) (hJpos : ω.Compatible Jpos)
    (hneg : TendstoUniformly (fun s t ↦ opL (J (s, t))) (fun _ ↦ opL Jneg) atBot)
    (hpos : TendstoUniformly (fun s t ↦ opL (J (s, t))) (fun _ ↦ opL Jpos) atTop)
    {C : ℝ × ℝ → V →L[ℝ] V} (hC : MemLp C ∞ stripMeasure)
    (hCneg : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖C z‖ ≤ ε)
    (hCpos : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖C z‖ ≤ ε) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (opL (J z)) (C z)).comp
      (W1p L₀ L₁ p).subtypeL).IsFredholm := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hstrip : ∀ᵐ z ∂stripMeasure, z.2 ∈ Icc (0 : ℝ) 1 :=
    ae_mem_openStrip.mono fun z hz ↦ Ioo_subset_Icc_self hz.2
  obtain ⟨P, τ, hτ, hP⟩ := exists_forall_isAdapted hJneg hL₀ hL₁
  obtain ⟨hMneg, hDneg⟩ := isInvertible_model (p := p) hJneg hL₀ hL₁ hL hp hpt
    (hP _ hJneg.tames).2
  obtain ⟨hMpos, hDpos⟩ := isInvertible_model (p := p) hJpos hL₀ hL₁ hL hp hpt
    (hP _ hJpos.tames).2
  obtain ⟨ε, hε, hfred⟩ := exists_pos_forall_isFredholm_jetOperator_comp_subtypeL
    (isCompactOperator_restrictValue_comp_subtypeL (fun _ ↦ contDiff_one_of_mem_testSection) hpt)
    hMneg hMpos hDneg hDpos
  obtain ⟨κ, R, h, hκJ, hκε⟩ := exists_isAdapted_forall_norm_lt hJneg.tames hJc hJ
    hJneg.tames hJpos.tames hneg hpos hτ hP hε
  obtain ⟨B, B', D, hB, hB', hD⟩ := h.exists_bounds
  have hAC := memLp_top_firstOrderJetCoeff (h.memLp_of_norm_sub_lt hJc hκJ) hC
  have hM := h.memLp_frame hAC
  obtain ⟨e, e', he⟩ := h.exists_eq_comp (p := p) hAC
  rw [← ContinuousLinearMap.isFredholm_comp_equiv (f := e'),
    ← ContinuousLinearMap.isFredholm_equiv_comp (f' := e), ← he]
  -- Read in the frames, the zeroth-order term is `frameZeroOrder`, and the coefficient of `∂t`
  -- differs from `J₀` by less than `ε`.
  set Z := frameZeroOrder (frameField P (opL Jneg) τ κ) (fun z ↦ opL (J z)) C
  have hM₀ := memLp_top_firstOrderJetCoeff (memLp_top_const (opL Jneg)) (memLp_frameZeroOrder hM)
  refine hfred _ _ hM (hM.sub hM₀) (ae_of_all _ fun z a b ↦ ?_) (ae_of_all _ fun z a b ↦ ?_)
    (fun ε' hε' ↦ ?_) (fun ε' hε' ↦ ?_) (hstrip.mono fun z hz ↦ ?_)
  · simp only [Pi.sub_apply, sub_apply, sub_sub_cancel, endModel_def, firstOrderJetCoeff_apply,
      map_zero]
  · simp only [Pi.sub_apply, sub_apply, sub_sub_cancel, endModel_def, firstOrderJetCoeff_apply,
      map_zero]
  · simp only [Pi.sub_apply, sub_sub_cancel, endModel_def]
    exact forall_exists_ae_norm_sub_le
      (S := fun R ↦ {z | z.1 < -R}) hB hB' hD (fun a b hab z (hz : z.1 < -b) ↦
        hz.trans_le (neg_le_neg hab)) (fun z hz ↦ h.eventuallyEq_neg hz) hCneg
      (fun η hη ↦ ((hneg.tendstoUniformlyOn (s := univ)).exists_forall_dist_lt_atBot hη).imp
        fun R hR z (hz : z.1 < -R) ↦ by
          simpa [dist_eq_norm'] using (hR z.1 hz z.2 (mem_univ _)).le) hε'
  · simp only [Pi.sub_apply, sub_sub_cancel, endModel_def]
    exact forall_exists_ae_norm_sub_le
      (S := fun R ↦ {z | R < z.1}) hB hB' hD (fun a b hab z (hz : b < z.1) ↦
        hab.trans_lt hz) (fun z hz ↦ h.eventuallyEq_pos hz) hCpos
      (fun η hη ↦ ((hpos.tendstoUniformlyOn (s := univ)).exists_forall_dist_lt_atTop hη).imp
        fun R hR z (hz : R < z.1) ↦ by
          simpa [dist_eq_norm'] using (hR z.1 hz z.2 (mem_univ _)).le) hε'
  · refine (norm_firstOrderJetCoeff_sub_le _ _ _ _).trans ?_
    have := (hκε z hz).le
    simpa [Z, frameZeroOrder_def] using this

/-- **Cauchy--Riemann operators of tame structures on the strip are Fredholm on `W^{1,p}`.** Let
`L₀` and `L₁` be transverse Lagrangian subspaces and `2 ≤ p < ∞`. Let `J` be a continuous family of
almost complex structures on the closed strip `ℝ × [0, 1]`, tamed by `ω`, that converges to
structures `Jneg` and `Jpos` compatible with `ω` as `s → -∞` and `s → ∞`, uniformly in `t`. Let `C`
be an essentially bounded family of linear maps that tends to zero at both ends. Then
`∂s + J ∂t + C` is a Fredholm operator from the `W^{1,p}` sections of the strip with boundary values
in `L₀` and `L₁` to `Lᵖ`. -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_comp_subtypeL_of_tames (hL₀ : ω.IsLagrangian L₀)
    (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (fun z ↦ (J z).toLinearMap.toContinuousLinearMap) (univ ×ˢ Icc 0 1))
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ω.Tames (J z))
    (hJneg : ω.Compatible Jneg) (hJpos : ω.Compatible Jpos)
    (hneg : TendstoUniformlyOn (fun s t ↦ (J (s, t)).toLinearMap.toContinuousLinearMap)
      (fun _ ↦ Jneg.toLinearMap.toContinuousLinearMap) atBot (Icc 0 1))
    (hpos : TendstoUniformlyOn (fun s t ↦ (J (s, t)).toLinearMap.toContinuousLinearMap)
      (fun _ ↦ Jpos.toLinearMap.toContinuousLinearMap) atTop (Icc 0 1))
    {C : ℝ × ℝ → V →L[ℝ] V} (hC : MemLp C ∞ stripMeasure)
    (hCneg : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖C z‖ ≤ ε)
    (hCpos : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖C z‖ ≤ ε) :
    ((jetOperator p stripMeasure fun z ↦
      firstOrderJetCoeff (J z).toLinearMap.toContinuousLinearMap (C z)).comp
        (W1p L₀ L₁ p).subtypeL).IsFredholm := by
  let c : ℝ → ℝ := fun t ↦ projIcc 0 1 zero_le_one t
  have hc (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).property
  have hcid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hcc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have h := isFredholm_of_continuous (p := p) (J := fun z ↦ J (z.1, c z.2)) hL₀ hL₁ hL hp hpt
    (hJc.comp_continuous (continuous_fst.prodMk (hcc.comp continuous_snd))
      fun z ↦ ⟨mem_univ _, hc _⟩) (fun z ↦ hJ _ ⟨mem_univ _, hc _⟩) hJneg hJpos
    (Metric.tendstoUniformly_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hneg ε hε).mono fun s hs t ↦ hs _ (hc t))
    (Metric.tendstoUniformly_iff.2 fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.1 hpos ε hε).mono fun s hs t ↦ hs _ (hc t)) hC hCneg hCpos
  rwa [jetOperator_congr_ae (M' := fun z ↦
    firstOrderJetCoeff (J z).toLinearMap.toContinuousLinearMap (C z))] at h
  filter_upwards [ae_mem_openStrip] with z hz
  simp only [hcid z.2 (Ioo_subset_Icc_self hz.2)]

end Fredholm

end TauCeti.StripSobolev
