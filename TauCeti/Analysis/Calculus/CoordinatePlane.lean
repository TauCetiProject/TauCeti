/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Calculus on affine coordinate planes

For an injective index map `e : κ → ι` and a point `p` of `ℝ^ι`, the map
`y ↦ p + Function.ExtendByZero.linearMap ℝ ℝ e y` parametrises the affine coordinate plane through
`p` spanned by the coordinate directions `e i`. This file records its elementary calculus.

* It is a closed embedding (`TauCeti.isClosedEmbedding_add_extendByZero`), so compactly supported
  functions on `ℝ^ι` restrict to compactly supported functions on the plane.
* The derivative of a restriction to the plane in the coordinate direction `i` is the partial
  derivative `∂_{e i}` of the function (`TauCeti.fderiv_comp_add_extendByZero_apply_single`).
* **Stokes' theorem on a coordinate plane**: a partial derivative `∂_{e i}` of a compactly supported
  `C¹` function, in a direction of the plane, is integrable over the plane
  (`TauCeti.integrable_fderiv_add_extendByZero_apply_single`) and integrates to zero
  (`TauCeti.integral_fderiv_add_extendByZero_apply_single_eq_zero`).
* **Stokes' theorem on a coordinate cube**: for a finset `s` of coordinates and `i ∈ s`, the
  integral of `∂ᵢ g` over the cube `p + [-1, 1]^s` is the difference of the integrals of `g` over
  its two faces `p ± eᵢ + [-1, 1]^{s.erase i}` orthogonal to `eᵢ`
  (`TauCeti.integral_Icc_fderiv_add_extendByZero_apply_single`). Splitting off the coordinate `i`
  (`MeasurableEquiv.piSplitAt`) reduces it to the fundamental theorem of calculus in `i` and
  Fubini's theorem.
-/

public section

namespace TauCeti

open Filter Function MeasureTheory Set Topology

variable {ι κ : Type*} {e : κ → ι}

/-- The parametrisation `y ↦ p + y` of an affine coordinate plane of `ℝ^ι`, with `ℝ^κ` included
by extension by zero along an injective index map, is a closed embedding. -/
theorem isClosedEmbedding_add_extendByZero [Finite ι] (he : Injective e) (p : ι → ℝ) :
    IsClosedEmbedding fun y : κ → ℝ ↦ p + ExtendByZero.linearMap ℝ ℝ e y :=
  have := Finite.of_injective e he
  (Homeomorph.addLeft p).isClosedEmbedding.comp <| LinearMap.isClosedEmbedding_of_injective <|
    LinearMap.ker_eq_bot.2 (extend_injective he _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function restricted to the affine coordinate plane `p + ℝ^κ`, in the
direction of the coordinate `i`, is its partial derivative `∂_{e i}`. -/
theorem fderiv_comp_add_extendByZero_apply_single [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {g : (ι → ℝ) → V} (he : Injective e) (p : ι → ℝ) (i : κ) {y : κ → ℝ}
    (hg : DifferentiableAt ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y)) :
    fderiv ℝ (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y)) y (Pi.single i 1) =
      fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set E := LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ e)
  have hg' : DifferentiableAt ℝ g (p + E y) := by
    rwa [LinearMap.coe_toContinuousLinearMap']
  have h : HasFDerivAt (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y))
      ((fderiv ℝ g (p + E y)).comp E) y :=
    hg'.hasFDerivAt.comp y (E.hasFDerivAt.const_add p)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp only [E, LinearMap.coe_toContinuousLinearMap', ExtendByZero.linearMap_single ℝ he]

variable [Fintype ι] [Fintype κ] {g : (ι → ℝ) → V}

/-- The restriction of a compactly supported `C¹` function to an affine coordinate plane is a
compactly supported `C¹` function on the plane. -/
private theorem contDiff_and_hasCompactSupport_comp_add_extendByZero (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) :
    ContDiff ℝ 1 (fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y)) ∧
      HasCompactSupport fun y : κ → ℝ ↦ g (p + ExtendByZero.linearMap ℝ ℝ e y) :=
  ⟨hg.comp (contDiff_const.add
    (LinearMap.coe_toContinuousLinearMap' (ExtendByZero.linearMap ℝ ℝ e) ▸
      (LinearMap.toContinuousLinearMap (ExtendByZero.linearMap ℝ ℝ e)).contDiff)),
    hgc.comp_isClosedEmbedding (isClosedEmbedding_add_extendByZero he p)⟩

/-- A partial derivative `∂_{e i}` of a compactly supported `C¹` function, in a direction of the
affine coordinate plane `p + ℝ^κ`, is integrable over the plane. -/
theorem integrable_fderiv_add_extendByZero_apply_single [DecidableEq ι] (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) (i : κ) :
    Integrable fun y : κ → ℝ ↦
      fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) := by
  classical
  obtain ⟨hh, hhc⟩ := contDiff_and_hasCompactSupport_comp_add_extendByZero hg hgc he p
  refine (integrable_fderiv_apply_of_hasCompactSupport hh hhc (Pi.single i 1)).congr
    (Eventually.of_forall fun y ↦ ?_)
  exact fderiv_comp_add_extendByZero_apply_single he p i (hg.differentiable one_ne_zero _)

/-- **Stokes' theorem on a coordinate plane**: a partial derivative `∂_{e i}` of a compactly
supported `C¹` function, in a direction of the affine coordinate plane `p + ℝ^κ`, integrates to
zero over the plane. -/
theorem integral_fderiv_add_extendByZero_apply_single_eq_zero [DecidableEq ι] (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (he : Injective e) (p : ι → ℝ) (i : κ) :
    ∫ y : κ → ℝ, fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ e y) (Pi.single (e i) 1) = 0 := by
  classical
  obtain ⟨hh, hhc⟩ := contDiff_and_hasCompactSupport_comp_add_extendByZero hg hgc he p
  rw [← integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume) hh hhc (Pi.single i 1)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    (fderiv_comp_add_extendByZero_apply_single he p i (hg.differentiable one_ne_zero _)).symm)

section Cube

variable [DecidableEq ι]

/-- The coordinates of `s.erase i` are the coordinates of `s` other than `i`. -/
private def finsetEraseEquiv (s : Finset ι) {i : ι} (hi : i ∈ s) :
    (s.erase i) ≃ {j : s // j ≠ (⟨i, hi⟩ : s)} where
  toFun x := ⟨⟨x, Finset.mem_of_mem_erase x.property⟩, fun h ↦
    Finset.ne_of_mem_erase x.property (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val, Finset.mem_erase.2 ⟨fun h ↦ j.property (Subtype.ext h), j.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Splitting off the coordinate `i ∈ s` of `ℝ^s`: the point with coordinate `r` at `i` and
coordinates `z` on `s.erase i`. -/
private noncomputable def finsetEraseProdEquiv (s : Finset ι) {i : ι} (hi : i ∈ s) :
    ℝ × ((s.erase i) → ℝ) ≃ᵐ (s → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finsetEraseEquiv s hi))).trans
    (MeasurableEquiv.piSplitAt (⟨i, hi⟩ : s) fun _ ↦ ℝ).symm

omit [Fintype ι] in
private theorem finsetEraseProdEquiv_apply (s : Finset ι) {i : ι} (hi : i ∈ s) (r : ℝ)
    (z : (s.erase i) → ℝ) (j : s) :
    finsetEraseProdEquiv s hi (r, z) j =
      if h : (j : ι) = i then r else z ⟨j, Finset.mem_erase.2 ⟨h, j.property⟩⟩ := by
  unfold finsetEraseProdEquiv
  split_ifs with h
  · obtain rfl : j = ⟨i, hi⟩ := Subtype.ext h
    simp [MeasurableEquiv.prodCongr]
  · have hj : j ≠ ⟨i, hi⟩ := fun h' ↦ h (congrArg Subtype.val h')
    simp [MeasurableEquiv.piSplitAt_symm_apply_ne _ _ j hj, MeasurableEquiv.prodCongr,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, finsetEraseEquiv]

omit [Fintype ι] in
private theorem measurePreserving_finsetEraseProdEquiv (s : Finset ι) {i : ι} (hi : i ∈ s) :
    MeasurePreserving (finsetEraseProdEquiv s hi) := by
  have h : MeasurePreserving (Prod.map (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finsetEraseEquiv s hi))) :=
    (MeasurePreserving.id volume).prod (volume_measurePreserving_piCongrLeft _ _)
  have h' := (measurePreserving_piSplitAt (fun _ : s ↦ (volume : Measure ℝ)) ⟨i, hi⟩).symm
  rw [← volume_pi, ← volume_pi, ← Measure.volume_eq_prod] at h'
  exact h.trans h'

omit [Fintype ι] in
/-- In the splitting off the coordinate `i ∈ s`, the point of the coordinate plane `p + ℝ^s`
with coordinate `r` at `i` and coordinates `z` on `s.erase i` is `p + z + r eᵢ`. -/
private theorem add_extendByZero_finsetEraseProdEquiv (p : ι → ℝ) (s : Finset ι) {i : ι}
    (hi : i ∈ s) (x : ℝ × ((s.erase i) → ℝ)) :
    p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) (finsetEraseProdEquiv s hi x) =
      p + ExtendByZero.linearMap ℝ ℝ ((↑) : s.erase i → ι) x.2 + x.1 • Pi.single i 1 := by
  obtain ⟨r, z⟩ := x
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ExtendByZero.linearMap_apply]
  by_cases hk : k = i
  · subst hk
    rw [Function.extend_val_apply (by simpa using hi), Function.extend_val_apply' (by simp)]
    simp [finsetEraseProdEquiv_apply]
  · by_cases hks : k ∈ s
    · rw [Function.extend_val_apply (by simpa using hks),
        Function.extend_val_apply (by simpa using Finset.mem_erase.2 ⟨hk, hks⟩)]
      simp [finsetEraseProdEquiv_apply, hk]
    · rw [Function.extend_val_apply' (by simpa using hks),
        Function.extend_val_apply' (by simp [hks])]
      simp [hk]

omit [Fintype ι] in
/-- The splitting off the coordinate `i ∈ s` identifies the cube `[-1, 1]^s` with
`[-1, 1]^{s.erase i} × [-1, 1]`. -/
private theorem finsetEraseProdEquiv_preimage_Icc (s : Finset ι) {i : ι} (hi : i ∈ s) :
    finsetEraseProdEquiv s hi ⁻¹' Icc (-1) 1 = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  ext ⟨r, z⟩
  simp only [mem_preimage, mem_prod, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply,
    finsetEraseProdEquiv_apply]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨?_, ?_⟩, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa using h₁ ⟨i, hi⟩
    · simpa using h₂ ⟨i, hi⟩
    · simpa [Finset.ne_of_mem_erase j.property] using h₁ ⟨j, Finset.mem_of_mem_erase j.property⟩
    · simpa [Finset.ne_of_mem_erase j.property] using h₂ ⟨j, Finset.mem_of_mem_erase j.property⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> split_ifs
    exacts [h₁, h₃ _, h₂, h₄ _]

variable [CompleteSpace V]

/-- **Stokes' theorem on a coordinate cube**: the integral of a partial derivative `∂ᵢ g` of a
`C¹` function over the cube `p + [-1, 1]^s`, in a direction `i ∈ s` of the cube, is the
difference of the integrals of `g` over the two faces `p ± eᵢ + [-1, 1]^{s.erase i}` of the cube
orthogonal to `eᵢ`. -/
theorem integral_Icc_fderiv_add_extendByZero_apply_single (hg : ContDiff ℝ 1 g) (p : ι → ℝ)
    {s : Finset ι} {i : ι} (hi : i ∈ s) :
    ∫ y in Icc (-1 : s → ℝ) 1,
        fderiv ℝ g (p + ExtendByZero.linearMap ℝ ℝ ((↑) : s → ι) y) (Pi.single i 1) =
      ∫ z in Icc (-1 : s.erase i → ℝ) 1,
        (g (p + Pi.single i 1 + ExtendByZero.linearMap ℝ ℝ ((↑) : s.erase i → ι) z) -
          g (p - Pi.single i 1 + ExtendByZero.linearMap ℝ ℝ ((↑) : s.erase i → ι) z)) := by
  set E := ExtendByZero.linearMap ℝ ℝ ((↑) : s.erase i → ι)
  set v : ι → ℝ := Pi.single i 1
  have hcont : Continuous fun x : ι → ℝ ↦ fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hE : Continuous fun z : s.erase i → ℝ ↦ E z :=
    LinearMap.continuous_of_finiteDimensional _
  -- Along the coordinate `i`, the fundamental theorem of calculus integrates `∂ᵢ g`.
  have hline : ∀ q : ι → ℝ, ∫ r in Icc (-1 : ℝ) 1, fderiv ℝ g (q + r • v) v =
      g (q + v) - g (q - v) := by
    intro q
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ g (q + r • v))]
    · simp [sub_eq_add_neg]
    · intro r _
      have h := ((hg.differentiable one_ne_zero) (q + r • v)).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const v).const_add q)
      simpa [Function.comp_def] using h
    · exact Continuous.intervalIntegrable
        (hcont.comp (continuous_const.add (continuous_id.smul continuous_const))) _ _
  rw [← (measurePreserving_finsetEraseProdEquiv s hi).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _), finsetEraseProdEquiv_preimage_Icc]
  simp_rw [add_extendByZero_finsetEraseProdEquiv]
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod]
  · refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    refine (hline (p + E z)).trans ?_
    rw [add_right_comm, add_sub_right_comm]
  · refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    exact (hcont.comp ((continuous_const.add (hE.comp continuous_fst)).add
      (continuous_snd.smul continuous_const))).continuousOn

end Cube

end TauCeti
