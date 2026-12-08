/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral

/-!
# Bounds on the original spectral-integral domain

An everywhere-defined spectral integral has a nonnegative uniform action bound.
The entire linear map is built from the original partial action, and its graph
equals the original graph before applying the closed graph theorem.

## References

* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

open Filter

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An everywhere-defined spectral integral admits a nonnegative uniform bound
on its original domain, including the zero Hilbert space. -/
theorem exists_norm_spectralIntegral_le_of_domain_eq_top (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (hfull : (P.spectralIntegral f hf).domain = ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : (P.spectralIntegral f hf).domain,
      ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖ := by
  let T := P.spectralIntegral f hf
  have hx (x : H) : x ∈ T.domain := by
    rw [hfull]
    exact Submodule.mem_top
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => T ⟨x, hx x⟩
      map_add' := fun x y => by
        have hxy : (⟨x + y, hx (x + y)⟩ : T.domain) =
            (⟨x, hx x⟩ : T.domain) + ⟨y, hx y⟩ := Subtype.ext rfl
        rw [hxy]
        exact T.map_add _ _
      map_smul' := fun a x => by
        have hax : (⟨a • x, hx (a • x)⟩ : T.domain) =
            a • (⟨x, hx x⟩ : T.domain) := Subtype.ext rfl
        rw [hax]
        exact T.map_smul _ _ }
  have hgraph : L.graph = T.graph := by
    ext z
    rw [LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · intro hz
      exact ⟨⟨z.1, hx z.1⟩, rfl, hz.symm⟩
    · rintro ⟨x, hx₁, hTx⟩
      have hrep : (⟨z.1, hx z.1⟩ : T.domain) = x := Subtype.ext hx₁.symm
      calc
        z.2 = T x := hTx.symm
        _ = L z.1 := congrArg T hrep.symm
  have hclosed : IsClosed (L.graph : Set (H × H)) := by
    rw [hgraph]
    exact P.isClosed_spectralIntegral hf
  let C := ContinuousLinearMap.ofIsClosedGraph hclosed
  refine ⟨‖C‖, norm_nonneg C, ?_⟩
  intro x
  have hCx : C (x : H) = T x := congrArg T (Subtype.ext rfl)
  simpa only [hCx] using C.le_opNorm (x : H)

/-- A null norm superlevel identifies the original partial operator with its bounded truncation.
The real threshold may be negative. -/
theorem spectralIntegral_eq_integral_truncate_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0) :
    P.spectralIntegral f hf =
      (P.integral (BoundedBorelFunction.truncate f hf M)).toPMap ⊤ := by
  have hae : ∀ᶠ t in P.ae, ‖f t‖ ≤ M := by
    simpa only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] using
      (P.proj_eq_zero_iff_compl_mem_ae _ _).1 hnull
  have heq : f =ᶠ[P.ae] BoundedBorelFunction.truncate f hf M := by
    filter_upwards [hae] with t ht
    simp only [BoundedBorelFunction.truncate_apply, Set.indicator_of_mem ht]
  exact (P.spectralIntegral_congr_ae hf
    (BoundedBorelFunction.truncate f hf M).measurable heq).trans
      (P.spectralIntegral_coe_boundedBorelFunction _)

/-- A null norm superlevel makes the original maximal domain entire. -/
theorem spectralIntegral_domain_eq_top_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0) :
    (P.spectralIntegral f hf).domain = ⊤ := by
  rw [P.spectralIntegral_eq_integral_truncate_of_proj_norm_gt_eq_zero hf M hnull,
    LinearMap.toPMap_domain]

/-- A null norm superlevel gives the uniform action bound on the original domain,
including a negative threshold and the zero Hilbert space. -/
theorem norm_spectralIntegral_le_of_proj_norm_gt_eq_zero
    (P : ProjValMeasure X H) {f : X → ℂ} (hf : Measurable f) (M : ℝ)
    (hnull : P.proj {t | M < ‖f t‖} (measurableSet_lt measurable_const hf.norm) = 0)
    (x : (P.spectralIntegral f hf).domain) :
    ‖P.spectralIntegral f hf x‖ ≤ M * ‖(x : H)‖ := by
  by_cases hM : 0 ≤ M
  · let g := BoundedBorelFunction.truncate f hf M
    have heq := P.spectralIntegral_eq_integral_truncate_of_proj_norm_gt_eq_zero hf M hnull
    have haction : P.spectralIntegral f hf x = P.integral g (x : H) := by
      have hmem : (x : H) ∈ ((P.integral g).toPMap ⊤).domain := by
        rw [LinearMap.toPMap_domain]
        exact Submodule.mem_top
      have hval := LinearPMap.ext_iff.mp heq
      simpa only [LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe] using
        hval.2 (x := (x : H)) (hf := x.property) (hg := hmem)
    rw [haction]
    exact (P.integral g).le_opNorm (x : H) |>.trans
      (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le P.integral g).trans
          (BoundedBorelFunction.norm_truncate_le hf hM)) (norm_nonneg _))
  · have hneg : M < 0 := lt_of_not_ge hM
    have hset : {t | M < ‖f t‖} = Set.univ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hneg.trans_le (norm_nonneg _)
    have hid : (ContinuousLinearMap.id ℂ H : H →L[ℂ] H) = 0 := by
      simpa only [hset, P.proj_univ] using hnull
    have hz (y : H) : y = 0 := by
      have hy := congrArg (fun C : H →L[ℂ] H => C y) hid
      simpa using hy
    simp only [hz (P.spectralIntegral f hf x), hz (x : H), norm_zero, mul_zero, le_refl]

end TauCeti.ProjValMeasure
