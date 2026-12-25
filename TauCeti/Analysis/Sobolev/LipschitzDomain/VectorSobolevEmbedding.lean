/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The Sobolev inequality for vector-valued functions on bounded Lipschitz domains

The Sobolev inequality `TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomain` concerns elements
of the scalar space `W^{1,p}(Ω)`. This file states it for functions with values in a
finite-dimensional space `F` whose weak derivatives are given along a basis of the domain: if
`1/p⋆ + 1/d = 1/p` with `p⋆ < ∞`, there is a constant `C` with
`‖u‖_{L^{p⋆}(Ω)} ≤ C (‖u‖_{Lᵖ(Ω)} + ∑ⱼ ‖∂_{bⱼ} u‖_{Lᵖ(Ω)})`.

## Main results

* `TauCeti.exists_eLpNorm_le_of_hasWeakLineDerivOn_basis`

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1.
-/

public section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E E' F κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure] {p pstar : ℝ≥0∞}

/-- The pointwise form of `MeasureTheory.eLpNorm_sum_le`. -/
private theorem eLpNorm_fun_sum_le {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {ν : Measure α} [Fintype κ] {f : κ → α → V} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ j, f j x) p ν ≤ ∑ j, eLpNorm (f j) p ν := by
  rw [← Finset.sum_fn]
  exact eLpNorm_sum_le hp

/-- The scalar case of `TauCeti.exists_eLpNorm_le_of_hasWeakLineDerivOn_basis`. -/
private theorem exists_eLpNorm_le_of_hasWeakLineDerivOn_basis_real [Fintype κ] (hp : 1 ≤ p)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (b : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ {u : E → ℝ} {D : κ → E → ℝ}, MemLp u p (μ.restrict Ω) →
      (∀ j, MemLp (D j) p (μ.restrict Ω)) → (∀ j, HasWeakLineDerivOn μ Ω u (D j) (b j)) →
        eLpNorm u pstar (μ.restrict Ω) ≤
          C * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := μ) hpstar hexp hΩ hb
    le_rfl
  -- The weak derivative is `∑ⱼ L j (D j)`, with `L j r = r • b.coord j`.
  let L (j : κ) : ℝ →L[ℝ] E →L[ℝ] ℝ :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E ℝ (b.coord j).toContinuousLinearMap
  let M : ℝ≥0 := 1 + ∑ j, ‖L j‖₊
  refine ⟨C * M, fun {u D} hu hD h => ?_⟩
  have hw : HasWeakFDerivOn μ Ω u (fun x => ∑ j, L j (D j x)) := by
    simpa only [L, ContinuousLinearMap.smulRightL_apply_apply] using
      b.hasWeakFDerivOn_sum_smulRight (IntegrableOn.locallyIntegrableOn (hu.integrable hp)) h
  have hDL := memLp_finsetSum (f := fun j x => L j (D j x)) Finset.univ
    fun j _ => (L j).comp_memLp' (hD j)
  obtain ⟨v, hv, hvg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hDL hw
  calc eLpNorm u pstar (μ.restrict Ω) = eLpNorm (W1p.value v) pstar (μ.restrict Ω) :=
        (eLpNorm_congr_ae hv).symm
    _ ≤ C * ‖v‖ₑ := hC v
    _ ≤ C * (eLpNorm u p (μ.restrict Ω) + ∑ j, ‖L j‖₊ * eLpNorm (D j) p (μ.restrict Ω)) := by
      gcongr
      refine (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hv hvg).trans ?_
      gcongr
      exact (eLpNorm_fun_sum_le hp).trans (Finset.sum_le_sum fun j _ => (L j).eLpNorm_comp_le)
    _ ≤ C * (M * eLpNorm u p (μ.restrict Ω) + ∑ j, M * eLpNorm (D j) p (μ.restrict Ω)) := by
      gcongr with j
      · exact le_mul_of_one_le_left zero_le (by exact_mod_cast le_self_add)
      · exact (Finset.single_le_sum (f := fun j => ‖L j‖₊) (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans le_add_self
    _ = (C * M : ℝ≥0) * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
      rw [← Finset.mul_sum, ← mul_add, ← mul_assoc, ENNReal.coe_mul]

/-- **The Sobolev inequality for vector-valued functions on bounded Lipschitz domains.** Let `Ω` be
a bounded Lipschitz domain in dimension `d`, `1 ≤ p` and `1/p⋆ + 1/d = 1/p` with `p⋆ < ∞`, let `b`
be a basis of the ambient space and `F` a finite-dimensional space. There is a constant `C` with
`‖u‖_{L^{p⋆}(Ω)} ≤ C (‖u‖_{Lᵖ(Ω)} + ∑ⱼ ‖D j‖_{Lᵖ(Ω)})` for every `u ∈ Lᵖ(Ω; F)` with weak
derivatives `D j ∈ Lᵖ(Ω; F)` along the vectors `b j`. -/
theorem exists_eLpNorm_le_of_hasWeakLineDerivOn_basis [Fintype κ] [FiniteDimensional ℝ F]
    (hp : 1 ≤ p) (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set E).IsLipschitzDomain E') (hb : IsBounded (Ω : Set E)) (b : Basis κ ℝ E) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {D : κ → E → F}, MemLp u p (μ.restrict Ω) →
      (∀ j, MemLp (D j) p (μ.restrict Ω)) → (∀ j, HasWeakLineDerivOn μ Ω u (D j) (b j)) →
        eLpNorm u pstar (μ.restrict Ω) ≤
          C * (eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_hasWeakLineDerivOn_basis_real (μ := μ) hp hpstar hexp hΩ
    hb b
  have hps : 1 ≤ pstar := hp.trans (ENNReal.inv_le_inv.1 (hexp ▸ le_self_add))
  let c := finBasis ℝ F
  let φ (i : Fin (finrank ℝ F)) : F →L[ℝ] ℝ := (c.coord i).toContinuousLinearMap
  let M : ℝ≥0 := ∑ i, ‖c i‖₊ * ‖φ i‖₊
  refine ⟨C * M, fun {u D} hu hD h => ?_⟩
  set S := eLpNorm u p (μ.restrict Ω) + ∑ j, eLpNorm (D j) p (μ.restrict Ω)
  have hi (i) : eLpNorm (fun x => φ i (u x) • c i) pstar (μ.restrict Ω) ≤
      ‖c i‖₊ * (C * (‖φ i‖₊ * S)) := by
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (c i)).eLpNorm_comp_le
      (u := fun x => φ i (u x)) (p := pstar) (μ := μ.restrict Ω)
    rw [eNorm_eq_nnNorm, ContinuousLinearMap.nnNorm_toSpanSingleton] at h1
    refine h1.trans ?_
    gcongr
    refine (hC (u := fun x => φ i (u x)) (D := fun j x => φ i (D j x))
      ((φ i).comp_memLp' hu) (fun j => (φ i).comp_memLp' (hD j))
      fun j => (h j).clm_comp (φ i)).trans ?_
    gcongr
    rw [mul_add, Finset.mul_sum]
    gcongr <;> exact (φ i).eLpNorm_comp_le
  have hsum : (∑ i, fun x => φ i (u x) • c i) = u := by
    ext1 x
    rw [Finset.sum_apply]
    exact c.sum_repr (u x)
  calc eLpNorm u pstar (μ.restrict Ω)
      = eLpNorm (∑ i, fun x => φ i (u x) • c i) pstar (μ.restrict Ω) := by rw [hsum]
    _ ≤ ∑ i, eLpNorm (fun x => φ i (u x) • c i) pstar (μ.restrict Ω) := eLpNorm_sum_le hps
    _ ≤ ∑ i, ‖c i‖₊ * (C * (‖φ i‖₊ * S)) := Finset.sum_le_sum fun i _ => hi i
    _ = (C * M : ℝ≥0) * S := by
      push_cast [M]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

end TauCeti
