/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p

/-!
# Ranges of operators on `W^{1,p}_0` detected by test sections

Let `U` be an open subset of the plane with a weight `ρ` of bounded geometry, and `2 < p < ∞`. The
test sections are dense in `W^{1,p}_0(U, V)`. So if the values of a first-order expression `N` on
the jets of test sections lie in a closed subset `S` of `Lᵖ`, then so do its values on all jets in
`W^{1,p}_0(U, V)`, as soon as `N` is bounded for the Sobolev norm.

The coefficients of `N` need not be essentially bounded: since the elements of `W^{1,p}_0(U, V)` are
bounded functions, the coefficient of the value may be the sum of a bounded function and a function
in `Lᵖ`. This is the form of the linearization of a quasilinear equation `ξ₁ + A(z, ξ) ξ₂ = 0` at a
solution `ξ` in `W^{1,p}_0`, in which the derivative `ξ₂` is a coefficient.

## Main results

* `TauCeti.ConformalSobolev.mem_of_forall_testSection`: a closed set which contains the values on
  test sections contains all of them.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix B.1, on the Sobolev embedding `W^{1,p} ⊂ C⁰`, and
  Section 3.1, on the linearized operator.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

omit [NormedSpace ℝ W] in
/-- An element of `Lᵖ` which is bounded by the jet of `y ∈ W^{1,p}_0(U, V)` and by a function in
`Lᵖ` times the value of `y` has norm at most a multiple of the norm of `y`. -/
private theorem norm_le_mul_of_ae_norm_le (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {C : ℝ} {w : ℝ × ℝ → ℝ} (hw : MemLp w p (areaMeasure U ρ)) {φ : Lp W p (areaMeasure U ρ)}
    {y : W1p V U ρ p} (h : ∀ᵐ z ∂areaMeasure U ρ,
      ‖φ z‖ ≤ C * ‖(y : Lp (V × V × V) p (areaMeasure U ρ)) z‖ +
        w z * ‖((y : Lp (V × V × V) p (areaMeasure U ρ)) z).1‖) :
    ‖φ‖ ≤ (|C| + ‖hw.toLp w‖ * ‖continuousValue (V := V) p hρ‖) * ‖y‖ := by
  let μ := areaMeasure U ρ
  set e := continuousValue (V := V) p hρ
  have hae : ∀ᵐ z ∂μ, ‖φ z‖ ≤
      ‖(|C| • (y : Lp (V × V × V) p μ)) z‖ + ‖(‖e y‖ • hw.toLp w) z‖ := by
    filter_upwards [h, fst_ae_eq_continuousValue hρ hp hpt y,
      Lp.coeFn_smul |C| (y : Lp (V × V × V) p μ), Lp.coeFn_smul ‖e y‖ (hw.toLp w),
      hw.coeFn_toLp] with z h₁ h₇ h₈ h₉ h₁₀
    rw [h₈, h₉, Pi.smul_apply, Pi.smul_apply, h₁₀,
      norm_smul, norm_smul, norm_norm, Real.norm_eq_abs, abs_abs]
    have h₁₁ : ‖((y : Lp (V × V × V) p μ) z).1‖ ≤ ‖e y‖ := by
      rw [h₇]
      exact (e y).norm_coe_le_norm z
    calc _ ≤ C * ‖(y : Lp (V × V × V) p μ) z‖ + w z * ‖((y : Lp (V × V × V) p μ) z).1‖ := h₁
      _ ≤ |C| * ‖(y : Lp (V × V × V) p μ) z‖ + |w z| * ‖e y‖ := by
          gcongr <;> exact le_abs_self _
      _ = _ := by rw [Real.norm_eq_abs, mul_comm |w z|]
  have h₁ := (Lp.memLp (|C| • (y : Lp (V × V × V) p μ))).norm
  have h₂ := (Lp.memLp (‖e y‖ • hw.toLp w)).norm
  calc ‖φ‖ ≤ ‖h₁.toLp _ + h₂.toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hae, Lp.coeFn_add (h₁.toLp _) (h₂.toLp _), h₁.coeFn_toLp, h₂.coeFn_toLp]
          with z hz h₃ h₄ h₅
        rw [h₃, Pi.add_apply, h₄, h₅]
        exact hz.trans (le_abs_self _)
    _ ≤ ‖h₁.toLp _‖ + ‖h₂.toLp _‖ := norm_add_le _ _
    _ = |C| * ‖y‖ + ‖e y‖ * ‖hw.toLp w‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp,
          eLpNorm_norm _ (Lp.aestronglyMeasurable _),
          eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def, ← Lp.norm_def,
          norm_smul, norm_smul, norm_norm, Real.norm_eq_abs, abs_abs, ← Submodule.norm_coe]
    _ ≤ |C| * ‖y‖ + ‖e‖ * ‖y‖ * ‖hw.toLp w‖ := by gcongr; exact e.le_opNorm y
    _ = _ := by ring

/-- **A closed set which contains the values on test sections contains all values.** Let `ρ` be
a weight of bounded geometry on `U` and `2 < p < ∞`. Let `N z` be linear on jets, with
`‖N z j‖ ≤ C ‖j‖ + w z ‖j₀‖` for the value `j₀` of the jet `j`, where `w` is in `Lᵖ`. Let `S` be a
closed subset of `Lᵖ` which contains the class of `z ↦ N z (j z)` for the orthonormal jet `j` of
every test section. If the class `φ ∈ Lᵖ` is that of `z ↦ N z (x z)` for some
`x ∈ W^{1,p}_0(U, V)`, then `φ ∈ S`. -/
theorem mem_of_forall_testSection (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} {C : ℝ} {w : ℝ × ℝ → ℝ} (hw : MemLp w p (areaMeasure U ρ))
    (hN : ∀ᵐ z ∂areaMeasure U ρ, ∀ j, ‖N z j‖ ≤ C * ‖j‖ + w z * ‖j.1‖)
    {S : Set (Lp W p (areaMeasure U ρ))} (hS : IsClosed S)
    (hNS : ∀ ξ : testSection V U, ∃ ψ ∈ S,
      ψ =ᵐ[areaMeasure U ρ] fun z ↦ N z (orthonormalJet ρ ξ z))
    {φ : Lp W p (areaMeasure U ρ)} {x : W1p V U ρ p}
    (hφ : φ =ᵐ[areaMeasure U ρ] fun z ↦ N z ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) :
    φ ∈ S := by
  let μ := areaMeasure U ρ
  set B : ℝ := |C| + ‖hw.toLp w‖ * ‖continuousValue (V := V) p hρ‖
  refine hS.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  -- Approximate `x` by a test section.
  obtain ⟨ξ, hξ⟩ := Metric.denseRange_iff.1 (denseRange_toW1p p hρ.isWeight) x
    (ε / (B + 1)) (by positivity)
  obtain ⟨ψ, hψS, hψ⟩ := hNS ξ
  refine ⟨ψ, hψS, ?_⟩
  set y : W1p V U ρ p := x - toW1p p hρ.isWeight ξ
  have hy : ‖y‖ < ε / (B + 1) := by rwa [← dist_eq_norm]
  rw [dist_eq_norm]
  refine (norm_le_mul_of_ae_norm_le hρ hp hpt hw (C := C) (y := y) ?_).trans_lt ?_
  · -- The difference is bounded by the jet of `y` and by `w` times its value.
    filter_upwards [hN, hφ, hψ, Lp.coeFn_sub φ ψ, coeFn_jetLp p hρ.isWeight ξ,
      Lp.coeFn_sub (x : Lp (V × V × V) p μ) (jetLp p hρ.isWeight ξ)] with z h₁ h₂ h₃ h₄ h₅ h₆
    have hyz : (y : Lp (V × V × V) p μ) z =
        (x : Lp (V × V × V) p μ) z - orthonormalJet ρ ξ z := by
      rw [← h₅, AddSubgroupClass.coe_sub, coe_toW1p]
      exact h₆
    rw [h₄, Pi.sub_apply, h₂, h₃, ← map_sub, ← hyz]
    exact h₁ _
  · calc B * ‖y‖ ≤ (B + 1) * ‖y‖ := by gcongr; linarith
      _ < (B + 1) * (ε / (B + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ (by positivity)

end TauCeti.ConformalSobolev
