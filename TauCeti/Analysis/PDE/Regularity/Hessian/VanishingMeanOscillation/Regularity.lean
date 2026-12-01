/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ShiftedSolvability
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Regularity.Hessian.Freezing
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Interior `W^{2,q}` regularity for coefficients of vanishing mean oscillation

Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `0 < λ ≤ Λ`,
neither symmetric nor continuous in general, whose operators `a(x)` have vanishing mean
oscillation, and let `1 < p, q < ∞`. This file proves the interior regularity of strong solutions
of the non-divergence-form equation: if `Ω ⊆ ℝ^{n+1}` is open and `u ∈ W^{2,p}(Ω)` solves

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω`,

with `f`, the value of `u` and its weak gradient `∇u` in `L^q(Ω)`, then `u` lies in `W^{2,q}` on
every open `U` with compact closure in `Ω`: some `v ∈ W^{2,q}(U)` has the value and the weak
Hessian of `u` there
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset`). The
exponents `p` and `q` are unrelated, so the statement improves integrability when `q > p`.
Bounded measurable lower-order terms `⟪b, ∇u⟫ + c u` are covered by moving them into `f`, which
keeps `f` in `L^q(Ω)` because `u` and `∇u` lie there.

This is the interior form of the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation. For coefficients continuous on `Ω` the interior form is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`, which only
gives `W^{2,q}` on small balls, the radius depending on the modulus of continuity of `a`. A
coefficient of vanishing mean oscillation on all of `ℝ^{n+1}` needs no freezing, and the
conclusion holds on every `U` compactly contained in `Ω`.

## The argument

Let `ζ` be a smooth cutoff equal to `1` on the closure of `U`, with compact support `K ⊆ Ω`. The
cutoff `ζ u`, extended by zero (`TauCeti.exists_wkp_value_ae_eq_indicator_mul`), is an element `w`
of `W^{2,p}(ℝ^{n+1})` whose weak Hessian is `ζ D²u + T` on `Ω` and `0` off `Ω`, where
`T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ` is the Leibniz remainder. So `w` solves

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw = 1_{Ω ∩ K} (ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ)` almost everywhere on `ℝ^{n+1}`

(`TauCeti.ae_traceCLM_comp_eq_indicator_of_eqOn`). The right side lies in `L^q(ℝ^{n+1})`, since `a`
is bounded and `u`, `∇u` lie in `L^q(Ω)`, and so does the value `ζ u` of `w`. The whole-space
integrability gain for coefficients of vanishing mean oscillation
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`) places `w` in
`W^{2,q}(ℝ^{n+1})`, and on `U`, where `ζ = 1`, `w` is `u`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16, and the proof of Theorem 9.11 (localizing by a cutoff).
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations 32 (2007), 453–475, Theorem 2.6.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace ContDiff

variable {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **Interior `W^{2,q}` regularity for coefficients of vanishing mean oscillation.** Let
`1 < p, q < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ`, neither symmetric nor continuous in general, whose operators `a(x)` have
vanishing mean oscillation. Let `Ω ⊆ ℝ^{n+1}` be open, and let `u ∈ W^{2,p}(Ω)` solve
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω`, where `f`, the value of `u` and its weak gradient
`∇u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in `L^q(Ω)`. Then on every
open `U` whose closure is compact and contained in `Ω`, `u` lies in `W^{2,q}`: some
`v ∈ W^{2,q}(U)` has the value and the weak Hessian of `u` there.

On the whole space this is
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`; for coefficients continuous on
`Ω` the interior statement is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    (hell : UniformlyEllipticOn univ a lam Lam) {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (huq : MemLp (Wkp.value 2 u) q
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U q 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            IteratedGradient (EuclideanSpace ℝ (Fin (n + 1))) 1)
          =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          Wkp.iteratedGradient 1 u := by
  have hΩm := Omega.isOpen.measurableSet
  -- A cutoff `ζ`, equal to `1` on the closure of `U`, with compact support `K ⊆ Ω`.
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ := hU.exists_contDiff_cutoff Omega.isOpen hUΩ
  set K := tsupport zeta
  have hK : IsCompact K := hcpt
  have hzetaTop : MemLp zeta ∞ volume := hzeta.continuous.memLp_top_of_hasCompactSupport hcpt _
  obtain ⟨w, hwv, hwD, hR⟩ := exists_wkp_value_ae_eq_indicator_mul hp_top hts hzeta hcpt
    subset_rfl u
  -- The equation and the forcing term of `w = ζ u`, with the operators `A(x)` of `a(x)`.
  have hA : AEStronglyMeasurable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable.restrict
  have hG := memLp_indicator_mul_add_traceCLM_comp_leibnizRemainder hK hzeta hzetaTop hA
    (Λ := Lam) (fun x _ => (norm_matrixBilinearForm_eq_norm_toEuclideanCLM (a x)).symm.trans_le
      (matrixBilinearForm_opNorm_le_of_upper_bound _ hell.upper_nonneg
        (hell.upper_bound (mem_univ x)))) u hf huq hgq hR
  have hwq : MemLp (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) q volume :=
    ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      ((hzetaTop.restrict K).fun_mul (huq.mono_measure (Measure.restrict_mono hts le_rfl)))).ae_eq
        hwv.symm
  have htr := ae_traceCLM_comp_eq_indicator_of_eqOn subset_rfl (fun _ _ => rfl)
    ((ae_restrict_iff' hΩm).1 (heq.mono fun x hx => by
      rw [← contraction_apply_eq_traceCLM, contraction_apply, hx])) hwD
  -- The whole-space integrability gain for `w`.
  obtain ⟨v₀, hv₀, -⟩ := exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO hp hp_top hq hq_top
    hvmo hell w hG hwq (htr.mono fun x hx => by
      rw [← contraction_apply, contraction_apply_eq_traceCLM, hx])
  -- On `U`, where `ζ = 1`, the value of `w` is that of `u`.
  have hUK : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ K := fun x hx =>
    subset_tsupport zeta (by
      rw [Function.mem_support, interior_subset (hone (subset_closure hx))]
      exact one_ne_zero)
  have hU' : U ≤ Omega := fun x hx => hts (hUK hx)
  have hval : (Wkp.value 2 v₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae (hv₀.trans hwv), ae_restrict_mem U.isOpen.measurableSet]
      with x h hx
    rw [h, indicator_of_mem (hUK hx), interior_subset (hone (subset_closure hx)), one_mul]
  exact ⟨Wkp.restrictL le_top 2 v₀, (Wkp.value_restrictL_ae le_top 2 v₀).trans hval,
    Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_top hU' 1 hval⟩

end PDE

end TauCeti
