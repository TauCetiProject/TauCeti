/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Topology.Algebra.Module.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Trace
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Localizing a second-derivative estimate to an open patch

Let `Ω` and `U` be open subsets of a finite-dimensional real inner product space, and let
`u ∈ W^{2,p}(Ω)` vanish on `∂Ω ∩ U`, in the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ`
compactly supported in `U`, and be a strong solution of the non-divergence-form equation

`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω ∩ U`.

A local estimate of `D²u` on `Ω ∩ K`, for a set `K ⊆ U`, should only involve what happens on
`Ω ∩ U`: the restriction of `u` to `Ω ∩ U` lies in `W^{2,p}(Ω ∩ U)`, still vanishes on `∂Ω ∩ U`
(`TauCeti.W1p.exists_w1p0_value_ae_eq_mul_restrictL`), and solves the same equation on its whole
domain. So an estimate

`‖D²v‖_{Lᵖ(Ω ∩ U ∩ K)} ≤ C (‖g‖ + ‖∇v‖ + ‖v‖)`, norms on `Ω ∩ U`,

for the solutions `v ∈ W^{2,p}(Ω ∩ U)` of the equation on the domain `Ω ∩ U` gives

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω ∩ U)} + ‖∇u‖_{Lᵖ(Ω ∩ U)} + ‖u‖_{Lᵖ(Ω ∩ U)})`

with the same constant (`TauCeti.lpNorm_iteratedGradient_inter_le_of_forall_inf`). Neither the
equation nor the data `f` are controlled outside `U`.

The hypothesis `f ∈ Lᵖ(Ω ∩ U)` is automatic when `A`, `b` and `c` are measurable and bounded on
`Ω ∩ U`: the operator `u ↦ tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` maps `W^{2,p}(Ω)` into `Lᵖ(s)` for every
`s ⊆ Ω` on which its coefficients are measurable and bounded
(`TauCeti.memLp_of_ae_traceCLM_comp_add_inner_add_mul_eq`).
-/

public section

noncomputable section

open _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff RealInnerProductSpace

namespace TauCeti

open Wkp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {Omega U : Opens F}

/-- **The equation forces `f ∈ Lᵖ`.** Let `s ⊆ Ω`, and let `A`, `b` and `c` be measurable on `s`
with `‖A‖ ≤ Λ`, `‖b‖ ≤ β` and `|c| ≤ γ` almost everywhere there. If `u ∈ W^{2,p}(Ω)` solves
`tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `s`, then `f ∈ Lᵖ(s)`. -/
theorem memLp_of_ae_traceCLM_comp_add_inner_add_mul_eq {s : Set F} (hs : s ⊆ Omega)
    {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ} {Λ β γ : ℝ}
    (hA : AEStronglyMeasurable A (mu.restrict s)) (hAΛ : ∀ᵐ x ∂mu.restrict s, ‖A x‖ ≤ Λ)
    (hb : AEStronglyMeasurable b (mu.restrict s)) (hbβ : ∀ᵐ x ∂mu.restrict s, ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict s)) (hcγ : ∀ᵐ x ∂mu.restrict s, |c x| ≤ γ)
    (u : Wkp mu Omega p 2) {f : F → ℝ}
    (heq : ∀ᵐ x ∂mu.restrict s,
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫ + c x * value 2 u x = f x) :
    MemLp f p (mu.restrict s) := by
  have hsub : mu.restrict s ≤ mu.restrict (Omega : Set F) := Measure.restrict_mono hs le_rfl
  have hD := (Lp.memLp (iteratedGradient 1 u)).mono_measure hsub
  obtain ⟨g, hg, -⟩ := exists_lp_traceCLM_comp_le (K := univ) hA (hAΛ.mono fun _ h _ => h)
    (hD.toLp _) (.of_forall fun x hx => (hx (mem_univ x)).elim)
  refine ((Lp.memLp g).add (memLp_inner_add_mul_and_lpNorm_le Fact.out hb hbβ hc hcγ
    ((Lp.memLp (iteratedGradient 0 (lowerOrder 1 u))).mono_measure hsub)
    ((Lp.memLp (value 2 u)).mono_measure hsub)).1).ae_eq ?_
  filter_upwards [hg, hD.coeFn_toLp, heq] with x h1 h2 h3
  rw [Pi.add_apply, h1, h2, ← add_assoc, h3]

/-- **Localizing a second-derivative estimate to an open patch.** Let `K ⊆ U`, and suppose that,
with a constant `C`, the estimate `‖D²v‖_{Lᵖ(Ω ∩ U ∩ K)} ≤ C (‖g‖ + ‖∇v‖ + ‖v‖)`, with the norms on
the right those of `Lᵖ(Ω ∩ U)`, holds for every `v ∈ W^{2,p}(Ω ∩ U)` with
`ψ v ∈ W^{1,p}_0(Ω ∩ U)` for every smooth `ψ` compactly supported in `U` and solving
`tr (A ∘ D²v) + ⟪b, ∇v⟫ + c v = g ∈ Lᵖ(Ω ∩ U)` almost everywhere on `Ω ∩ U`. Then every
`u ∈ W^{2,p}(Ω)` with `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U` and
solving `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost everywhere on `Ω ∩ U`, with `f ∈ Lᵖ(Ω ∩ U)`,
satisfies

`‖D²u‖_{Lᵖ(Ω ∩ K)} ≤ C (‖f‖_{Lᵖ(Ω ∩ U)} + ‖∇u‖_{Lᵖ(Ω ∩ U)} + ‖u‖_{Lᵖ(Ω ∩ U)})`. -/
theorem lpNorm_iteratedGradient_inter_le_of_forall_inf {K : Set F} (hKU : K ⊆ U)
    {A : F → F →L[ℝ] F} {b : F → F} {c : F → ℝ} {C : ℝ}
    (hest : ∀ (v : Wkp mu (Omega ⊓ U) p 2) (g : Lp ℝ p (mu.restrict (Omega ⊓ U : Opens F))),
      (∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ∃ w : W1p0 mu (Omega ⊓ U) p, W1p.value (w : W1p mu (Omega ⊓ U) p)
          =ᵐ[mu.restrict (Omega ⊓ U : Opens F)] fun x => ψ x * value 2 v x) →
      (∀ᵐ x ∂mu.restrict (Omega ⊓ U : Opens F),
        traceCLM ℝ F (A x ∘L iteratedGradient 1 v x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 v) x⟫ + c x * value 2 v x = g x) →
      lpNorm (iteratedGradient 1 v) p (mu.restrict ((Omega ⊓ U : Opens F) ∩ K)) ≤
        C * (‖g‖ + ‖iteratedGradient 0 (lowerOrder 1 v)‖ + ‖value 2 v‖))
    (u : Wkp mu Omega p 2) {f : F → ℝ} (hf : MemLp f p (mu.restrict ((Omega : Set F) ∩ U)))
    (hu0 : ∀ ψ : F → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 mu Omega p, W1p.value (v : W1p mu Omega p)
        =ᵐ[mu.restrict (Omega : Set F)] fun x => ψ x * value 2 u x)
    (heq : ∀ᵐ x ∂mu.restrict ((Omega : Set F) ∩ U),
      traceCLM ℝ F (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫ + c x * value 2 u x = f x) :
    lpNorm (iteratedGradient 1 u) p (mu.restrict ((Omega : Set F) ∩ K)) ≤
      C * (lpNorm f p (mu.restrict ((Omega : Set F) ∩ U)) +
        lpNorm (iteratedGradient 0 (lowerOrder 1 u)) p (mu.restrict ((Omega : Set F) ∩ U)) +
        lpNorm (value 2 u) p (mu.restrict ((Omega : Set F) ∩ U))) := by
  rw [← Opens.coe_inf] at hf heq ⊢
  -- The restriction of `u` has the weak derivatives of `u` on `Ω ∩ U`.
  have hD := iteratedGradient_restrictL_ae (inf_le_left : Omega ⊓ U ≤ Omega) 1 u
  have hG := iteratedGradient_restrictL_ae (inf_le_left : Omega ⊓ U ≤ Omega) 0 (lowerOrder 1 u)
  have hV := value_restrictL_ae (inf_le_left : Omega ⊓ U ≤ Omega) 2 u
  rw [← lowerOrder_restrictL] at hG
  have key := hest (restrictL inf_le_left 2 u) (hf.toLp f) (fun ψ hψ hψc hψs => by
      obtain ⟨w, hw⟩ := W1p.exists_w1p0_value_ae_eq_mul_restrictL subset_rfl (u := firstOrder 1 u)
        (by simpa only [value_firstOrder] using hu0) hψ hψc hψs
      rw [← firstOrder_restrictL, value_firstOrder] at hw
      exact ⟨w, hw⟩)
    (by
      filter_upwards [heq, hD, hG, hV, hf.coeFn_toLp] with x hx h1 h2 h3 h4
      rwa [h1, h2, h3, h4])
  have hK : ((Omega ⊓ U : Opens F) : Set F) ∩ K = (Omega : Set F) ∩ K := by
    rw [Opens.coe_inf, inter_assoc, inter_eq_right.2 hKU]
  rwa [Lp.norm_eq_lpNorm_of_ae_eq hf.coeFn_toLp, Lp.norm_eq_lpNorm_of_ae_eq hG,
    Lp.norm_eq_lpNorm_of_ae_eq hV,
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left hD), hK] at key

end TauCeti
