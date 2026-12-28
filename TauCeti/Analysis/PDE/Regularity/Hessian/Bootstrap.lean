/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
public import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Analysis.Sobolev.Wkp.Bootstrap
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Restriction.Comparison
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Bootstrapping interior `W^{2,q}` regularity of strong solutions

Let `L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u` be an elliptic operator in non-divergence form on an open
subset `Ω` of a finite-dimensional real inner product space, with `b` and `c` locally bounded.
Localizing the equation `L u = f` by a cutoff puts `u` and `∇u` on the right side, so the interior
regularity theorems obtained from estimates on the whole space ask that `u` and `∇u` lie in `Lᵗ`
in order to conclude that `D²u` does. This file removes that condition, for any class of principal
coefficients `A` with such a theorem: a local `W^{2,p}` strong solution of `L u = f` with
`f ∈ L^q_loc(Ω)`, `q < ∞`, lies in `W^{2,q}(U)` for every open `U` with compact closure in `Ω`, and
solves the equation there
(`PDE.exists_finset_forall_exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq`).
The theorem for `A` is needed only at finitely many exponents `t`, which depend on `p`, `q` and the
dimension alone. So it may hold only for `A` close to a regular coefficient, up to a tolerance
depending on `t`.

The result is applied to continuous coefficients in `Hessian/ContinuousCoefficient/Bootstrap.lean`
and to coefficients of vanishing mean oscillation in
`Hessian/VanishingMeanOscillation/Bootstrap.lean`, and to coefficients of small mean oscillation in
`Hessian/VanishingMeanOscillation/InteriorEstimate.lean`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  the proof of Lemma 9.16.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The equation `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` passes from `v ∈ W^{2,p}(V)` to
`w ∈ W^{2,q}(W)` on an open set `N` contained in `V` and in `W` on which `v` and `w` agree. -/
private theorem ae_traceCLM_comp_add_inner_add_mul_eq_of_value_ae_eq {A : E → E →L[ℝ] E}
    {b : E → E} {c f : E → ℝ} {N V W : Opens E}
    (hNV : N ≤ V) (hNW : N ≤ W) {v : Wkp (volume : Measure E) V p 2}
    {w : Wkp (volume : Measure E) W q 2}
    (hvw : Wkp.value 2 w =ᵐ[volume.restrict (N : Set E)] Wkp.value 2 v)
    (heq : ∀ᵐ x ∂volume.restrict (V : Set E), traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 v x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) x⟫_ℝ + c x * Wkp.value 2 v x = f x) :
    ∀ᵐ x ∂volume.restrict (N : Set E), traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 w x) +
      ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x⟫_ℝ + c x * Wkp.value 2 w x = f x := by
  have hH := Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le hNW hNV 1 hvw
  have hG := Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le hNW hNV 0
    (u := Wkp.lowerOrder 1 v) (v := Wkp.lowerOrder 1 w) (by simpa only [Wkp.value_succ] using hvw)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hNV heq, hvw, hH, hG] with x hx h₀ h₂ h₁
  rw [h₀, h₁, h₂, hx]

/-- **Bootstrapping interior `W^{2,q}` regularity.** Let `1 ≤ p ≤ ∞` and `1 ≤ q < ∞`. There is a
finite set `S` of exponents between `p` and `q`, depending only on `p`, `q` and the dimension, with
the following property. Let `Ω` be open, and let the principal coefficient `A` have the following
interior gain for every exponent `t ∈ S`: if `V` is open with compact closure in `Ω` and
`w ∈ W^{2,p}(V)` solves `tr (A ∘ D²w) = g` almost everywhere on `V`, where `g`, `w` and its weak
gradient lie in `Lᵗ(V)`, then `w` is in `W^{2,t}` near every point of `V`.

Let `b` and `c` be locally bounded and `f` locally in `L^q` on `Ω`. If `u` is a local `W^{2,p}`
strong solution of `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` on `Ω`, that is, near every point of `Ω` it
agrees almost everywhere with a `W^{2,p}` function solving the equation, then on every open `U` with
compact closure in `Ω` it agrees almost everywhere with some `v ∈ W^{2,q}(U)` solving the equation.
No integrability of `u` or `∇u` beyond `W^{2,p}` is assumed. -/
theorem exists_finset_forall_exists_wkp_value_ae_eq_and_ae_traceCLM_comp_add_inner_add_mul_eq
    (hq_top : q ≠ ⊤) :
    ∃ S : Finset ℝ≥0∞, (∀ t ∈ S, p ≤ t ∧ t ≤ q) ∧
      ∀ {Omega : Opens E} {A : E → E →L[ℝ] E} {b : E → E} {c f u : E → ℝ},
      (∀ t ∈ S, ∀ [Fact (1 ≤ t)], ∀ V : Opens E,
        IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Omega →
        ∀ (w : Wkp (volume : Measure E) V p 2) (g : E → ℝ),
        MemLp g t (volume.restrict (V : Set E)) →
        MemLp (Wkp.value 2 w) t (volume.restrict (V : Set E)) →
        MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) t (volume.restrict (V : Set E)) →
        (∀ᵐ x ∂volume.restrict (V : Set E),
          traceCLM ℝ E (A x ∘L Wkp.iteratedGradient 1 w x) = g x) →
        ∀ x ∈ V, ∃ W : Opens E, x ∈ W ∧ W ≤ V ∧ ∃ v : Wkp (volume : Measure E) W t 2,
          Wkp.value 2 v =ᵐ[volume.restrict (W : Set E)] Wkp.value 2 w) →
      MemLpLoc ∞ (Omega : Set E) b → MemLpLoc ∞ (Omega : Set E) c →
      MemLpLoc q (Omega : Set E) f →
      (∀ x ∈ Omega, ∃ V : Opens E, x ∈ V ∧ ∃ v : Wkp (volume : Measure E) V p 2,
        Wkp.value 2 v =ᵐ[volume.restrict (V : Set E)] u ∧
        ∀ᵐ y ∂volume.restrict (V : Set E), traceCLM ℝ E (A y ∘L Wkp.iteratedGradient 1 v y) +
          ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y) →
      ∀ {U : Opens E}, IsCompact (closure (U : Set E)) → closure (U : Set E) ⊆ Omega →
      ∃ v : Wkp (volume : Measure E) U q 2,
        Wkp.value 2 v =ᵐ[volume.restrict (U : Set E)] u ∧
        ∀ᵐ y ∂volume.restrict (U : Set E), traceCLM ℝ E (A y ∘L Wkp.iteratedGradient 1 v y) +
          ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) y⟫_ℝ + c y * Wkp.value 2 v y = f y := by
  obtain ⟨S, hS, H⟩ := Wkp.exists_finset_forall_exists_value_ae_eq (volume : Measure E)
    (p := p) (q := q) hq_top
  refine ⟨S, hS, fun {Omega A b c f u} hgain hb hc hf hu {U} hUc hUΩ => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : Wkp (volume : Measure E) U q 2,
      Wkp.value 2 v =ᵐ[volume.restrict (U : Set E)] u := by
    refine H (fun x hx => (hu x hx).imp fun V hV => ⟨hV.1, hV.2.imp fun v hv => hv.1⟩) ?_ hUc hUΩ
    -- One step: `u ∈ W^{1,t}(V)`, and `u ∈ W^{2,p}` solves the equation on some `V₀ ∋ x`.
    rintro t ht _ V hVc hVΩ ⟨z, hz⟩ x hx
    obtain ⟨V₀, hxV₀, v, hv, heq⟩ := hu x (hVΩ (subset_closure hx))
    have hN : V ⊓ V₀ ≤ V := inf_le_left
    have hN₀ : V ⊓ V₀ ≤ V₀ := inf_le_right
    set w := Wkp.restrictL hN₀ 2 v
    have hwv : Wkp.value 2 w =ᵐ[volume.restrict ((V ⊓ V₀ : Opens E) : Set E)] Wkp.value 2 v :=
      Wkp.value_restrictL_ae hN₀ 2 v
    have hwu : Wkp.value 2 w =ᵐ[volume.restrict ((V ⊓ V₀ : Opens E) : Set E)] u :=
      hwv.trans (ae_restrict_of_ae_restrict_of_subset hN₀ hv)
    -- So the value and the weak gradient of `u` lie in `Lᵗ(V ∩ V₀)`, and the lower-order terms too.
    have hzw : Wkp.value 1 z =ᵐ[volume.restrict ((V ⊓ V₀ : Opens E) : Set E)] Wkp.value 2 w :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hN hz) hwu.symm
    have hwt : MemLp (Wkp.value 2 w) t (volume.restrict ((V ⊓ V₀ : Opens E) : Set E)) :=
      ((Lp.memLp _).mono_measure (Measure.restrict_mono hN le_rfl)).ae_eq hzw
    have hgt := Wkp.memLp_iteratedGradient_of_value_ae_eq hN 0 (u := Wkp.lowerOrder 1 w)
      (v := z) (by rwa [← Wkp.value_succ])
    have hNc : IsCompact (closure ((V ⊓ V₀ : Opens E) : Set E)) :=
      hVc.of_isClosed_subset isClosed_closure (closure_mono hN)
    have hNcl : closure ((V ⊓ V₀ : Opens E) : Set E) ⊆ Omega := (closure_mono hN).trans hVΩ
    have hbN := hb.memLp_restrict_of_isCompact_closure hNc hNcl
    have hbg : MemLp (fun y => ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) y⟫_ℝ) t
        (volume.restrict ((V ⊓ V₀ : Opens E) : Set E)) :=
      MemLp.of_bilin (fun ξ η : E => ⟪ξ, η⟫_ℝ) 1 hbN hgt continuous_inner
        (.of_forall fun y => by simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (b y) _)
    have hfN := (hf.mono_exponent (hS t ht).2).memLp_restrict_of_isCompact_closure hNc hNcl
    have hg := (hfN.sub hbg).sub
      (hwt.fun_mul (r := t) (hc.memLp_restrict_of_isCompact_closure hNc hNcl))
    obtain ⟨W, hxW, hWN, v', hv'⟩ := hgain t ht (V ⊓ V₀) hNc hNcl w _ hg hwt hgt
      ((ae_traceCLM_comp_add_inner_add_mul_eq_of_value_ae_eq hN₀ le_rfl hwv heq).mono
        fun y hy => by simp only [Pi.sub_apply]; linarith) x (Opens.mem_inf.2 ⟨hx, hxV₀⟩)
    exact ⟨W, hxW, v', hv'.trans (ae_restrict_of_ae_restrict_of_subset hWN hwu)⟩
  -- The equation is local, and near each point of `U` it holds for a `W^{2,p}` function.
  refine ⟨v, hv, ?_⟩
  choose V hxV w hw heq using fun x : U => hu x (hUΩ (subset_closure x.property))
  refine ae_restrict_of_subset_iUnion_isOpen (t := fun x : U => ((U ⊓ V x : Opens E) : Set E))
    (fun x => (U ⊓ V x).isOpen) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hx, hxV ⟨x, hx⟩⟩) fun x => ?_
  exact ae_traceCLM_comp_add_inner_add_mul_eq_of_value_ae_eq inf_le_right inf_le_left
    (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv)
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hw x))))
    (heq x)

end TauCeti.PDE
