/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation
public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local parametric transversality of gradient trajectories under potential variations

Let `f` be a function on a finite-dimensional real inner product space `E`, and `γ` a negative
gradient trajectory, `γ' = -∇f(γ)`, from a nondegenerate critical point `p` at `-∞` to a
nondegenerate critical point `q` at `+∞`. Perturbing `f` by finitely many functions `hᵢ` gives the
family `TauCeti.perturb f h c = f + ∑ cᵢ hᵢ`, `c ∈ ℝᴺ`, whose negative gradients are
`-∇f + ∑ cᵢ (-∇hᵢ)`. Around `γ` the trajectories of the whole family are the zeros of the
parametric trajectory section `TauCeti.WeakDerivStep.parametricTrajectorySection` of `V = -∇f` and
the variations `Yᵢ = -∇hᵢ`, from `W^{1,2}(ℝ, E) × ℝᴺ` to `L²(ℝ, E)`, and its derivative at `(0, 0)`
is the universal linearization `(ξ, μ) ↦ D_γ ξ + ∑ μᵢ ∇hᵢ(γ)`, with `D_γ ξ = ξ' + Hess f(γ) ξ`.

This file proves that suitable finitely many potential variations make this family transverse near
`γ`, in the sense of local Sard–Smale
(`IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`):
if `f` is `C^{k+2}` with `ind p - ind q ≤ k`, and `U` is a neighbourhood of a point `γ s₀` that
is not a critical point of `f`, then there are finitely many compactly supported `C^{k+2}`
functions `hᵢ`, supported in `U` and vanishing on `γ`, a neighbourhood `Q` of `(0, 0)` and a
nowhere dense set `B` of parameters, such that for `(ξ, c) ∈ Q` with `c ∉ B`, whenever `γ + ξ` is
a negative gradient trajectory of `f + ∑ cᵢ hᵢ`, its linearized operator
`ξ' + Hess (f + ∑ cᵢ hᵢ)(γ + ξ) ξ` is onto.

Three inputs combine:

* the potential variations localized in `U` and the range of `D_γ` span `L²(ℝ, E)`
  (`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`), and since `D_γ` is
  Fredholm (`IsIntegralCurve.isFredholm_trajectoryOperator_hessianOperator`) finitely many of
  their generating paths `∇hᵢ(γ)` already do
  (`IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`, in
  `TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation`);
* the index of `D_γ` is `ind p - ind q`
  (`IsIntegralCurve.index_trajectoryOperator_hessianOperator`), and the parametric section of
  `C^{k+1}` fields is `C^{k+1}`, which is above Smale's threshold;
* local parametric transversality for the parametric section
  (`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator`, in the namespace
  `TauCeti.WeakDerivStep`).

The perturbations vanish on `γ` itself, so each `∇hᵢ(γ)` is orthogonal to `γ'` and the perturbations
move `γ` only in normal directions. Passing from this neighbourhood of one trajectory to all
trajectories between two critical points, and to residual sets of potentials, requires the
compactness of broken trajectories and a countable cover, and is not asserted here.

## Main results

* `IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`:
  local parametric transversality near a gradient trajectory under finitely many potential
  variations.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. Salamon, *Morse theory, the Conley index and Floer homology*, Bull. London Math. Soc. **22**
  (1990), 113--140 (genericity of Morse–Smale data by the Sard–Smale theorem).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {γ : ℝ → E} {p q : E}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- **Local parametric transversality of gradient trajectories under potential variations.** Let
`f` be a `C^{k+2}` function on a finite-dimensional real inner product space and `γ` a negative
gradient trajectory from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical
point `q` at `+∞`, with `ind p - ind q ≤ k`. Let `U` be a neighbourhood of a point `γ s₀` of the
trajectory that is not a critical point of `f`. Then there are finitely many compactly supported
`C^{k+2}` functions `hᵢ` supported in `U` and vanishing on `γ`, a neighbourhood `Q` of `(0, 0)` in
`W^{1,2}(ℝ, E) × ℝᴺ` and a nowhere dense set `B` of parameters with the following property: for
`(ξ, c) ∈ Q` with `c ∉ B`, if `γ + ξ` is a negative gradient trajectory of the perturbation
`TauCeti.perturb f h c = f + ∑ cᵢ hᵢ`, then its linearized operator
`ξ ↦ ξ' + Hess (f + ∑ cᵢ hᵢ)(γ + ξ) ξ` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (h : Fin N → E → ℝ),
      (∀ i, ContDiff ℝ (k + 2) (h i) ∧ HasCompactSupport (h i) ∧ tsupport (h i) ⊆ U ∧
        ∀ s, h i (γ s) = 0) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ -∇ (perturb f h (WithLp.toLp 2 c)) x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              hessianOperator (perturb f h (WithLp.toLp 2 c))
                (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t)) →
            Surjective (trajectoryOperator (p := 2) A) := by
  have h2 : (2 : WithTop ℕ∞) ≤ k + 2 := le_add_self
  have hf2 : ContDiff ℝ 2 f := hf.of_le h2
  have hb : Bornology.IsBounded (range γ) :=
    hγ.continuous.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩
  -- The linearized operator `D_γ` along `γ` and the variations spanning its cokernel.
  set AL := (hf2.memLp_top_hessianOperator_comp hγ.continuous hbot htop
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).toLp _
  have hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s) :=
    MemLp.coeFn_toLp _
  obtain ⟨N, h, g, hh, hspan⟩ := hγ.exists_range_trajectoryOperator_sup_span_gradient_eq_top
    (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hf) (by simp) hp hq hbot htop hAL hU hcrit
  have hhk (j : Fin N) : ContDiff ℝ (k + 2) (h j) := by exact_mod_cast (hh j).1
  have hh2 (j : Fin N) : ContDiff ℝ 2 (h j) := (hhk j).of_le h2
  -- The data of the parametric section: `V = -∇f` and the variations `Yⱼ = -∇hⱼ`.
  have hYγ (j : Fin N) : MemLp (fun s ↦ (-∇ (h j)) (γ s)) 2
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    ((Lp.memLp (g j)).ae_eq (hh j).2.2.2.2).neg
  have hg (j : Fin N) : g j = -(hYγ j).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [(hh j).2.2.2.2, Lp.coeFn_neg ((hYγ j).toLp _), (hYγ j).coeFn_toLp]
      with s h₁ h₂ h₃
    rw [h₁, h₂, Pi.neg_apply, h₃, Pi.neg_apply, neg_neg]
  have hspan' : (trajectoryOperator (p := 2) AL).range ⊔
      Submodule.span ℝ (range fun j ↦ (hYγ j).toLp _) = ⊤ := by
    rwa [funext hg, ← Set.neg_range, Submodule.span_neg] at hspan
  have hgrad {u : E → ℝ} (hu : ContDiff ℝ (k + 2) u) :
      ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (-∇ u) :=
    (hu.gradient_right (m := ((k + 1 : ℕ∞) : WithTop ℕ∞))
      (by push_cast; exact le_of_eq (by ring))).neg
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator (p := 2)
      (V := -∇ f) (Y := fun j ↦ -∇ (h j)) hγ.continuous hb ENNReal.ofNat_ne_top hγ hYγ
      (hgrad hf) (fun j ↦ hgrad (hhk j))
      (by filter_upwards [hAL] with s hs
          rw [hs, hf2.contDiffAt.hasFDerivAt_neg_gradient.fderiv, neg_neg])
      (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL) hspan'
      (by rw [hγ.index_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL, Int.toNat_sub]
          exact_mod_cast Nat.succ_le_succ hk)
  refine ⟨N, h, fun j ↦ ⟨(hhk j), (hh j).2.1, (hh j).2.2.1, (hh j).2.2.2.1⟩, Q, hQ, B, hB,
    fun ξ c hξc hc hint A hA ↦ hQB ξ c hξc hc ?_ A ?_⟩
  · -- The perturbed field is the negative gradient of `f + ∑ cⱼ hⱼ`.
    convert hint using 2 with t
    funext x
    simp only [Pi.neg_apply, gradient_perturb (hf2.differentiable (by simp) x)
      (fun j ↦ (hh2 j).differentiable (by simp) x), smul_neg, Finset.sum_neg_distrib, neg_add]
  · -- Its Hessian is minus the derivative of the perturbed field.
    have hd {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) : fderiv ℝ (-∇ u) x = -hessianOperator u x :=
      hu.contDiffAt.hasFDerivAt_neg_gradient.fderiv
    filter_upwards [hA] with s hs
    rw [hs, hessianOperator_perturb hf2.contDiffAt (fun j ↦ (hh2 j).contDiffAt)]
    simp only [hd hf2, fun j ↦ hd (hh2 j), smul_neg, Finset.sum_neg_distrib, neg_add, neg_neg]

end IsIntegralCurve
