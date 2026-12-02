/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation
public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Local parametric transversality of gradient trajectories under potential variations

Let `f` be a function on a finite-dimensional real inner product space `E`, and `γ` a negative
gradient trajectory, `γ' = -∇f(γ)`, from a nondegenerate critical point `p` at `-∞` to a
nondegenerate critical point `q` at `+∞`. Perturbing `f` by finitely many functions `hᵢ` gives the
family `f + ∑ cᵢ hᵢ`, `c ∈ ℝᴺ`, whose negative gradients are `-∇f + ∑ cᵢ (-∇hᵢ)`. Around `γ` the
trajectories of the whole family are the zeros of the parametric trajectory section
`TauCeti.WeakDerivStep.parametricTrajectorySection` of `V = -∇f` and the variations `Yᵢ = -∇hᵢ`,
from `W^{1,2}(ℝ, E) × ℝᴺ` to `L²(ℝ, E)`, and its derivative at `(0, 0)` is the universal
linearization `(ξ, μ) ↦ D_γ ξ + ∑ μᵢ ∇hᵢ(γ)`, with `D_γ ξ = ξ' + Hess f(γ) ξ`.

This file proves that suitable finitely many potential variations make this family transverse near
`γ`, in the sense of local Sard–Smale
(`IsIntegralCurve.exists_mem_nhds_isNowhereDense_surjective_trajectoryOperator_add_sum`): if `f` is
`C^{k+2}` with `ind p - ind q ≤ k`, and `U` is a neighbourhood of a point `γ s₀` that is not a
critical point of `f`, then there are finitely many compactly supported `C^{k+2}` functions `hᵢ`,
supported in `U` and vanishing on `γ`, a neighbourhood `Q` of `(0, 0)` and a nowhere dense set `B`
of parameters, such that for `(ξ, c) ∈ Q` with `c ∉ B`, whenever `γ + ξ` is a negative gradient
trajectory of `f + ∑ cᵢ hᵢ`, its linearized operator `ξ' + Hess (f + ∑ cᵢ hᵢ)(γ + ξ) ξ` is onto.

Three inputs combine:

* the potential variations localized in `U` and the range of `D_γ` span `L²(ℝ, E)`
  (`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`), and since `D_γ` is
  Fredholm (`IsIntegralCurve.isFredholm_trajectoryOperator_hessianOperator`) finitely many of
  their generating paths `∇hᵢ(γ)` already do
  (`IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`);
* the index of `D_γ` is `ind p - ind q`
  (`IsIntegralCurve.index_trajectoryOperator_hessianOperator`), and the parametric section of
  `C^{k+1}` fields is `C^{k+1}`, which is above Smale's threshold;
* local parametric transversality for the parametric section
  (`exists_mem_nhds_isNowhereDense_not_surjective_parametricTrajectorySection`, in the namespace
  `TauCeti.WeakDerivStep`).

The perturbations vanish on `γ` itself, so `γ` remains a trajectory of every `f + ∑ cᵢ hᵢ`. Passing
from this neighbourhood of one trajectory to all trajectories between two critical points, and to
residual sets of potentials, requires the compactness of broken trajectories and a countable cover,
and is not asserted here.

## Main results

* `IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`: finitely many
  potential variations, given as functions `hᵢ`, span the cokernel of the linearized operator.
* `IsIntegralCurve.exists_mem_nhds_isNowhereDense_surjective_trajectoryOperator_add_sum`: local
  parametric transversality near a gradient trajectory under finitely many potential variations.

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
  {f : E → ℝ} {γ : ℝ → E} {p q : E} {N : ℕ}

namespace TauCeti

/-- The field `-∇f + ∑ cᵢ (-∇hᵢ)` of the parametric trajectory section of `-∇f` and the variations
`-∇hᵢ` is the negative gradient of `f + ∑ cᵢ hᵢ`, by `TauCeti.gradient_perturb`. -/
private theorem neg_gradient_add_sum_mul {h : Fin N → E → ℝ} (hf : ContDiff ℝ 1 f)
    (hh : ∀ i, ContDiff ℝ 1 (h i)) (c : Fin N → ℝ) :
    (fun x ↦ (-∇ f) x + ∑ i, c i • (-∇ (h i)) x) = -∇ (fun y ↦ f y + ∑ i, c i * h i y) := by
  have hp : (fun y ↦ f y + ∑ i, c i * h i y) = perturb f h (WithLp.toLp 2 c) :=
    funext fun y ↦ by simp [perturb_apply]
  funext x
  simp only [hp, Pi.neg_apply]
  rw [gradient_perturb (hf.differentiable one_ne_zero x)
    (fun i ↦ (hh i).differentiable one_ne_zero x)]
  simp only [smul_neg, Finset.sum_neg_distrib, neg_add]

/-- The Hessian of `f + ∑ cᵢ hᵢ`, for `C²` functions `f` and `hᵢ`, is minus the derivative of the
field `-∇f + ∑ cᵢ (-∇hᵢ)`. -/
private theorem hessianOperator_add_sum_mul {h : Fin N → E → ℝ} (hf : ContDiff ℝ 2 f)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (c : Fin N → ℝ) (x : E) :
    hessianOperator (fun y ↦ f y + ∑ i, c i * h i y) x =
      -(fderiv ℝ (-∇ f) x + ∑ i, c i • fderiv ℝ (-∇ (h i)) x) := by
  have hd : HasFDerivAt (fun y ↦ (-∇ f) y + ∑ i, c i • (-∇ (h i)) y)
      (fderiv ℝ (-∇ f) x + ∑ i, c i • fderiv ℝ (-∇ (h i)) x) x :=
    hf.contDiffAt.hasFDerivAt_neg_gradient.differentiableAt.hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ ↦
        (hh i).contDiffAt.hasFDerivAt_neg_gradient.differentiableAt.hasFDerivAt.const_smul (c i))
  rw [← fderiv_gradient, ← neg_neg (∇ fun y ↦ f y + ∑ i, c i * h i y),
    ← neg_gradient_add_sum_mul (hf.of_le one_le_two) (fun i ↦ (hh i).of_le one_le_two) c]
  exact hd.neg.fderiv

end TauCeti

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- **Finitely many potential variations, given as functions, make the linearized operator onto.**
Let `f` be a `Cⁿ` function, `2 ≤ n`, on a finite-dimensional real inner product space and `γ` a
negative gradient trajectory from a nondegenerate critical point `p` at `-∞` to a nondegenerate
critical point `q` at `+∞`. If `U` is a neighbourhood of a point `γ s₀` that is not a critical point
of `f`, there are finitely many compactly supported `Cⁿ` functions `hᵢ` supported in `U` and
vanishing on `γ` such that the range of the linearized operator `ξ ↦ ξ' + Hess f(γ) ξ` and the
classes `gᵢ` of the paths `∇hᵢ(γ)` together span `L²(ℝ, E)`. Unlike
`TauCeti.exists_finset_subset_potentialVariations_range_trajectoryOperator_sup_span_eq_top`, which
provides finitely many elements of the span of these paths, this provides the functions `hᵢ`
themselves, as perturbations of `f`. -/
theorem exists_range_trajectoryOperator_sup_span_gradient_eq_top
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {n : ℕ∞} (hf : ContDiff ℝ n f) (hn : 2 ≤ n)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s))
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (h : Fin N → E → ℝ) (g : Fin N → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, ContDiff ℝ n (h i) ∧ HasCompactSupport (h i) ∧ tsupport (h i) ⊆ U ∧
        (∀ s, h i (γ s) = 0) ∧
        g i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ ∇ (h i) (γ s)) ∧
      (trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤ := by
  classical
  -- The generating paths of the potential variations, with their functions.
  set G : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :=
    {g | ∃ h : E → ℝ, ContDiff ℝ n h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
      (∀ s, h (γ s) = 0) ∧ g =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)}
  have hG : (trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ G = ⊤ :=
    eq_top_iff.2 ((range_trajectoryOperator_sup_potentialVariations_eq_top hf hn hγ hp hq hbot
      htop hAL hU hcrit).symm.le.trans (sup_le_sup_left (potentialVariations_le_iff.2
        fun h hh hc hUh hγh g hg ↦ Submodule.subset_span (s := G) ⟨h, hh, hc, hUh, hγh, hg⟩) _))
  -- The cokernel of the Fredholm operator `D_γ` is finite-dimensional.
  have := (hγ.isFredholm_trajectoryOperator_hessianOperator (hf.of_le (WithTop.coe_le_coe.2 hn)) hp
    hq hbot htop hAL).finite_coker
  obtain ⟨t, htG, ht⟩ := Submodule.exists_finset_subset_sup_span_eq_top hG
  choose! H hH using fun g (hg : g ∈ t) ↦ htG hg
  refine ⟨t.card, fun j ↦ H (t.equivFin.symm j), fun j ↦ t.equivFin.symm j,
    fun j ↦ hH _ (t.equivFin.symm j).property, ?_⟩
  have hrange : range (fun j ↦
      (t.equivFin.symm j : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) =
      (t : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) := by
    ext g
    exact ⟨by rintro ⟨j, rfl⟩; exact (t.equivFin.symm j).property,
      fun hg ↦ ⟨t.equivFin ⟨g, hg⟩, by simp⟩⟩
  rwa [hrange]

/-- **Local parametric transversality of gradient trajectories under potential variations.** Let
`f` be a `C^{k+2}` function on a finite-dimensional real inner product space and `γ` a negative
gradient trajectory from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical
point `q` at `+∞`, with `ind p - ind q ≤ k`. Let `U` be a neighbourhood of a point `γ s₀` of the
trajectory that is not a critical point of `f`. Then there are finitely many compactly supported
`C^{k+2}` functions `hᵢ` supported in `U` and vanishing on `γ`, a neighbourhood `Q` of `(0, 0)` in
`W^{1,2}(ℝ, E) × ℝᴺ` and a nowhere dense set `B` of parameters with the following property: for
`(ξ, c) ∈ Q` with `c ∉ B`, if `γ + ξ` is a negative gradient trajectory of `f + ∑ cᵢ hᵢ`, then its
linearized operator `ξ ↦ ξ' + Hess (f + ∑ cᵢ hᵢ)(γ + ξ) ξ` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is
onto. -/
theorem exists_mem_nhds_isNowhereDense_surjective_trajectoryOperator_add_sum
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
            (fun _ x ↦ -∇ (fun y ↦ f y + ∑ i, c i * h i y) x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              hessianOperator (fun y ↦ f y + ∑ i, c i * h i y)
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
    (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hf) (by norm_cast; omega) hp hq hbot htop hAL hU
    hcrit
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
    exists_mem_nhds_isNowhereDense_not_surjective_parametricTrajectorySection (p := 2)
      (Y := fun j ↦ -∇ (h j)) (hf.locallyLipschitz_neg_gradient h2) hγ.continuous hb
      ENNReal.ofNat_ne_top hγ (fun j ↦ (hhk j).locallyLipschitz_neg_gradient h2) hYγ
      (hgrad hf) (fun j ↦ hgrad (hhk j))
      (by filter_upwards [hAL] with s hs
          rw [hs, hf2.contDiffAt.hasFDerivAt_neg_gradient.fderiv, neg_neg])
      (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL) hspan'
      (by rw [hγ.index_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL, Int.toNat_sub]
          exact_mod_cast Nat.succ_le_succ hk)
  refine ⟨N, h, fun j ↦ ⟨(hhk j), (hh j).2.1, (hh j).2.2.1, (hh j).2.2.2.1⟩, Q, hQ, B, hB,
    fun ξ c hξc hc hint A hA ↦ hQB ξ c hξc hc ?_ A ?_⟩
  · -- The perturbed field is the negative gradient of `f + ∑ cⱼ hⱼ`.
    rw [neg_gradient_add_sum_mul (hf2.of_le one_le_two) (fun j ↦ (hh2 j).of_le one_le_two) c]
    exact hint
  · filter_upwards [hA] with s hs
    rw [hs, hessianOperator_add_sum_mul hf2 hh2]

end IsIntegralCurve
