/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MetricGradient.Basic
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation
public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Local parametric transversality of gradient trajectories under potential and metric variations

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

**Metric variations.** The same holds when `f` is kept fixed and the metric varies. For finitely
many smooth compactly supported fields `Hᵢ` of self-adjoint operators and `c ∈ ℝᴺ`, the operators
`G_c x = (1 + ∑ cᵢ Hᵢ x)⁻¹` are, for all small `c`, self-adjoint with quadratic form at least
`2 / 25 ‖v‖²` at every point (`TauCeti.eventually_forall_isInvertible_one_add_sum_smul`, in
`TauCeti.Analysis.InnerProductSpace.Coercive`): they define uniformly coercive metrics
`⟪G_c x u, v⟫`. The gradient of `f` for `G_c` is `(1 + ∑ cᵢ Hᵢ) ∇f`
(`TauCeti.metricGradient_inverse`), so the negative gradients `-∇f + ∑ cᵢ (-Hᵢ ∇f)` of these
metrics form the same kind of family, with the variations `Yᵢ = -Hᵢ ∇f`, whose paths
`-Hᵢ(γ) ∇f(γ)` are minus the metric variations of
`TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation`. These move the gradient along `γ`
in every direction, tangential ones included: the metric variations localized in `U` and the range
of `D_γ` span `L²(ℝ, E)` (`TauCeti.range_trajectoryOperator_sup_metricVariations_eq_top`), so,
`D_γ` being Fredholm, finitely many of them already do
(`Submodule.exists_fin_sup_span_range_eq_top`). So for `(ξ, c) ∈ Q` with `c ∉ B`, whenever `γ + ξ`
is a negative gradient trajectory of `f` for `G_c`, its linearized operator
`ξ' + D(metricGradient G_c f)(γ + ξ) ξ` is onto
(`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient`, in the
namespace `IsIntegralCurve`).
This is the local transversality step of the genericity of Morse–Smale metrics for a fixed Morse
function.

## Main results

* `IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`:
  local parametric transversality near a gradient trajectory under finitely many potential
  variations.
* `exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient`, in the
  namespace `IsIntegralCurve`: local parametric transversality near a gradient trajectory under
  finitely many metric variations.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. Salamon, *Morse theory, the Conley index and Floer homology*, Bull. London Math. Soc. **22**
  (1990), 113--140 (genericity of Morse–Smale data by the Sard–Smale theorem, with the cokernel
  killed by variations of the metric).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {γ : ℝ → E} {p q : E}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

omit [FiniteDimensional ℝ E] in
/-- If `gᵢ = -Yᵢ` almost everywhere, then the `gᵢ` and the classes of the `Yᵢ` span the same
subspace of `L²`. -/
private theorem span_range_eq_span_range_toLp_of_ae_eq_neg {μ : Measure ℝ} {ι : Type*}
    {g : ι → Lp E 2 μ} {Y : ι → ℝ → E} (hY : ∀ i, MemLp (Y i) 2 μ) (hg : ∀ i, g i =ᵐ[μ] -Y i) :
    Submodule.span ℝ (range g) = Submodule.span ℝ (range fun i ↦ (hY i).toLp _) := by
  have h : g = fun i ↦ -(hY i).toLp _ := funext fun i ↦ Lp.ext <| by
    filter_upwards [hg i, Lp.coeFn_neg ((hY i).toLp _), (hY i).coeFn_toLp] with s h₁ h₂ h₃
    rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, h₃]
  rw [h, ← Set.neg_range, Submodule.span_neg]

/-- **Local parametric transversality under finitely many variations spanning the cokernel.** Let
`γ` be a negative gradient trajectory of a `C^{k+2}` function `f` between nondegenerate critical
points `p` and `q` with `ind p - ind q ≤ k`, and let `Yⱼ` be finitely many `C^{k+1}` fields whose
paths, through classes `gⱼ = -Yⱼ(γ)`, together with the range of `D_γ` span `L²`. Then the fields
`-∇f + ∑ cⱼ Yⱼ` are transverse near `γ` for all parameters `c` outside a nowhere dense set. -/
private theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s))
    {N : ℕ} {Y : Fin N → E → E} (hY : ∀ j, ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (Y j))
    {g : Fin N → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hg : ∀ j, g j =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -Y j (γ s))
    (hspan : (trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤) :
    ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
        (0 : Fin N → ℝ)),
      ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          (fun _ x ↦ (-∇ f) x + ∑ j, c j • Y j x) →
        ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
          A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
            -(fderiv ℝ (-∇ f) (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t) +
              ∑ j, c j • fderiv ℝ (Y j) (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t))) →
          Surjective (trajectoryOperator (p := 2) A) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le le_add_self
  have hb : Bornology.IsBounded (range γ) :=
    hγ.continuous.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩
  have hYγ (j : Fin N) : MemLp (fun s ↦ Y j (γ s)) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    simpa only [Pi.neg_def, neg_neg] using ((Lp.memLp (g j)).ae_eq (hg j)).neg
  have hgrad : ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (-∇ f) :=
    (hf.gradient_right (m := ((k + 1 : ℕ∞) : WithTop ℕ∞))
      (by push_cast; exact le_of_eq (by ring))).neg
  exact exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator (p := 2)
    hγ.continuous hb ENNReal.ofNat_ne_top hγ hYγ hgrad hY
    (by filter_upwards [hAL] with s hs
        rw [hs, hf2.contDiffAt.hasFDerivAt_neg_gradient.fderiv, neg_neg])
    (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL)
    (by rwa [← span_range_eq_span_range_toLp_of_ae_eq_neg hYγ hg])
    (by rw [hγ.index_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL, Int.toNat_sub]
        exact_mod_cast Nat.succ_le_succ hk)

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
  -- The linearized operator `D_γ` along `γ` and the variations spanning its cokernel.
  set AL := (hf2.memLp_top_hessianOperator_comp hγ.continuous hbot htop
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).toLp _
  have hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s) :=
    MemLp.coeFn_toLp _
  obtain ⟨N, h, g, hh, hspan⟩ := hγ.exists_range_trajectoryOperator_sup_span_gradient_eq_top
    (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hf) (by simp) hp hq hbot htop hAL hU hcrit
  have hhk (j : Fin N) : ContDiff ℝ (k + 2) (h j) := by exact_mod_cast (hh j).1
  have hh2 (j : Fin N) : ContDiff ℝ 2 (h j) := (hhk j).of_le h2
  -- The variations of the parametric section are `Yⱼ = -∇hⱼ`.
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul hγ hf hp hq
      hbot htop hk hAL (Y := fun j ↦ -∇ (h j))
      (fun j ↦ ((hhk j).gradient_right (m := ((k + 1 : ℕ∞) : WithTop ℕ∞))
        (by push_cast; exact le_of_eq (by ring))).neg)
      (fun j ↦ (hh j).2.2.2.2.trans (.of_forall fun s ↦ by simp)) hspan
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

/-- **Local parametric transversality of gradient trajectories under metric variations.** Let `f`
be a `C^{k+2}` function on a finite-dimensional real inner product space and `γ` a negative
gradient trajectory from a nondegenerate critical point `p` at `-∞` to a nondegenerate critical
point `q` at `+∞`, with `ind p - ind q ≤ k`. Let `U` be a neighbourhood of a point `γ s₀` of the
trajectory that is not a critical point of `f`. Then there are finitely many smooth compactly
supported fields `Hᵢ` of self-adjoint operators supported in `U`, a neighbourhood `Q` of `(0, 0)` in
`W^{1,2}(ℝ, E) × ℝᴺ` and a nowhere dense set `B` of parameters with the following properties. For
`(ξ, c) ∈ Q` the field `G_c x = (1 + ∑ cᵢ Hᵢ x)⁻¹` is a metric, self-adjoint and uniformly
coercive. If moreover `c ∉ B` and `γ + ξ` is a negative gradient trajectory of `f` for `G_c`, then
its linearized operator `ξ ↦ ξ' + D(metricGradient G_c f)(γ + ξ) ξ` from `W^{1,2}(ℝ, E)` to
`L²(ℝ, E)` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (H : Fin N → E → E →L[ℝ] E),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (H i) ∧ HasCompactSupport (H i) ∧ tsupport (H i) ⊆ U ∧
        ∀ x, IsSelfAdjoint (H i x)) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        (∀ ξ c, (ξ, c) ∈ Q → ∀ x, (1 + ∑ i, c i • H i x).IsInvertible ∧
          IsSelfAdjoint (1 + ∑ i, c i • H i x).inverse ∧
          ∀ v, 2 / 25 * ‖v‖ ^ 2 ≤ ⟪(1 + ∑ i, c i • H i x).inverse v, v⟫_ℝ) ∧
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ -metricGradient (fun y ↦ (1 + ∑ i, c i • H i y).inverse) f x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              fderiv ℝ (metricGradient (fun y ↦ (1 + ∑ i, c i • H i y).inverse) f)
                (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t)) →
            Surjective (trajectoryOperator (p := 2) A) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le le_add_self
  -- The linearized operator `D_γ` along `γ` and finitely many metric variations spanning its
  -- cokernel.
  set AL := (hf2.memLp_top_hessianOperator_comp hγ.continuous hbot htop
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).toLp _
  have hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s) :=
    MemLp.coeFn_toLp _
  have := (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL).finite_coker
  obtain ⟨N, g, hgM, hspan⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (S := (metricVariations f γ 0 U : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (by
      rw [Submodule.span_eq]
      exact range_trajectoryOperator_sup_metricVariations_eq_top hf2 hγ hp hq hbot htop hAL hU
        hcrit)
  choose H hH using fun j ↦ mem_metricVariations.1 (hgM j)
  -- The variations of the parametric section are `Yⱼ = -Hⱼ ∇f`.
  set Y : Fin N → E → E := fun j x ↦ -H j x (∇ f x)
  have hgrad : ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (∇ f) :=
    hf.gradient_right (m := ((k + 1 : ℕ∞) : WithTop ℕ∞)) (by push_cast; exact le_of_eq (by ring))
  have hYk (j : Fin N) : ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (Y j) :=
    (((hH j).1.of_le (by exact_mod_cast le_top)).clm_apply hgrad).neg
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul hγ hf hp hq
      hbot htop hk hAL hYk (fun j ↦ (hH j).2.2.2.2.trans (.of_forall fun s ↦ by simp [Y])) hspan
  -- Shrink `Q` so that every `G_c` with `(ξ, c) ∈ Q` is a metric.
  have hmet := eventually_forall_isInvertible_one_add_sum_smul (fun j ↦ (hH j).2.2.2.1)
    fun j ↦ ((hH j).1.continuous.norm.bddAbove_range_of_hasCompactSupport (hH j).2.1.norm).imp
      fun _ h x ↦ h (mem_range_self x)
  obtain ⟨Q', hQ', hQ'Q⟩ :=
    ((eventually_mem_set.2 hQ).and ((continuous_snd.tendsto _).eventually hmet)).exists_mem
  refine ⟨N, H, fun j ↦ ⟨(hH j).1, (hH j).2.1, (hH j).2.2.1, (hH j).2.2.2.1⟩, Q', hQ',
    fun ξ c hξc ↦ (hQ'Q _ hξc).2, B, hB, fun ξ c hξc hc hint A hA ↦ ?_⟩
  obtain ⟨hξcQ, hmetc⟩ := hQ'Q _ hξc
  -- For these parameters the negative metric gradient is the perturbed field `V + ∑ cⱼ Yⱼ`.
  have hfield : metricGradient (fun y ↦ (1 + ∑ j, c j • H j y).inverse) f =
      -fun x ↦ -∇ f x + ∑ j, c j • Y j x := by
    ext1 x
    rw [metricGradient_inverse (hmetc x).1]
    simp [Y, add_comm]
  refine hQB ξ c hξcQ hc ?_ A ?_
  · simpa only [hfield, Pi.neg_apply, neg_neg] using hint
  · filter_upwards [hA] with t ht
    set z := γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t
    have hd : HasFDerivAt (fun x ↦ -∇ f x + ∑ j, c j • Y j x)
        (fderiv ℝ (-∇ f) z + ∑ j, c j • fderiv ℝ (Y j) z) z :=
      (hgrad.neg.differentiable (by simp) z).hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
        ((hYk j).differentiable (by simp) z).hasFDerivAt.const_smul (c j))
    rw [ht, hfield, fderiv_neg, hd.fderiv]

end IsIntegralCurve
