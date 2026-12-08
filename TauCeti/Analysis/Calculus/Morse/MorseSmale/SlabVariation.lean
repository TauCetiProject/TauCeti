/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.ContinuationPotential
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.ParametricSection
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Slab potential variations make continuation trajectories transverse

A continuation from `f₀` to `f₁` is realized on the product `E × ℝ` by the continuation potential
`F(x, t) = C h(t) + f(x, t)` of `TauCeti.continuationPotential`, with `h(t) = (t² - 1)² / 4`, and
the product metric `dt² + g`; here `E` is a finite-dimensional real inner product space, so the
product metric is the inner product of the `L²` product `WithLp 2 (E × ℝ)`, on which `F` is
`continuationPotential C f ∘ WithLp.ofLp`. The constant `C` is chosen so large that the
**slab condition**

`∂ₜ f (x, t) < C t (1 - t²)` for `0 < t < 1`

holds; then `F` decreases strictly in `t` across the open slab, and a continuation trajectory runs
from a critical point `(p, 0)` to a critical point `(q, 1)`.

To make the continuation trajectories transversely cut out without moving the ends, one varies the
path `f` only in an inner free slab `t₁ < t < t₂`: a variation `δf` supported there changes `F`
by the same function `δf`, since `C h(t)` does not depend on `f`, and leaves `f` unchanged near
`t = 0` and `t = 1`. This file proves that these slab variations make the universal linearization
of the trajectory equation onto, that finitely many of them suffice, all small enough to keep
the slab condition, and that they make the continuation trajectories near a given one transverse
for all parameters outside a nowhere dense set.

* **Every continuation trajectory crosses the free slab at a regular point.** The time component
  of a trajectory from a point at level `t ≤ t₁` to a point at level `t ≥ t₂` takes the value
  `(t₁ + t₂) / 2` by the intermediate value theorem, and there the derivative of `F` in the time
  direction is `-C t (1 - t²) + ∂ₜ f < 0`
  (`TauCeti.gradient_continuationPotential_comp_ofLp_ne_zero`), so the gradient does not vanish
  (`TauCeti.exists_slab_mem_nhds_and_gradient_continuationPotential_comp_ofLp_ne_zero`).
* **Surjectivity.** Potential variations localized near a regular point of a trajectory make the
  universal linearization onto (`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`);
  applied at the crossing point with the slab as localizing set this gives
  `TauCeti.range_trajectoryOperator_sup_potentialVariations_slab_eq_top`. The cokernel of the
  linearized operator is killed by the adjoint argument there: a square-integrable solution `w` of
  the adjoint equation satisfies `d/ds ⟪w, γ'⟫ = 0`, so it is normal to the trajectory, and its
  normal component is detected by variations with prescribed normal gradient vanishing on a short
  injective arc of the trajectory.
* **Finitely many small variations.** The cokernel is finite-dimensional, so finitely many slab
  variations `h₁, …, hₘ` suffice. Their supports lie in a compact subset of the slab, where the
  slab condition holds with a positive margin; so there is `ε > 0` such that the path
  `f + ∑ cᵢ hᵢ` satisfies the slab condition whenever every `|cᵢ| ≤ ε`
  (`IsCompact.exists_pos_forall_fderiv_add_apply_lt`,
  `TauCeti.exists_pos_forall_fderiv_add_sum_apply_lt`,
  `TauCeti.exists_pos_forall_fderiv_add_sum_slab_lt`,
  `TauCeti.exists_slab_potentialVariations_range_trajectoryOperator_sup_span_eq_top`). This keeps
  the perturbed family of paths inside the space of admissible continuation data.
* **Local parametric transversality.** The linearized operator along a continuation trajectory
  from `a` to `b` is Fredholm of index `ind a - ind b`, so for a path of class `C^{k+2}` with
  `ind a - ind b ≤ k` the local Sard–Smale theorem for the parametric trajectory section applies
  (`IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`).
  The perturbed potentials `F + ∑ cᵢ hᵢ` are the continuation potentials of the perturbed paths
  `f + ∑ cᵢ hᵢ`, so near `γ` the trajectories of the continuation potentials of the small
  perturbed paths are transversely cut out, for all parameters outside a nowhere dense set
  (`TauCeti.exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator`).
  For a trajectory from `(p, 0)` to `(q, 1)` the index is `ind p + 1 - ind q`, read from the end
  functions `f₀ = f (·, 0)` and `f₁ = f (·, 1)` (the form `..._of_ends` of the previous theorem).
  Passing from a neighbourhood of one trajectory to all of them, and to residual sets of paths,
  needs the compactness of broken continuation trajectories and is not done here.

## Main results

* `TauCeti.gradient_continuationPotential_comp_ofLp_ne_zero`: the continuation potential on the
  `L²` product has no critical point where the slab condition holds.
* `TauCeti.range_trajectoryOperator_sup_potentialVariations_slab_eq_top`: the range of the
  linearized operator along a continuation trajectory and the potential variations supported in
  the free slab span `L²(ℝ, E × ℝ)`.
* `TauCeti.exists_slab_potentialVariations_range_trajectoryOperator_sup_span_eq_top`: finitely
  many such variations suffice, and every small combination of them keeps the slab condition.
* `TauCeti.exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator`:
  local parametric transversality of continuation trajectories under small slab variations, and
  its form `..._of_ends` for a trajectory between critical points of the end functions.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps from the product potential).
* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. **87** (1965),
  861--866 (the Sard–Smale theorem behind the nowhere dense set of bad parameters).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {C : ℝ}
  {f : E × ℝ → ℝ}

/-- **The continuation potential is regular where the slab condition holds.** At a point `z` of
the `L²` product where `∂ₜ f < C t (1 - t²)`, the derivative of the continuation potential in the
time direction is negative, so its gradient does not vanish. -/
theorem gradient_continuationPotential_comp_ofLp_ne_zero {z : WithLp 2 (E × ℝ)}
    (hf : DifferentiableAt ℝ f z.ofLp)
    (h : fderiv ℝ f z.ofLp (0, 1) < C * z.snd * (1 - z.snd ^ 2)) :
    ∇ (continuationPotential C f ∘ WithLp.ofLp) z ≠ 0 := by
  have hd : HasFDerivAt (continuationPotential C f ∘ WithLp.ofLp)
      (fderiv ℝ (continuationPotential C f) z.ofLp ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ : WithLp 2 (E × ℝ) →L[ℝ] E × ℝ)) z :=
    (hasFDerivAt_continuationPotential hf.hasFDerivAt).differentiableAt.hasFDerivAt.comp z
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).hasFDerivAt
  have hneg := fderiv_continuationPotential_apply_zero_one_neg (C := C) hf (by simpa using h)
  rw [Ne, gradient_eq_zero_iff, hd.fderiv]
  intro h0
  have := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ ↦ L (WithLp.toLp 2 (0, 1))) h0
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    WithLp.prodContinuousLinearEquiv_apply, zero_apply] at this
  exact hneg.ne this

/-- **A continuation trajectory crosses the free slab at a regular point.** Let `t₁ < t₂`, let `f`
be differentiable with `∂ₜ f < C t (1 - t²)` on the free slab `t₁ < t < t₂`, and let `γ` be a
continuous path in the `L²` product `WithLp 2 (E × ℝ)` from a point at level `t ≤ t₁` at `-∞` to a
point at level `t ≥ t₂` at `+∞`. Then `γ` passes through the open free slab at a point `γ s₀` where
the gradient of the continuation potential does not vanish. -/
theorem exists_slab_mem_nhds_and_gradient_continuationPotential_comp_ofLp_ne_zero
    (hf : Differentiable ℝ f) {γ : ℝ → WithLp 2 (E × ℝ)} (hγ : Continuous γ)
    {a b : WithLp 2 (E × ℝ)} (hbot : Tendsto γ atBot (𝓝 a)) (htop : Tendsto γ atTop (𝓝 b))
    {t₁ t₂ : ℝ} (hat : a.snd ≤ t₁) (ht : t₁ < t₂) (htb : t₂ ≤ b.snd)
    (hlt : ∀ z : E × ℝ, z.2 ∈ Ioo t₁ t₂ → fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) :
    ∃ s₀, {z : WithLp 2 (E × ℝ) | z.snd ∈ Ioo t₁ t₂} ∈ 𝓝 (γ s₀) ∧
      ∇ (continuationPotential C f ∘ WithLp.ofLp) (γ s₀) ≠ 0 := by
  -- The time component of `γ` takes the value `(t₁ + t₂) / 2` by the intermediate value theorem.
  have hsnd : Continuous fun z : WithLp 2 (E × ℝ) ↦ z.snd := (WithLp.sndL 2 ℝ E ℝ).continuous
  obtain ⟨s₀, hmid⟩ : (t₁ + t₂) / 2 ∈ range fun s ↦ (γ s).snd :=
    mem_range_of_exists_le_of_exists_ge (hsnd.comp hγ)
      ((((hsnd.tendsto a).comp hbot).eventually
        (eventually_lt_nhds (show a.snd < (t₁ + t₂) / 2 by linarith))).exists.imp fun _ h ↦ h.le)
      ((((hsnd.tendsto b).comp htop).eventually
        (eventually_gt_nhds (show (t₁ + t₂) / 2 < b.snd by linarith))).exists.imp fun _ h ↦ h.le)
  have hs₀ : (γ s₀).snd ∈ Ioo t₁ t₂ := by
    simp only at hmid
    rw [hmid]
    constructor <;> linarith
  exact ⟨s₀, (isOpen_Ioo.preimage hsnd).mem_nhds hs₀,
    gradient_continuationPotential_comp_ofLp_ne_zero (hf _)
      (by simpa using hlt (γ s₀).ofLp (by simpa using hs₀))⟩

omit [CompleteSpace E] in
/-- **Small slab variations keep the slab condition.** Let `f` be `C¹` with
`∂ₜ f < C t (1 - t²)` on a set `S` containing the free slab `t₁ < t < t₂`, and let `h₁, …, hₘ` be
compactly supported `C¹` functions on the `L²` product `WithLp 2 (E × ℝ)` supported in the free
slab. There is `ε > 0` such that the path `f + ∑ cᵢ hᵢ` still satisfies the slab condition on `S`
whenever every `|cᵢ| ≤ ε`. -/
theorem exists_pos_forall_fderiv_add_sum_slab_lt (hf : ContDiff ℝ 1 f) {t₁ t₂ : ℝ}
    {S : Set (E × ℝ)} (hS : ∀ z : E × ℝ, z.2 ∈ Ioo t₁ t₂ → z ∈ S)
    (hlt : ∀ z ∈ S, fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) {m : ℕ}
    {h : Fin m → WithLp 2 (E × ℝ) → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hsupp : ∀ i, tsupport (h i) ⊆ {z | z.snd ∈ Ioo t₁ t₂}) :
    ∃ ε > 0, ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) → ∀ z ∈ S,
      fderiv ℝ (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) z (0, 1) <
        C * z.2 * (1 - z.2 ^ 2) := by
  -- The variations read on `E × ℝ` are compactly supported in the free slab.
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  exact exists_pos_forall_fderiv_add_sum_apply_lt hf (φ := fun z ↦ C * z.2 * (1 - z.2 ^ 2))
    (by fun_prop) hlt (h := fun i z ↦ h i (WithLp.toLp 2 z))
    (fun i ↦ (hh i).comp WithLp.contDiff_toLp) (fun i ↦ (hc i).comp_homeomorph e.symm.toHomeomorph)
    fun i z hz ↦ hS _ (by
      simpa [e] using hsupp i (tsupport_comp_subset_preimage (h i) e.symm.continuous hz))

/-! ### Surjectivity of the universal linearization -/

variable [FiniteDimensional ℝ E]

/-- **Slab variations make continuation trajectories transverse.** Let `f` be `Cⁿ`, `2 ≤ n`, and
`γ` a negative gradient trajectory of the continuation potential `C h(t) + f(x, t)` on the `L²`
product `WithLp 2 (E × ℝ)`, from a nondegenerate critical point `a` at level `t ≤ t₁` to a
nondegenerate critical point `b` at level `t ≥ t₂`. If `∂ₜ f < C t (1 - t²)` on the free slab
`t₁ < t < t₂`, the range of the linearized operator `ξ ↦ ξ' + Hess F(γ) ξ` from `W^{1,2}` to `L²`
and the potential variations of class `Cⁿ` supported in the free slab together span `L²`. These
variations change the potential `F` only through the path `f`, and only in the free slab. -/
theorem range_trajectoryOperator_sup_potentialVariations_slab_eq_top {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hn : 2 ≤ n) {γ : ℝ → WithLp 2 (E × ℝ)}
    (hγ : IsIntegralCurve γ fun _ z ↦ -∇ (continuationPotential C f ∘ WithLp.ofLp) z)
    {a b : WithLp 2 (E × ℝ)}
    (ha : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) a)
    (hb : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) b)
    (hbot : Tendsto γ atBot (𝓝 a)) (htop : Tendsto γ atTop (𝓝 b))
    {AL : Lp (WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)) ∞
      (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (continuationPotential C f ∘ WithLp.ofLp) (γ s))
    {t₁ t₂ : ℝ} (hat : a.snd ≤ t₁) (ht : t₁ < t₂) (htb : t₂ ≤ b.snd)
    (hlt : ∀ z : E × ℝ, z.2 ∈ Ioo t₁ t₂ → fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) :
    (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔
      potentialVariations γ n {z | z.snd ∈ Ioo t₁ t₂} = ⊤ := by
  obtain ⟨s₀, hU, hcrit⟩ :=
    exists_slab_mem_nhds_and_gradient_continuationPotential_comp_ofLp_ne_zero
      (hf.differentiable (by exact_mod_cast (zero_lt_two.trans_le hn).ne')) hγ.continuous hbot
      htop hat ht htb hlt
  exact range_trajectoryOperator_sup_potentialVariations_eq_top
    (hf.continuationPotential.comp WithLp.contDiff_ofLp) hn hγ ha hb hbot htop hAL hU hcrit

/-- **Finitely many small slab variations make continuation trajectories transverse.** Under the
hypotheses of `TauCeti.range_trajectoryOperator_sup_potentialVariations_slab_eq_top`, let `f`
satisfy the slab condition `∂ₜ f < C t (1 - t²)` on a set `S` containing the free slab, for
instance on the whole open slab `0 < t < 1`. There are finitely many compactly supported `Cⁿ`
functions `h₁, …, hₘ` supported in the free slab and vanishing on `γ`, whose paths
`s ↦ ∇hᵢ(γ s)` span `L²` together with the range of the linearized operator, and an `ε > 0` such
that the path `f + ∑ cᵢ hᵢ` still satisfies the slab condition on `S` whenever every `|cᵢ| ≤ ε`. -/
theorem exists_slab_potentialVariations_range_trajectoryOperator_sup_span_eq_top {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hn : 2 ≤ n) {γ : ℝ → WithLp 2 (E × ℝ)}
    (hγ : IsIntegralCurve γ fun _ z ↦ -∇ (continuationPotential C f ∘ WithLp.ofLp) z)
    {a b : WithLp 2 (E × ℝ)}
    (ha : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) a)
    (hb : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) b)
    (hbot : Tendsto γ atBot (𝓝 a)) (htop : Tendsto γ atTop (𝓝 b))
    {AL : Lp (WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)) ∞
      (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (continuationPotential C f ∘ WithLp.ofLp) (γ s))
    {t₁ t₂ : ℝ} (hat : a.snd ≤ t₁) (ht : t₁ < t₂) (htb : t₂ ≤ b.snd) {S : Set (E × ℝ)}
    (hS : ∀ z : E × ℝ, z.2 ∈ Ioo t₁ t₂ → z ∈ S)
    (hlt : ∀ z ∈ S, fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) :
    ∃ (m : ℕ) (h : Fin m → WithLp 2 (E × ℝ) → ℝ)
      (g : Fin m → Lp (WithLp 2 (E × ℝ)) 2
        (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))),
      (∀ i, ContDiff ℝ n (h i) ∧ HasCompactSupport (h i) ∧
        tsupport (h i) ⊆ {z | z.snd ∈ Ioo t₁ t₂} ∧ (∀ s, h i (γ s) = 0) ∧
        g i =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
          fun s ↦ ∇ (h i) (γ s)) ∧
      (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤ ∧
      ∃ ε > 0, ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) → ∀ z ∈ S,
        fderiv ℝ (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) z (0, 1) <
          C * z.2 * (1 - z.2 ^ 2) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast (show (1 : ℕ∞) ≤ 2 by norm_num).trans hn
  have := (hγ.isFredholm_trajectoryOperator_hessianOperator
    ((hf.continuationPotential.comp WithLp.contDiff_ofLp).of_le (WithTop.coe_le_coe.2 hn))
    ha hb hbot htop hAL).finite_coker
  -- The potential variations are spanned by the paths of the slab variations, so finitely many
  -- of these paths span the cokernel.
  set G : Set (Lp (WithLp 2 (E × ℝ)) 2
      (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
    {g | ∃ h : WithLp 2 (E × ℝ) → ℝ, ContDiff ℝ n h ∧ HasCompactSupport h ∧
      tsupport h ⊆ {z | z.snd ∈ Ioo t₁ t₂} ∧ (∀ s, h (γ s) = 0) ∧
      g =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)}
  have hG : (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ G = ⊤ :=
    eq_top_iff.2 <| (range_trajectoryOperator_sup_potentialVariations_slab_eq_top hf hn hγ ha hb
      hbot htop hAL hat ht htb fun z hz ↦ hlt z (hS z hz)).ge.trans <| sup_le_sup_left
        (potentialVariations_le_iff.2 fun h hh hc hU hγ _ hg ↦
          Submodule.subset_span (s := G) ⟨h, hh, hc, hU, hγ, hg⟩) _
  obtain ⟨t, htG, hspan⟩ := Submodule.exists_finset_subset_sup_span_eq_top hG
  set g := fun i : Fin t.card ↦ (t.equivFin.symm i : Lp (WithLp 2 (E × ℝ)) 2
    (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)))
  have hg : range g = t :=
    (EquivLike.range_comp (Subtype.val : t → _) t.equivFin.symm).trans Subtype.range_coe
  choose h hh using fun i ↦ htG (t.equivFin.symm i).property
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_fderiv_add_sum_slab_lt (hf.of_le hn1) hS hlt
    (fun i ↦ (hh i).1.of_le hn1) (fun i ↦ (hh i).2.1) fun i ↦ (hh i).2.2.1
  exact ⟨t.card, h, g, hh, hg ▸ hspan, ε, hε, hsmall⟩

/-! ### Local parametric transversality -/

/-- **Local transversality of continuation trajectories under small slab variations.** Let `f` be
`C^{k+2}` and `γ` a negative gradient trajectory of the continuation potential
`F = C h(t) + f(x, t)` on the `L²` product `WithLp 2 (E × ℝ)`, from a nondegenerate critical point
`a` at level `t ≤ t₁` to a nondegenerate critical point `b` at level `t ≥ t₂`, with
`ind a - ind b ≤ k`. Let `f` satisfy the slab condition `∂ₜ f < C t (1 - t²)` on a set `S`
containing the free slab `t₁ < t < t₂`. Then there are finitely many compactly supported
`C^{k+2}` functions `hᵢ`, supported in the free slab and vanishing on `γ`, a neighbourhood `Q` of
`(0, 0)` in `W^{1,2}(ℝ, E × ℝ) × ℝᵐ` and a nowhere dense set `B` of parameters such that:

* for `(ξ, c) ∈ Q` the perturbed path `f + ∑ cᵢ hᵢ` still satisfies the slab condition on `S`;
* for `(ξ, c) ∈ Q` with `c ∉ B`, if `γ + ξ` is a negative gradient trajectory of the continuation
  potential of `f + ∑ cᵢ hᵢ`, then its linearized operator `ξ ↦ ξ' + Hess F_c(γ + ξ) ξ` from
  `W^{1,2}` to `L²` is onto.

The perturbed potential is the continuation potential of the perturbed path, which agrees with
`f` outside the free slab, so the perturbations stay inside the admissible continuation data. -/
theorem exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator
    {k : ℕ} (hf : ContDiff ℝ (k + 2) f) {γ : ℝ → WithLp 2 (E × ℝ)}
    (hγ : IsIntegralCurve γ fun _ z ↦ -∇ (continuationPotential C f ∘ WithLp.ofLp) z)
    {a b : WithLp 2 (E × ℝ)}
    (ha : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) a)
    (hb : IsNondegenerateCriticalPoint (continuationPotential C f ∘ WithLp.ofLp) b)
    (hbot : Tendsto γ atBot (𝓝 a)) (htop : Tendsto γ atTop (𝓝 b))
    (hk : morseIndex (continuationPotential C f ∘ WithLp.ofLp) a -
      morseIndex (continuationPotential C f ∘ WithLp.ofLp) b ≤ k)
    {t₁ t₂ : ℝ} (hat : a.snd ≤ t₁) (ht : t₁ < t₂) (htb : t₂ ≤ b.snd) {S : Set (E × ℝ)}
    (hS : ∀ z : E × ℝ, z.2 ∈ Ioo t₁ t₂ → z ∈ S)
    (hlt : ∀ z ∈ S, fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) :
    ∃ (m : ℕ) (h : Fin m → WithLp 2 (E × ℝ) → ℝ),
      (∀ i, ContDiff ℝ (k + 2) (h i) ∧ HasCompactSupport (h i) ∧
        tsupport (h i) ⊆ {z | z.snd ∈ Ioo t₁ t₂} ∧ ∀ s, h i (γ s) = 0) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp (WithLp 2 (E × ℝ)) 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))))),
          (0 : Fin m → ℝ)),
        (∀ ξ c, (ξ, c) ∈ Q → ∀ z ∈ S,
          fderiv ℝ (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) z (0, 1) <
            C * z.2 * (1 - z.2 ^ 2)) ∧
        ∃ B : Set (Fin m → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(WeakDerivStep.toZeroAtInfty (F := WithLp 2 (E × ℝ))
              ENNReal.ofNat_ne_top ξ)) (fun _ z ↦ -∇ (continuationPotential C
                (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) ∘ WithLp.ofLp) z) →
          ∀ A : Lp (WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)) ∞
              (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] (fun t ↦
              hessianOperator (continuationPotential C
                (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) ∘ WithLp.ofLp)
                (γ t + WeakDerivStep.toZeroAtInfty (F := WithLp 2 (E × ℝ))
                  ENNReal.ofNat_ne_top ξ t)) →
            Surjective (WeakDerivStep.trajectoryOperator (p := 2) A) := by
  have hn1 : (1 : WithTop ℕ∞) ≤ k + 2 := by exact_mod_cast le_add_self
  -- The trajectory crosses the free slab at a regular point of the continuation potential.
  obtain ⟨s₀, hU, hcrit⟩ :=
    exists_slab_mem_nhds_and_gradient_continuationPotential_comp_ofLp_ne_zero
      ((hf.of_le hn1).differentiable one_ne_zero) hγ.continuous hbot htop hat ht htb
      fun z hz ↦ hlt z (hS z hz)
  -- Local transversality under potential variations localized in the free slab.
  obtain ⟨m, h, hh, Q, hQ, B, hB, hQB⟩ :=
    hγ.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb
      (hf.continuationPotential.comp WithLp.contDiff_ofLp) ha hb hbot htop hk hU hcrit
  -- Small multiples of these variations keep the slab condition.
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_fderiv_add_sum_slab_lt (hf.of_le hn1) hS hlt
    (fun i ↦ (hh i).1.of_le hn1) (fun i ↦ (hh i).2.1) fun i ↦ (hh i).2.2.1
  -- The perturbed potential is the continuation potential of the perturbed path.
  have hF (c : Fin m → ℝ) : continuationPotential C (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z))
      ∘ WithLp.ofLp = perturb (continuationPotential C f ∘ WithLp.ofLp) h (WithLp.toLp 2 c) := by
    funext z
    simp [continuationPotential_apply, add_assoc]
  refine ⟨m, h, fun i ↦ ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩,
    Q ∩ Prod.snd ⁻¹' Metric.ball 0 ε,
    inter_mem hQ (continuous_snd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)),
    fun ξ c hξc ↦ hsmall c fun i ↦ ?_, B, hB, fun ξ c hξc hc hint A hA ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm c i).trans (mem_ball_zero_iff.1 hξc.2).le
  rw [hF] at hint hA
  exact hQB ξ c hξc.1 hc hint A hA

/-- **Local transversality of the continuation trajectories from `f₀` to `f₁`.** Let `f` be a
`C^{k+2}` path of functions on `E`, independent of the time `t` near `(p, 0)` and `(q, 1)`, where
`p` is a nondegenerate critical point of `f₀ = f (·, 0)` and `q` one of `f₁ = f (·, 1)` with
`ind p + 1 - ind q ≤ k`, and let `C > 0` satisfy the slab condition `∂ₜ f < C t (1 - t²)` on the
open slab `0 < t < 1`. Let `γ` be a negative gradient trajectory of the continuation potential
`C h(t) + f(x, t)` on the `L²` product `WithLp 2 (E × ℝ)` from `(p, 0)` to `(q, 1)`, and
`0 ≤ t₁ < t₂ ≤ 1` a free slab. Then the conclusion of
`TauCeti.exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator`
holds with `S` the open slab: finitely many variations of `f` supported in the free slab, small
enough to keep the slab condition, make the trajectories near `γ` of the perturbed continuation
potentials transverse, outside a nowhere dense set of parameters. The index of the linearized
operator along `γ` is `ind p + 1 - ind q`, since the ends `(p, 0)` and `(q, 1)` of the continuation
potential have Morse indices `ind p + 1` and `ind q`. -/
theorem exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator_of_ends
    (hC : 0 < C) {k : ℕ} (hf : ContDiff ℝ (k + 2) f) {p q : E}
    (hf₀ : ∀ᶠ z in 𝓝 (p, 0), f z = f (z.1, 0)) (hf₁ : ∀ᶠ z in 𝓝 (q, 1), f z = f (z.1, 1))
    (hp : IsNondegenerateCriticalPoint (fun x ↦ f (x, 0)) p)
    (hq : IsNondegenerateCriticalPoint (fun x ↦ f (x, 1)) q)
    (hk : morseIndex (fun x ↦ f (x, 0)) p + 1 - morseIndex (fun x ↦ f (x, 1)) q ≤ k)
    {γ : ℝ → WithLp 2 (E × ℝ)}
    (hγ : IsIntegralCurve γ fun _ z ↦ -∇ (continuationPotential C f ∘ WithLp.ofLp) z)
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (p, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (q, 1))))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (ht₂ : t₂ ≤ 1)
    (hlt : ∀ z : E × ℝ, z.2 ∈ Ioo 0 1 → fderiv ℝ f z (0, 1) < C * z.2 * (1 - z.2 ^ 2)) :
    ∃ (m : ℕ) (h : Fin m → WithLp 2 (E × ℝ) → ℝ),
      (∀ i, ContDiff ℝ (k + 2) (h i) ∧ HasCompactSupport (h i) ∧
        tsupport (h i) ⊆ {z | z.snd ∈ Ioo t₁ t₂} ∧ ∀ s, h i (γ s) = 0) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp (WithLp 2 (E × ℝ)) 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))))),
          (0 : Fin m → ℝ)),
        (∀ ξ c, (ξ, c) ∈ Q → ∀ z : E × ℝ, z.2 ∈ Ioo 0 1 →
          fderiv ℝ (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) z (0, 1) <
            C * z.2 * (1 - z.2 ^ 2)) ∧
        ∃ B : Set (Fin m → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(WeakDerivStep.toZeroAtInfty (F := WithLp 2 (E × ℝ))
              ENNReal.ofNat_ne_top ξ)) (fun _ z ↦ -∇ (continuationPotential C
                (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) ∘ WithLp.ofLp) z) →
          ∀ A : Lp (WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ)) ∞
              (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] (fun t ↦
              hessianOperator (continuationPotential C
                (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) ∘ WithLp.ofLp)
                (γ t + WeakDerivStep.toZeroAtInfty (F := WithLp 2 (E × ℝ))
                  ENNReal.ofNat_ne_top ξ t)) →
            Surjective (WeakDerivStep.trajectoryOperator (p := 2) A) := by
  have hF2 : ContDiff ℝ 2 (continuationPotential C f) :=
    hf.continuationPotential.of_le (by exact_mod_cast le_add_self)
  -- The reading `WithLp.ofLp` of the `L²` product has invertible derivative, so the ends keep
  -- their nondegeneracy and their Morse indices on the `L²` product.
  have hφ (z : WithLp 2 (E × ℝ)) : ContDiffAt ℝ 2 WithLp.ofLp z := WithLp.contDiff_ofLp.contDiffAt
  have hinv (z : WithLp 2 (E × ℝ)) :
      (fderiv ℝ (WithLp.ofLp (p := 2) (V := E × ℝ)) z).IsInvertible :=
    ⟨WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ,
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).hasFDerivAt (x := z)).fderiv.symm⟩
  have hp' := (isNondegenerateCriticalPoint_continuationPotential_zero_iff hC.ne' hf₀).2 hp
  have hq' := (isNondegenerateCriticalPoint_continuationPotential_one_iff hC.ne' hf₁).2 hq
  have hind {z : E × ℝ} (hz : IsNondegenerateCriticalPoint (continuationPotential C f) z) :
      morseIndex (continuationPotential C f ∘ WithLp.ofLp) (WithLp.toLp 2 z) =
        morseIndex (continuationPotential C f) z :=
    morseIndex_comp hF2.contDiffAt (hφ _) hz.fderiv_eq_zero (hinv _)
  refine exists_slab_potentialVariations_isNowhereDense_forall_surjective_trajectoryOperator hf hγ
    (hp'.comp (φ := WithLp.ofLp) (b := WithLp.toLp 2 (p, 0)) (hφ _) (hinv _))
    (hq'.comp (φ := WithLp.ofLp) (b := WithLp.toLp 2 (q, 1)) (hφ _) (hinv _)) hbot htop ?_
    ht₁ ht ht₂    (S := {z | z.2 ∈ Ioo 0 1}) (fun z hz ↦ ⟨ht₁.trans_lt hz.1, hz.2.trans_le ht₂⟩) hlt
  rw [hind hp', hind hq', morseIndex_continuationPotential_zero hC hf₀ hp.contDiffAt,
    morseIndex_continuationPotential_one hC.le hf₁ hq.contDiffAt]
  exact hk

end TauCeti
