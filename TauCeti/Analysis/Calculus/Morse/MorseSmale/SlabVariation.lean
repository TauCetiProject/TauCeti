/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.ContinuationPotential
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
of the trajectory equation onto, and that finitely many of them suffice, all small enough to keep
the slab condition.

* **Every continuation trajectory crosses the free slab at a regular point.** The time component
  of a trajectory from a point at level `t ≤ t₁` to a point at level `t ≥ t₂` takes the value
  `(t₁ + t₂) / 2` by the intermediate value theorem, and there the derivative of `F` in the time
  direction is `-C t (1 - t²) + ∂ₜ f < 0`
  (`TauCeti.gradient_continuationPotential_comp_ofLp_ne_zero`), so the gradient does not vanish.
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
  `TauCeti.exists_slab_potentialVariations_range_trajectoryOperator_sup_span_eq_top`). This keeps
  the perturbed family of paths inside the space of admissible continuation data.

## Main results

* `TauCeti.exists_pos_forall_fderiv_add_sum_apply_lt`: small combinations of compactly supported
  variations on the `L²` product keep a strict bound `∂ᵥ f < φ`, such as the slab condition.
* `TauCeti.gradient_continuationPotential_comp_ofLp_ne_zero`: the continuation potential on the
  `L²` product has no critical point where the slab condition holds.
* `TauCeti.range_trajectoryOperator_sup_potentialVariations_slab_eq_top`: the range of the
  linearized operator along a continuation trajectory and the potential variations supported in
  the free slab span `L²(ℝ, E × ℝ)`.
* `TauCeti.exists_slab_potentialVariations_range_trajectoryOperator_sup_span_eq_top`: finitely
  many such variations suffice, and every small combination of them keeps the slab condition.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps from the product potential).
* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {C : ℝ} {f : E × ℝ → ℝ}

section NormedSpace

variable [NormedSpace ℝ E]

/-! ### Strict bounds on the derivative are open under small variations -/

/-- **Small combinations of compactly supported variations keep a strict derivative bound.** Let
`f` be `C¹`, `φ` continuous and `v` a direction with `∂ᵥ f < φ` on a set `S`, and let
`h₁, …, hₘ` be compactly supported `C¹` functions on the `L²` product `WithLp 2 (E × ℝ)` whose
supports lie over `S`. There is `ε > 0` such that `∂ᵥ (f + ∑ cᵢ hᵢ) < φ` on `S` whenever every
`|cᵢ| ≤ ε`. For the slab condition take `φ (x, t) = C t (1 - t²)` and `v = (0, 1)`. -/
theorem exists_pos_forall_fderiv_add_sum_apply_lt (hf : ContDiff ℝ 1 f) {φ : E × ℝ → ℝ}
    (hφ : Continuous φ) {v : E × ℝ} {S : Set (E × ℝ)} (hlt : ∀ z ∈ S, fderiv ℝ f z v < φ z)
    {m : ℕ} {h : Fin m → WithLp 2 (E × ℝ) → ℝ} (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hS : ∀ i, ∀ w ∈ tsupport (h i), w.ofLp ∈ S) :
    ∃ ε > 0, ∀ c : Fin m → ℝ, (∀ i, |c i| ≤ ε) → ∀ z ∈ S,
      fderiv ℝ (f + fun z ↦ ∑ i, c i * h i (WithLp.toLp 2 z)) z v < φ z := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  -- The supports lie in the compact set `K`, the union of the supports read in `E × ℝ`.
  set K : Set (E × ℝ) := e '' ⋃ i, tsupport (h i)
  have hK : IsCompact K := (isCompact_iUnion fun i ↦ hc i).image e.continuous
  have hmemK {z : E × ℝ} {i : Fin m} (hz : WithLp.toLp 2 z ∈ tsupport (h i)) : z ∈ K :=
    ⟨WithLp.toLp 2 z, mem_iUnion.2 ⟨i, hz⟩, by simp [e]⟩
  have hKS : K ⊆ S :=
    image_subset_iff.2 (iUnion_subset fun i w hw ↦ by simpa [e] using hS i w hw)
  obtain ⟨ε₀, hε₀, hA⟩ := hK.exists_pos_forall_fderiv_add_apply_lt hf hφ hlt hKS
  -- A common bound `M'` for the derivatives of the `hᵢ` in the direction `v`.
  choose M hM using fun i ↦
    ((hh i).continuous_fderiv one_ne_zero).bounded_above_of_compact_support ((hc i).fderiv ℝ)
  set M' := (∑ i, max (M i) 0) * ‖WithLp.toLp 2 v‖
  have hM' (i : Fin m) (w : WithLp 2 (E × ℝ)) : |fderiv ℝ (h i) w (WithLp.toLp 2 v)| ≤ M' := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (h i) w).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((hM i w).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (f := fun i ↦ max (M i) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i)))) (norm_nonneg _))
  have hden : 0 < m * M' + 1 := add_pos_of_nonneg_of_pos (mul_nonneg m.cast_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (norm_nonneg _))) one_pos
  have hD (i : Fin m) (z : E × ℝ) : HasFDerivAt (fun z ↦ h i (WithLp.toLp 2 z))
      ((fderiv ℝ (h i) (WithLp.toLp 2 z)).comp (e.symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ))) z :=
    ((hh i).differentiable one_ne_zero _).hasFDerivAt.comp z e.symm.hasFDerivAt
  refine ⟨ε₀ / (m * M' + 1), div_pos hε₀ hden, fun c hcε ↦ hA _ ?_ ?_ fun z ↦ ?_⟩
  · exact fun z ↦ (HasFDerivAt.fun_sum fun i _ ↦ (hD i z).const_mul (c i)).differentiableAt
  · refine closure_minimal (fun z hz ↦ ?_) hK.isClosed
    by_contra hzK
    refine hz (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hzK (hmemK h'), mul_zero]
  · -- The derivative of the combination in the direction `v` is `∑ cᵢ ∂ᵥ hᵢ`, bounded by `m ε M'`.
    rw [(HasFDerivAt.fun_sum fun i _ ↦ (hD i z).const_mul (c i)).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply, smul_eq_mul]
    have hterm (i : Fin m) :
        |c i * fderiv ℝ (h i) (WithLp.toLp 2 z) (WithLp.toLp 2 v)| ≤
          ε₀ / (m * M' + 1) * M' := by
      rw [abs_mul]
      exact mul_le_mul (hcε i) (hM' i _) (abs_nonneg _) (div_pos hε₀ hden).le
    calc |∑ i, c i * fderiv ℝ (h i) (WithLp.toLp 2 z) (WithLp.toLp 2 v)|
        ≤ ∑ i : Fin m, ε₀ / (m * M' + 1) * M' :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
      _ = ε₀ * (m * M' / (m * M' + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ε₀ * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one hden).2 (lt_add_one _)) hε₀
      _ = ε₀ := mul_one ε₀

end NormedSpace

variable [InnerProductSpace ℝ E] [CompleteSpace E]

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
  -- The time component of `γ` takes the value `(t₁ + t₂) / 2` by the intermediate value theorem.
  have hsnd : Continuous fun z : WithLp 2 (E × ℝ) ↦ z.snd := (WithLp.sndL 2 ℝ E ℝ).continuous
  obtain ⟨s₀, hmid⟩ : (t₁ + t₂) / 2 ∈ range fun s ↦ (γ s).snd :=
    mem_range_of_exists_le_of_exists_ge (hsnd.comp hγ.continuous)
      ((((hsnd.tendsto a).comp hbot).eventually
        (eventually_lt_nhds (show a.snd < (t₁ + t₂) / 2 by linarith))).exists.imp fun _ h ↦ h.le)
      ((((hsnd.tendsto b).comp htop).eventually
        (eventually_gt_nhds (show (t₁ + t₂) / 2 < b.snd by linarith))).exists.imp fun _ h ↦ h.le)
  have hs₀ : (γ s₀).snd ∈ Ioo t₁ t₂ := by
    simp only at hmid
    rw [hmid]
    constructor <;> linarith
  have hcrit : ∇ (continuationPotential C f ∘ WithLp.ofLp) (γ s₀) ≠ 0 :=
    gradient_continuationPotential_comp_ofLp_ne_zero (hf.differentiable
      (by exact_mod_cast (zero_lt_two.trans_le hn).ne') _)
      (by simpa using hlt (γ s₀).ofLp (by simpa using hs₀))
  have hU : {z : WithLp 2 (E × ℝ) | z.snd ∈ Ioo t₁ t₂} ∈ 𝓝 (γ s₀) :=
    (isOpen_Ioo.preimage (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds hs₀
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
  have hg : range g = t := by
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (t.equivFin.symm i).property,
      fun hx ↦ ⟨t.equivFin ⟨x, hx⟩, by simp [g]⟩⟩
  choose h hh using fun i ↦ htG (t.equivFin.symm i).property
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_fderiv_add_sum_apply_lt (hf.of_le hn1)
    (φ := fun z ↦ C * z.2 * (1 - z.2 ^ 2)) (by fun_prop) hlt (fun i ↦ (hh i).1.of_le hn1)
    (fun i ↦ (hh i).2.1)
    fun i w hw ↦ hS _ (by simpa using (hh i).2.2.1 hw)
  exact ⟨t.card, h, g, hh, hg ▸ hspan, ε, hε, hsmall⟩

end TauCeti
