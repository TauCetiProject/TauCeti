/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.Extension.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.Density
import TauCeti.Probability.Process.SimpleProcess.DominatedInduction
import TauCeti.Probability.Process.SimpleProcess.Map

/-!
# Associativity of the stochastic integral

Let `I` be an extension of the elementary integral against a process `X`, and `V` a predictable
process of its domain. The process `I V` is itself an integrator: this file shows that integrating
`W` against `I V` amounts to integrating the product of `W` and `V` against `X`,
`∫ W d(∫ V dX) = ∫ W V dX`.

The products are given by continuous bilinear maps. If `B₂` pairs `V` with `X`, `B₁` pairs `W` with
the integral of `V`, `B₃` is the product of `W` and `V`, and `B₄` pairs this product with `X`, the
condition on them is `B₁ w (B₂ v x) = B₄ (B₃ w v) x`. Then `W ↦ I' (B₃ W V)`, where `I'` is an
extension for `B₄` against `X`, is an extension of the elementary integral for `B₁` against `I V`
(`TauCeti.IsElementaryIntegralExtension.integral_integrator`). In particular the elementary integral
against `I V` satisfies the dominated convergence theorem. Associativity for arbitrary extensions
follows from the uniqueness of the extension.

For real-valued `W` and the scalar multiplication, `I' = I` and the domain of the extension is the
set of the predictable `K` such that `K • V` belongs to the domain of `I`.

## Main statements

* `TauCeti.IsElementaryIntegralExtension.indist_bilin_simple`: associativity when `W` is a simple
  process.
* `TauCeti.IsElementaryIntegralExtension.integral_integrator`,
  `TauCeti.IsElementaryIntegralExtension.smul_integral_integrator`: the extension of the elementary
  integral against `I V`, for a general product and for real-valued integrands.
* `TauCeti.IsElementaryIntegralExtension.indist_assoc`,
  `TauCeti.IsElementaryIntegralExtension.indist_smul_assoc`: **associativity** of the stochastic
  integral, for arbitrary extensions.

## Implementation notes

The domains of the extensions for `B₂` and for `B₄` are unrelated. The theorems for a general
product therefore assume that `V` is dominated in norm by a predictable process `Φ` of the domain
for `B₄`, so that `B₃ W V` belongs to this domain for every simple process `W`. The domain of the
extension against `I V` consists of the predictable `W` such that `‖W‖ ‖V‖`, rather than `‖B₃ W V‖`,
is dominated: a bound on `B₃ W V` gives no bound on `B₃ W' V` for `‖W'‖ ≤ ‖W‖`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.

## Provenance

The statements follow brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Integral/Associativity.lean` by Rémy Degenne, declarations
`SimpleProcess.ae_integral_stochIntegral` and `ae_stochIntegral_stochIntegral`. They are about the
integral built from a control process of the integrator; here the extensions of the elementary
integral are arbitrary. The proofs were written for this file from the mathematics.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology TauCeti.SimpleProcess

namespace TauCeti.IsElementaryIntegralExtension

variable {ι Ω E₁ E₂ E₃ F G H : Type*} [LinearOrder ι] [OrderBot ι]
  [(atTop : Filter ι).IsCountablyGenerated] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {B₁ : E₁ →L[ℝ] H →L[ℝ] G} {B₂ : E₂ →L[ℝ] F →L[ℝ] H} {B₃ : E₁ →L[ℝ] E₂ →L[ℝ] E₃}
  {B₄ : E₃ →L[ℝ] F →L[ℝ] G}
  {X : ι → Ω → F} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
  {I : (ι → Ω → E₂) → ι → Ω → H} {S : Set (ι → Ω → E₂)}
  {I' : (ι → Ω → E₃) → ι → Ω → G} {S' : Set (ι → Ω → E₃)}
  {J : (ι → Ω → E₁) → ι → Ω → G} {T : Set (ι → Ω → E₁)}
  {V : ι → Ω → E₂} {W : ι → Ω → E₁} {Φ : ι → Ω → E₃}

omit [(atTop : Filter ι).IsCountablyGenerated] in
/-- The bound of `B₃ w v` used to apply the dominated convergence theorem to processes `B₃ W V`. -/
private theorem norm_bilin_le_norm_smul (B₃ : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {w : E₁} {v : E₂} {φ : E₃}
    (h : ‖w‖ * ‖v‖ ≤ ‖φ‖) : ‖B₃ w v‖ ≤ ‖‖B₃‖ • φ‖ := by
  refine (B₃.le_opNorm₂ w v).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg B₃), mul_assoc]
  gcongr

omit [(atTop : Filter ι).IsCountablyGenerated] [NormedSpace ℝ E₂] in
/-- If `V` is dominated by `Φ`, then `‖W‖ ‖V‖` is dominated by a multiple of `Φ`, for `W` simple. -/
private theorem norm_mul_norm_le_norm_smul {W : SimpleProcess E₁ 𝓕} {C : ℝ}
    (hC : ∀ t ω, ‖W t ω‖ ≤ C) (h : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) (t : ι) (ω : Ω) :
    ‖W t ω‖ * ‖V t ω‖ ≤ ‖(C • Φ) t ω‖ := by
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((hC t ω).trans (le_abs_self C)) (h t ω) (norm_nonneg _) (abs_nonneg C)

/-- If the product of the norms of two predictable processes `W` and `V` is dominated by a process
of the domain, then the process `B₃ W V` belongs to the domain. -/
theorem bilin_mem_of_norm_mul_norm_le (hI' : IsElementaryIntegralExtension B₄ X 𝓕 P I' S')
    (hW : IsStronglyPredictable 𝓕 W) (hV : IsStronglyPredictable 𝓕 V) (hΦ : Φ ∈ S')
    (h : ∀ t ω, ‖W t ω‖ * ‖V t ω‖ ≤ ‖Φ t ω‖) : (fun t ω ↦ B₃ (W t ω) (V t ω)) ∈ S' := by
  refine hI'.mem_of_norm_le (hW.continuous_comp₂ hV B₃.continuous₂) (hI'.smul_mem ‖B₃‖ hΦ)
    fun t ω ↦ norm_bilin_le_norm_smul B₃ (h t ω)

/-- An identity `Z n = W ●[B₁] Y n` between processes passes to the limits uniformly on compacts in
probability. -/
private theorem indist_integral_of_tendstoUcp (W : SimpleProcess E₁ 𝓕) {Y : ℕ → ι → Ω → H}
    {Y' : ι → Ω → H} {Z : ℕ → ι → Ω → G} {Z' : ι → Ω → G} (hY : TendstoUcp P Y Y')
    (hZ : TendstoUcp P Z Z') (h : ∀ n, Z n ≡ᵐ[P] (W ●[B₁] Y n)) : Z' ≡ᵐ[P] (W ●[B₁] Y') := by
  obtain ⟨φ, hφ, hφ_lim⟩ := hY.exists_subseq_ae_tendstoUniformlyOn
  obtain ⟨ψ, hψ, hψ_lim⟩ := (hZ.comp hφ.tendsto_atTop).exists_subseq_ae_tendstoUniformlyOn
  filter_upwards [hφ_lim, hψ_lim, ae_all_iff.2 h] with ω hYω hZω hω t
  refine tendsto_nhds_unique ((hZω t).tendsto_at Set.self_mem_Iic) ?_
  simp only [hω _ t]
  exact (W.tendsto_integral_apply fun s hs ↦ (hYω t).tendsto_at hs).comp hψ.tendsto_atTop

/-- Associativity for a simple multiplier, when `E₃` is nontrivial. -/
private theorem indist_bilin_simple_of_nontrivial [Nontrivial E₃]
    (hI : IsElementaryIntegralExtension B₂ X 𝓕 P I S)
    (hI' : IsElementaryIntegralExtension B₄ X 𝓕 P I' S')
    (hB : ∀ w v x, B₁ w (B₂ v x) = B₄ (B₃ w v) x) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hΦ : Φ ∈ S') (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) (W : SimpleProcess E₁ 𝓕) :
    I' (fun t ω ↦ B₃ (W t ω) (V t ω)) ≡ᵐ[P] (W ●[B₁] I V) := by
  obtain ⟨C, hC⟩ := W.exists_norm_coe_le
  refine (hV.induction_of_dominated
    (D := {Φ : ι → Ω → ℝ | (∃ Φ₁ ∈ S, ∀ t ω, ‖Φ t ω‖ ≤ ‖Φ₁ t ω‖) ∧
      ∃ Φ₂ ∈ S', ∀ t ω, ‖Φ t ω‖ ≤ ‖Φ₂ t ω‖}) (Φ := fun t ω ↦ ‖V t ω‖)
    (motive := fun V ↦ (V ∈ S ∧ (fun t ω ↦ B₃ (W t ω) (V t ω)) ∈ S') ∧
      I' (fun t ω ↦ B₃ (W t ω) (V t ω)) ≡ᵐ[P] (W ●[B₁] I V))
    (fun U ↦ ?_) (fun U ↦ ?_) (fun V₁ V₂ _ _ ⟨⟨h₁, h₁'⟩, h₁_eq⟩ ⟨⟨h₂, h₂'⟩, h₂_eq⟩ ↦ ?_)
    (fun U V Ψ _ ⟨⟨Φ₁, hΦ₁, hΨ₁⟩, Φ₂, hΦ₂, hΨ₂⟩ h_le h_lim hU_eq ↦ ?_)
    ⟨⟨V, hVS, fun t ω ↦ (norm_norm _).le⟩, Φ, hΦ, fun t ω ↦ (norm_norm _).trans_le (hVΦ t ω)⟩
    fun t ω ↦ (norm_norm _).ge).2
  · obtain ⟨U', hU'⟩ := U.exists_forall_norm_le_norm (E' := E₃)
    exact ⟨fun t ω ↦ ‖U t ω‖, ⟨⟨U, hI.mem_simple U, fun t ω ↦ (norm_norm _).le⟩, U',
      hI'.mem_simple U', fun t ω ↦ (norm_norm _).trans_le (hU' t ω)⟩, fun t ω ↦ (norm_norm _).ge⟩
  · have h_coe : (fun t ω ↦ B₃ (W t ω) (U t ω)) = ⇑(W.map₂ B₃ U) := (W.coe_map₂ B₃ U).symm
    rw [h_coe]
    refine ⟨⟨hI.mem_simple U, hI'.mem_simple _⟩, (hI'.simple _).trans ?_⟩
    filter_upwards [hI.simple U] with ω hω t
    rw [← W.integral_assoc hB U X]
    exact (W.integral_apply_congr fun s _ ↦ hω s).symm
  · have h_eq : (fun t ω ↦ B₃ (W t ω) ((V₁ + V₂) t ω)) =
        (fun t ω ↦ B₃ (W t ω) (V₁ t ω)) + fun t ω ↦ B₃ (W t ω) (V₂ t ω) := by
      ext t ω
      simp
    rw [h_eq]
    refine ⟨⟨hI.add_mem h₁ h₂, hI'.add_mem h₁' h₂'⟩, (hI'.add h₁' h₂').trans ?_⟩
    filter_upwards [h₁_eq, h₂_eq, hI.add h₁ h₂] with ω hω₁ hω₂ hω t
    rw [Pi.add_apply, Pi.add_apply, hω₁ t, hω₂ t, W.integral_apply_congr fun s _ ↦ hω s,
      W.integral_add_right, Pi.add_apply, Pi.add_apply]
  · have h_leS (n : ℕ) (t : ι) (ω : Ω) := (h_le n t ω).trans (hΨ₁ t ω)
    have h_leS' (n : ℕ) (t : ι) (ω : Ω) : ‖B₃ (W t ω) (U n t ω)‖ ≤ ‖(‖B₃‖ • C • Φ₂) t ω‖ :=
      norm_bilin_le_norm_smul B₃
        (norm_mul_norm_le_norm_smul hC (fun t ω ↦ (h_le n t ω).trans (hΨ₂ t ω)) t ω)
    have h_limS' (t : ι) (ω : Ω) :
        Tendsto (fun n ↦ B₃ (W t ω) (U n t ω)) atTop (𝓝 (B₃ (W t ω) (V t ω))) :=
      ((B₃ (W t ω)).continuous.tendsto _).comp (h_lim t ω)
    have hΦ₂' := hI'.smul_mem ‖B₃‖ (hI'.smul_mem C hΦ₂)
    refine ⟨⟨hI.mem_of_tendsto (fun n ↦ (hU_eq n).1.1) hΦ₁ h_leS h_lim,
      hI'.mem_of_tendsto (fun n ↦ (hU_eq n).1.2) hΦ₂' h_leS' h_limS'⟩, ?_⟩
    exact indist_integral_of_tendstoUcp W
      (hI.tendstoUcp (fun n ↦ (hU_eq n).1.1) hΦ₁ h_leS h_lim)
      (hI'.tendstoUcp (fun n ↦ (hU_eq n).1.2) hΦ₂' h_leS' h_limS') fun n ↦ (hU_eq n).2

/-- **Associativity, for a simple multiplier.** If `B₁ w (B₂ v x) = B₄ (B₃ w v) x`, and if the
predictable process `V` belongs to the domain of `I` and is dominated by a process `Φ` of the domain
of `I'`, then the integral of `B₃ W V` against `X` is the elementary integral of the simple process
`W` against the integral of `V`. -/
theorem indist_bilin_simple (hI : IsElementaryIntegralExtension B₂ X 𝓕 P I S)
    (hI' : IsElementaryIntegralExtension B₄ X 𝓕 P I' S')
    (hB : ∀ w v x, B₁ w (B₂ v x) = B₄ (B₃ w v) x) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hΦ : Φ ∈ S') (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) (W : SimpleProcess E₁ 𝓕) :
    I' (fun t ω ↦ B₃ (W t ω) (V t ω)) ≡ᵐ[P] (W ●[B₁] I V) := by
  rcases subsingleton_or_nontrivial E₃ with hE | hE
  · -- the process `V` vanishes
    obtain rfl : V = 0 := by
      ext t ω
      simpa [Subsingleton.elim (Φ t ω) 0] using hVΦ t ω
    have h0 : (fun t ω ↦ B₃ (W t ω) ((0 : ι → Ω → E₂) t ω)) = 0 := Subsingleton.elim _ _
    rw [h0]
    filter_upwards [hI'.zero, hI.zero] with ω h₁ h₂ t
    rw [h₁ t, W.integral_apply_congr fun s _ ↦ h₂ s, SimpleProcess.integral_zero_right]
  exact hI.indist_bilin_simple_of_nontrivial hI' hB hV hVS hΦ hVΦ W

/-- **The integral as an integrator.** Let `I` and `I'` be extensions of the elementary integral
against `X`, for `B₂` and for `B₄`, and let `V` be a predictable process of the domain of `I`,
dominated by a predictable process `Φ` of the domain of `I'`. If `B₁ w (B₂ v x) = B₄ (B₃ w v) x`,
then `W ↦ I' (B₃ W V)` is an extension of the elementary integral for `B₁` against `I V`, on the
predictable processes `W` such that `‖W‖ ‖V‖` is dominated by a predictable process of the domain
of `I'`. -/
theorem integral_integrator (hI : IsElementaryIntegralExtension B₂ X 𝓕 P I S)
    (hI' : IsElementaryIntegralExtension B₄ X 𝓕 P I' S')
    (hB : ∀ w v x, B₁ w (B₂ v x) = B₄ (B₃ w v) x) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hΦ : IsStronglyPredictable 𝓕 Φ) (hΦS : Φ ∈ S') (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) :
    IsElementaryIntegralExtension B₁ (I V) 𝓕 P (fun W ↦ I' fun t ω ↦ B₃ (W t ω) (V t ω))
      {W | IsStronglyPredictable 𝓕 W ∧ ∃ Ψ ∈ S', IsStronglyPredictable 𝓕 Ψ ∧
        ∀ t ω, ‖W t ω‖ * ‖V t ω‖ ≤ ‖Ψ t ω‖} := by
  have h_mem {W : ι → Ω → E₁} (hW : IsStronglyPredictable 𝓕 W ∧ ∃ Ψ ∈ S',
      IsStronglyPredictable 𝓕 Ψ ∧ ∀ t ω, ‖W t ω‖ * ‖V t ω‖ ≤ ‖Ψ t ω‖) :
      (fun t ω ↦ B₃ (W t ω) (V t ω)) ∈ S' :=
    let ⟨hWp, _, hΨS, _, h⟩ := hW
    hI'.bilin_mem_of_norm_mul_norm_le hWp hV hΨS h
  exact {
    mem_simple W := by
      obtain ⟨C, hC⟩ := W.exists_norm_coe_le
      exact ⟨W.isStronglyPredictable, C • Φ, hI'.smul_mem C hΦS, hΦ.const_smul C,
        norm_mul_norm_le_norm_smul hC hVΦ⟩
    simple := hI.indist_bilin_simple hI' hB hV hVS hΦS hVΦ
    add_mem := by
      rintro W W' ⟨hW, Ψ, hΨS, hΨ, h⟩ ⟨hW', Ψ', hΨS', hΨ', h'⟩
      obtain ⟨Ξ, hΞS, hΞ, hΞ_le⟩ := hI'.exists_norm_add_norm_le hΨ hΨS hΨ' hΨS'
      refine ⟨hW.add hW', Ξ, hΞS, hΞ, fun t ω ↦ le_trans ?_ (hΞ_le t ω)⟩
      refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
      rw [add_mul]
      exact add_le_add (h t ω) (h' t ω)
    add hW hW' := by
      simpa only [Pi.add_def, map_add, add_apply] using hI'.add (h_mem hW) (h_mem hW')
    smul_mem := by
      rintro W c ⟨hW, Ψ, hΨS, hΨ, h⟩
      refine ⟨hW.const_smul c, c • Ψ, hI'.smul_mem c hΨS, hΨ.const_smul c, fun t ω ↦ ?_⟩
      simp only [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h t ω) (norm_nonneg c)
    smul c hW := by
      simpa only [Pi.smul_def, map_smul, smul_apply] using hI'.smul c (h_mem hW)
    congr hW hW' h := hI'.congr (h_mem hW) (h_mem hW') <| by
      filter_upwards [h] with ω hω t
      rw [hω t]
    mem_of_tendsto := by
      rintro W W' Φ' hW ⟨-, Ψ, hΨS, hΨ, h⟩ h_le h_lim
      refine ⟨.of_stronglyMeasurable_uncurry <| stronglyMeasurable_of_tendsto
        (f := fun n ↦ Function.uncurry (W n)) atTop (fun n ↦ (hW n).1.stronglyMeasurable_uncurry)
        (tendsto_pi_nhds.2 fun p ↦ h_lim p.1 p.2), Ψ, hΨS, hΨ, fun t ω ↦ ?_⟩
      exact le_of_tendsto ((h_lim t ω).norm.mul_const _) (.of_forall fun n ↦
        (mul_le_mul_of_nonneg_right (h_le n t ω) (norm_nonneg _)).trans (h t ω))
    tendstoUcp := by
      rintro W W' Φ' hW ⟨-, Ψ, hΨS, -, h⟩ h_le h_lim
      exact hI'.tendstoUcp (Φ := ‖B₃‖ • Ψ) (fun n ↦ h_mem (hW n)) (hI'.smul_mem ‖B₃‖ hΨS)
        (fun n t ω ↦ norm_bilin_le_norm_smul B₃ ((mul_le_mul_of_nonneg_right (h_le n t ω)
          (norm_nonneg _)).trans (h t ω)))
        fun t ω ↦ ((B₃.flip (V t ω)).continuous.tendsto _).comp (h_lim t ω) }

/-- **Associativity of the stochastic integral.** Let `J` be any extension of the elementary
integral for `B₁` against `I V`, where `I` is an extension for `B₂` against `X`. If
`B₁ w (B₂ v x) = B₄ (B₃ w v) x`, then `J W = I' (B₃ W V)` up to indistinguishability, for every
extension `I'` for `B₄` against `X` and every predictable `W` in the domain of `J` such that
`‖W‖ ‖V‖` is dominated by a predictable process `Ψ` of the domain of `I'`. The process `V` is
assumed to be dominated by a predictable process `Φ` of this domain. -/
theorem indist_assoc (hJ : IsElementaryIntegralExtension B₁ (I V) 𝓕 P J T)
    (hI : IsElementaryIntegralExtension B₂ X 𝓕 P I S)
    (hI' : IsElementaryIntegralExtension B₄ X 𝓕 P I' S')
    (hB : ∀ w v x, B₁ w (B₂ v x) = B₄ (B₃ w v) x) (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S)
    (hΦ : IsStronglyPredictable 𝓕 Φ) (hΦS : Φ ∈ S') (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖)
    (hW : IsStronglyPredictable 𝓕 W) (hWT : W ∈ T) {Ψ : ι → Ω → E₃}
    (hΨ : IsStronglyPredictable 𝓕 Ψ) (hΨS : Ψ ∈ S')
    (hWΨ : ∀ t ω, ‖W t ω‖ * ‖V t ω‖ ≤ ‖Ψ t ω‖) :
    J W ≡ᵐ[P] I' fun t ω ↦ B₃ (W t ω) (V t ω) :=
  hJ.indist (hI.integral_integrator hI' hB hV hVS hΦ hΦS hVΦ) hW hWT ⟨hW, Ψ, hΨS, hΨ, hWΨ⟩

/-! ### Real-valued multipliers -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] F →L[ℝ] G}
  {I : (ι → Ω → E) → ι → Ω → G} {S : Set (ι → Ω → E)} {V : ι → Ω → E}
  {J : (ι → Ω → ℝ) → ι → Ω → G} {T : Set (ι → Ω → ℝ)} {K : ι → Ω → ℝ}

/-- **The integral as an integrator, for real-valued integrands.** For a predictable process `V` of
the domain of an extension `I` of the elementary integral against `X`, the map `K ↦ I (K • V)` is an
extension of the elementary integral against `I V`, on the predictable real processes `K` such that
`K • V` belongs to the domain of `I`. -/
theorem smul_integral_integrator (hI : IsElementaryIntegralExtension B X 𝓕 P I S)
    (hV : IsStronglyPredictable 𝓕 V) (hVS : V ∈ S) :
    IsElementaryIntegralExtension (ContinuousLinearMap.lsmul ℝ ℝ) (I V) 𝓕 P
      (fun K ↦ I fun t ω ↦ K t ω • V t ω)
      {K | IsStronglyPredictable 𝓕 K ∧ (fun t ω ↦ K t ω • V t ω) ∈ S} := by
  have h_dom : {K : ι → Ω → ℝ | IsStronglyPredictable 𝓕 K ∧ (fun t ω ↦ K t ω • V t ω) ∈ S} =
      {K | IsStronglyPredictable 𝓕 K ∧ ∃ Ψ ∈ S, IsStronglyPredictable 𝓕 Ψ ∧
        ∀ t ω, ‖K t ω‖ * ‖V t ω‖ ≤ ‖Ψ t ω‖} := by
    ext K
    refine and_congr_right fun hK ↦
      ⟨fun h ↦ ⟨_, h, hK.smul hV, fun t ω ↦ (norm_smul _ _).ge⟩, ?_⟩
    rintro ⟨Ψ, hΨS, -, h⟩
    exact hI.mem_of_norm_le (hK.smul hV) hΨS fun t ω ↦ (norm_smul _ _).trans_le (h t ω)
  rw [h_dom]
  exact hI.integral_integrator (B₃ := ContinuousLinearMap.lsmul ℝ ℝ) hI (fun w v x ↦ by simp)
    hV hVS hV hVS fun _ _ ↦ le_rfl

/-- **Associativity of the stochastic integral, for real-valued integrands**: for any extension `J`
of the elementary integral against `I V`, the integral `J K` of a predictable real process `K` is
`I (K • V)` up to indistinguishability, if both integrals are defined. -/
theorem indist_smul_assoc
    (hJ : IsElementaryIntegralExtension (ContinuousLinearMap.lsmul ℝ ℝ) (I V) 𝓕 P J T)
    (hI : IsElementaryIntegralExtension B X 𝓕 P I S) (hV : IsStronglyPredictable 𝓕 V)
    (hVS : V ∈ S) (hK : IsStronglyPredictable 𝓕 K) (hKT : K ∈ T)
    (hKV : (fun t ω ↦ K t ω • V t ω) ∈ S) : J K ≡ᵐ[P] I fun t ω ↦ K t ω • V t ω :=
  hJ.indist (hI.smul_integral_integrator hV hVS) hK hKT ⟨hK, hKV⟩

end Real

end TauCeti.IsElementaryIntegralExtension
