/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty

/-!
# Tower law, real-linear maps and the module property of the conditional expectation on `L∞`

This file proves four properties of the conditional expectation
`TauCeti.condExpLinftyCLM 𝕜 F hm μ` on `L∞(μ; F)`, for a sub-σ-algebra `m ≤ m0` on which `μ` is
σ-finite:

* the **tower law** for nested sub-σ-algebras `m' ≤ m` on which `μ` is σ-finite:
  `E[E[g | m] | m'] = E[g | m']` (`TauCeti.condExpLinftyCLM_condExpLinftyCLM_of_le`);
* it **commutes with continuous real-linear maps** `L : F → G`:
  `E[L ∘ g | m] = L ∘ E[g | m]` (`TauCeti.condExpLinftyCLM_compLp`); for scalar-valued classes,
  in particular, `E[conj g | m] = conj E[g | m]` (`TauCeti.condExpLinftyCLM_conj_ae_eq`);
* it preserves integrals against **scalar** `m`-measurable integrable functions `ψ : α → 𝕜`,
  `∫ ψ • E[g | m] = ∫ ψ • g` (`TauCeti.integral_smul_condExpLinftyCLM_of_aestronglyMeasurable'`),
  extending the real-valued case `TauCeti.integral_smul_condExpLinftyCLM_of_aestronglyMeasurable`;
* the **module property** against the `L²` projection: for `φ ∈ L∞(μ)` and an `m`-measurable
  `k ∈ L²(μ)`, `condExpL2 (φ k) = E[φ | m] k` (`TauCeti.condExpL2_mul_ae_eq`).

Each follows from the characterisation of `E[· | m]` by `m`-measurability and its integrals over
`m`-measurable sets of finite measure (`TauCeti.ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq`).
These are properties used by the SchattenClassesAndSchurMultipliers roadmap, §2.5, for the
conditional expectation of bounded symbols.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {α : Type*} (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedSpace 𝕜 F]
  {m' m m0 : MeasurableSpace α} {hm : m ≤ m0} {μ : Measure α} [SigmaFinite (μ.trim hm)]

/-- **Tower law.** For sub-σ-algebras `m' ≤ m ≤ m0` on which `μ` is σ-finite,
`E[E[g | m] | m'] = E[g | m']`. -/
theorem condExpLinftyCLM_condExpLinftyCLM_of_le (hm' : m' ≤ m)
    [SigmaFinite (μ.trim (hm'.trans hm))] (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 F (hm'.trans hm) μ (condExpLinftyCLM 𝕜 F hm μ g) =
      condExpLinftyCLM 𝕜 F (hm'.trans hm) μ g := by
  refine Lp.ext (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 (hm := hm'.trans hm) g
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ le_top hs.ne) (fun s hs hμs ↦ ?_)
    (aestronglyMeasurable_condExpLinftyCLM 𝕜 _))
  rw [setIntegral_condExpLinftyCLM 𝕜 _ hs hμs.ne,
    setIntegral_condExpLinftyCLM 𝕜 _ (hm' s hs) hμs.ne]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedSpace 𝕜 G]

/-- **The conditional expectation commutes with continuous real-linear maps**:
`E[L ∘ g | m] = L ∘ E[g | m]`. -/
theorem condExpLinftyCLM_compLp (L : F →L[ℝ] G) (g : Lp F ∞ μ) :
    condExpLinftyCLM 𝕜 G hm μ (L.compLp g) = L.compLp (condExpLinftyCLM 𝕜 F hm μ g) := by
  refine Lp.ext (EventuallyEq.trans ?_ (EventuallyEq.symm (L.coeFn_compLp _)))
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 (L.compLp g)
    (h := fun x ↦ L (condExpLinftyCLM 𝕜 F hm μ g x)) (fun s _ hs ↦ ?_) (fun s hs hμs ↦ ?_) ?_).symm
  · exact L.integrable_comp (integrableOn_Lp_of_measure_ne_top _ le_top hs.ne)
  · rw [L.integral_comp_comm (integrableOn_Lp_of_measure_ne_top _ le_top hμs.ne),
      setIntegral_condExpLinftyCLM 𝕜 _ hs hμs.ne,
      ← L.integral_comp_comm (integrableOn_Lp_of_measure_ne_top _ le_top hμs.ne)]
    exact setIntegral_congr_ae (hm s hs) ((L.coeFn_compLp g).mono fun x hx _ ↦ hx.symm)
  · exact L.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_condExpLinftyCLM 𝕜 g)

/-- **Conjugation.** For a scalar-valued class, `E[conj g | m] = conj E[g | m]`. -/
theorem condExpLinftyCLM_conj_ae_eq (g : Lp 𝕜 ∞ μ) :
    condExpLinftyCLM 𝕜 𝕜 hm μ ((RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).compLp g) =ᵐ[μ]
      fun x ↦ conj (condExpLinftyCLM 𝕜 𝕜 hm μ g x) := by
  rw [condExpLinftyCLM_compLp]
  filter_upwards [(RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).coeFn_compLp (condExpLinftyCLM 𝕜 𝕜 hm μ g)]
    with x hx
  simp [hx]

variable [IsScalarTower ℝ 𝕜 F]

/-- The conditional expectation on `L∞` preserves integrals against integrable `m`-measurable
`𝕜`-valued functions: `∫ ψ • E[g | m] = ∫ ψ • g`. -/
theorem integral_smul_condExpLinftyCLM_of_aestronglyMeasurable' (g : Lp F ∞ μ) {ψ : α → 𝕜}
    (hψm : AEStronglyMeasurable[m] ψ μ) (hψ : Integrable ψ μ) :
    ∫ x, ψ x • condExpLinftyCLM 𝕜 F hm μ g x ∂μ = ∫ x, ψ x • g x ∂μ := by
  -- split `ψ = re ψ + (im ψ) I` and use the real case for `g` and for `I • g`
  have hre := RCLike.continuous_re.comp_aestronglyMeasurable hψm
  have him := RCLike.continuous_im.comp_aestronglyMeasurable hψm
  have hsplit (v : α → F) : (fun x ↦ ψ x • v x) =
      fun x ↦ RCLike.re (ψ x) • v x + RCLike.im (ψ x) • ((RCLike.I : 𝕜) • v x) := by
    ext x
    conv_lhs => rw [← RCLike.re_add_im (ψ x)]
    rw [add_smul, mul_comm, mul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm (RCLike.I : 𝕜)]
  have hint (v : Lp F ∞ μ) : Integrable (fun x ↦ RCLike.re (ψ x) • v x) μ ∧
      Integrable (fun x ↦ RCLike.im (ψ x) • ((RCLike.I : 𝕜) • v x)) μ :=
    ⟨hψ.re.smul_of_top_left (Lp.memLp v),
      hψ.im.smul_of_top_left ((Lp.memLp v).const_smul _)⟩
  have hIg : (fun x ↦ (RCLike.I : 𝕜) • condExpLinftyCLM 𝕜 F hm μ g x) =ᵐ[μ]
      condExpLinftyCLM 𝕜 F hm μ ((RCLike.I : 𝕜) • g) := by
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).symm
  rw [hsplit, hsplit, integral_add (hint _).1 (hint _).2, integral_add (hint g).1 (hint g).2,
    integral_smul_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 g hre hψ.re]
  congr 1
  calc ∫ x, RCLike.im (ψ x) • ((RCLike.I : 𝕜) • condExpLinftyCLM 𝕜 F hm μ g x) ∂μ
      = ∫ x, RCLike.im (ψ x) • condExpLinftyCLM 𝕜 F hm μ ((RCLike.I : 𝕜) • g) x ∂μ :=
        integral_congr_ae (hIg.mono fun x hx ↦ by simp only [hx])
    _ = ∫ x, RCLike.im (ψ x) • ((RCLike.I : 𝕜) • g) x ∂μ :=
        integral_smul_condExpLinftyCLM_of_aestronglyMeasurable 𝕜 _ him hψ.im
    _ = ∫ x, RCLike.im (ψ x) • ((RCLike.I : 𝕜) • g x) ∂μ :=
        integral_congr_ae ((Lp.coeFn_smul (RCLike.I : 𝕜) g).mono fun x hx ↦ by
          simp only [hx, Pi.smul_apply])

omit [CompleteSpace F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SigmaFinite (μ.trim hm)] in
/-- A square-integrable function is integrable on every set of finite measure. -/
private theorem integrableOn_of_memLp_two {k : α → 𝕜} (hk : MemLp k 2 μ) {s : Set α}
    (hμs : μ s ≠ ∞) : IntegrableOn k s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  exact memLp_one_iff_integrable.1 ((hk.restrict s).mono_exponent one_le_two)

/-- **Module property.** For `φ ∈ L∞(μ)` and an `m`-measurable `k ∈ L²(μ)`, the `L²` projection
onto the `m`-measurable classes sends `φ k` to `E[φ | m] k`. -/
theorem condExpL2_mul_ae_eq (φ : Lp 𝕜 ∞ μ) {k : α → 𝕜} (hk : MemLp k 2 μ)
    (hkm : AEStronglyMeasurable[m] k μ) :
    (condExpL2 𝕜 𝕜 hm (((Lp.memLp φ).mul hk).toLp (⇑φ * k)) : α → 𝕜) =ᵐ[μ]
      fun x ↦ condExpLinftyCLM 𝕜 𝕜 hm μ φ x * k x := by
  have hEk : MemLp (⇑(condExpLinftyCLM 𝕜 𝕜 hm μ φ) * k) 2 μ := (Lp.memLp _).mul hk
  refine (Lp.ae_eq_of_forall_setIntegral_eq' 𝕜 hm _ (hEk.toLp _) two_ne_zero
    ENNReal.ofNat_ne_top (fun s _ hs ↦ integrableOn_condExpL2_of_measure_ne_top hm hs.ne _)
    (fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ one_le_two hs.ne)
    (fun s hs hμs ↦ ?_) (aestronglyMeasurable_condExpL2 hm _) ?_).trans hEk.coeFn_toLp
  · rw [integral_condExpL2_eq hm _ hs hμs.ne,
      setIntegral_congr_ae (hm s hs) (((Lp.memLp φ).mul hk).coeFn_toLp.mono fun x hx _ ↦ hx),
      setIntegral_congr_ae (hm s hs) (hEk.coeFn_toLp.mono fun x hx _ ↦ hx),
      ← integral_indicator (hm s hs), ← integral_indicator (hm s hs)]
    have hkind : AEStronglyMeasurable[m] (s.indicator k) μ := by
      obtain ⟨k', hk'm, hkk'⟩ := hkm
      exact ⟨_, hk'm.indicator hs, hkk'.mono fun x hx ↦ by
        simp only [Set.indicator]
        split_ifs <;> simp [hx]⟩
    have h := integral_smul_condExpLinftyCLM_of_aestronglyMeasurable' 𝕜 (hm := hm) φ hkind
      ((integrable_indicator_iff (hm s hs)).2 (integrableOn_of_memLp_two 𝕜 hk hμs.ne))
    convert h.symm using 2 <;> ext x <;> by_cases hx : x ∈ s <;> simp [hx, mul_comm]
  · exact ((aestronglyMeasurable_condExpLinftyCLM 𝕜 φ).mul hkm).congr hEk.coeFn_toLp.symm

end TauCeti
