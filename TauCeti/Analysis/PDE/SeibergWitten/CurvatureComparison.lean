/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.PDE.SeibergWitten.CoarseBounds
import TauCeti.LinearAlgebra.Basis.Fin
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# The cutoff current and the curvature current against test forms

Let `(a, α)` be an abelian Higgs pair with `a = i b`, on a finite-dimensional real normed space
`E` of dimension `2 + n` carrying an almost complex structure `J`. Its cutoff current
`Θ = i F_a + d(χ(|α|²) τ)` (`TauCeti.SeibergWitten.cutoffCurrent`) differs from the curvature
current `i F_a = -db` by the exact form `d(χ(|α|²) τ)`. In Taubes's passage from Seiberg–Witten
solutions to pseudoholomorphic curves, `Θ / 2π` is the current that converges to the limiting
curve, and this file shows that `Θ` and `i F_a` have the same pairings with test forms up to an
error controlled by two integrals: that of `|1 - |α|²|` and that of `|∂bar_a α|`.

For a compactly supported test form `ζ` of degree `n`, integration by parts gives

`∫ (Θ - i F_a) ∧ ζ = ∫ χ(|α|²) τ ∧ dζ`

(`TauCeti.SeibergWitten.integral_cutoffCurrent_add_extDeriv_wedge_eq`). By the
modulus-potential decomposition `χ(|α|²) τ = d^c_J H(|α|²) + E`
(`TauCeti.SeibergWitten.cutoffPhaseForm_eq_twistedDifferential_add`), a second integration by
parts moves the derivative in `d^c_J H(|α|²)` onto `dζ`
(`TauCeti.AlmostComplexStructure.integral_twistedDifferential_wedge_eq`). The pointwise bounds
`|H(s)| ≤ |s - 1| / c` and `|E| ≤ (2 / √c) |∂bar_a α|`, for a cutoff `χ` vanishing below `c`,
then give

`|∫ (Θ - i F_a) ∧ ζ| ≤ C (A₂ / c ∫_K |1 - |α|²| + A₁ / √c ∫_K |∂bar_a α|)`

(`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le`). Here `K` is a
compact set containing the support of `ζ`, `A₁` bounds `|dζ|` and `A₂` bounds the derivative of
`dζ`, so `A₁` and `A₂` are controlled by the `C²` norm of `ζ`. The constant `C` depends only on
`J` and on the basis used to integrate top-degree forms.

For large-parameter Seiberg–Witten solutions, with `h = (2r)^(-1/2)`, Taubes's coarse estimates
give `∫_K |1 - |α|²| = O(h²)` (`TauCeti.SeibergWitten.mul_setIntegral_abs_one_sub_le`) and,
through the `L²` bound on `∂bar_a α` and Cauchy–Schwarz on `K`, `∫_K |∂bar_a α| = O(h)`
(`TauCeti.SeibergWitten.setIntegral_norm_le_div_sqrt`). So the right side is `O(h)`, uniformly
over all fields satisfying the coarse bounds with a fixed constant
(`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt`).
Along a sequence of such fields with `r → ∞`, the pairings of `Θ` and of `i F_a` with each fixed
`C²` test form therefore differ by a sequence tending to zero
(`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero`), and one
converges exactly when the other does, to the same limit
(`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`): `Θ / 2π` and `i F_a / 2π`
have the same weak limits. The coarse estimates themselves are hypotheses here.

The two terms of the decomposition are themselves small in the norms the comparison uses. On a
set `S` of finite measure on which the coarse bounds hold, the modulus potential `H(|α|²)`, if
almost everywhere strongly measurable, is integrable with
`∫_S |H(|α|²)| ≤ (2 C + μ(S)) / (c r)`, that is `‖H(|α|²)‖₁ = O(h²)`
(`TauCeti.SeibergWitten.integrableOn_and_setIntegral_abs_modulusPotential_le_div`), and the
correction form `E`, if almost everywhere strongly measurable, has `|E|²` integrable with
`∫_S |E|² ≤ 4 C² (√(2 C (C + μ(S))) + 1)² / (c r)`, that is `‖E‖₂ = O(h)`
(`TauCeti.SeibergWitten.integrableOn_and_setIntegral_norm_cutoffDBarForm_sq_le_div`).

**After the normal dilation.** Near a curve, Taubes reads the currents in a chart `F × ℂ` adapted
to it, through the normal dilation `Φ_a (z, W) = (z, a W)`, `0 < a ≤ 1`, which spreads the vortex
cores of normal size `h` to size `h / a`; the dilated cutoff current `Φ_a^* Θ / 2π` is Taubes's
current `T_(h,a)`. The comparison survives the dilation. For any
invertible linear map `L` commuting with `J`, the pulled-back pair `(L^* b, α ∘ L)` has cutoff
current `L^* Θ` (`TauCeti.SeibergWitten.cutoffCurrent_comp`) and `∂bar` equal to that of `(b, α)`
composed with `L` (`TauCeti.SeibergWitten.covariantDBar_comp`), so the comparison applied to it,
after the change of variables `x ↦ L x`, reads

`|∫ L^* (Θ - i F_a) ∧ ζ|`
`  ≤ C |det L|⁻¹ (A₂ / c ∫_{L K} |1 - |α|²| + ‖L‖ A₁ / √c ∫_{L K} |∂bar_a α|)`

(`TauCeti.SeibergWitten.`
`exists_abs_integral_compContinuousLinearMap_cutoffCurrent_add_extDeriv_wedge_le`), with the same
constant `C`. For `L = Φ_a`, `det Φ_a = a²`, `‖Φ_a‖ ≤ 1`, and the tube `Φ_a K` has
measure `a²` times that of `K`, so on the coarse bounds the `L¹` integral of the defect and the
Cauchy–Schwarz bound on `∂bar_a α` give

`|∫ Φ_a^* (Θ - i F_a) ∧ ζ| ≤ C' ((h / a)² A₂ + (h / a) A₁)`,

uniformly in `0 < a ≤ 1`
(`TauCeti.SeibergWitten.exists_abs_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_le`).
So along any sequence with `h / a → 0`, whether or not `a → 0`, the dilated cutoff currents and the
dilated curvature currents `Φ_a^* (i F_a) / 2π` have the same limits against each fixed `C²` test
form (`TauCeti.SeibergWitten.tendsto_integral_prodMap_smul_cutoffCurrent_wedge_iff`).

## Main results

* `TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le`: the comparison
  for a single field, in terms of `∫_K |1 - |α|²|` and `∫_K |∂bar_a α|`.
* `TauCeti.SeibergWitten.integrableOn_and_setIntegral_abs_modulusPotential_le_div`,
  `TauCeti.SeibergWitten.integrableOn_and_setIntegral_norm_cutoffDBarForm_sq_le_div`: under the
  coarse bounds, `‖H(|α|²)‖₁ = O(h²)` and `‖E‖₂ = O(h)`.
* `TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt`:
  the comparison is `O(r^(-1/2))` under the coarse bounds.
* `TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`: the cutoff currents and the
  curvature currents have the same limits against each fixed test form as `r → ∞`.
* `TauCeti.SeibergWitten.`
  `exists_abs_integral_compContinuousLinearMap_cutoffCurrent_add_extDeriv_wedge_le`: the comparison
  for a pair pulled back by a linear automorphism commuting with `J`.
* `TauCeti.SeibergWitten.exists_abs_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_le`:
  after the normal dilation by `a`, the comparison is `O((h / a)² ‖ζ‖_(C²) + (h / a) ‖ζ‖_(C¹))`
  under the coarse bounds.
* `TauCeti.SeibergWitten.tendsto_integral_prodMap_smul_cutoffCurrent_wedge_iff`: the dilated
  cutoff currents and the dilated curvature currents have the same limits when `h / a → 0`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten invariants and pseudo-holomorphic subvarieties for self-dual,
  harmonic 2-forms*, Geom. Topol. 3 (1999), 167–210.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}
  {α : E → ℂ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {χ : ℝ → ℝ} {ζ : E → E [⋀^Fin n]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The cutoff current against a test form.** For a compactly supported C1 test form `ζ` of
degree `n` on a space of dimension `2 + n`, the pairing of `Θ - i F_a = Θ + db` with `ζ` is the
pairing of the cutoff phase form `χ(|α|²) τ` with `dζ`. Top-degree coefficients are taken on a
basis `e` and integrated against its Haar measure. -/
theorem integral_cutoffCurrent_add_extDeriv_wedge_eq (e : Module.Basis (Fin (2 + n)) ℝ E)
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
    ∫ x, wedge (cutoffCurrent χ b α x + extDeriv b x) (ζ x) e ∂e.addHaar =
      ∫ x, wedge (cutoffPhaseForm χ b α x) (extDeriv ζ x) (e ∘ Fin.cast (by omega)) ∂e.addHaar := by
  have h := e.integral_extDeriv_wedge_eq_integral_wedge_extDeriv (by omega)
    (contDiff_cutoffPhaseForm hα hb hχ hχ₀) hζ hc
  -- The index cast `1 + 1 + n = 2 + n` is the identity.
  have e₁ : ⇑e ∘ Fin.cast (show 1 + 1 + n = 2 + n by omega) = ⇑e := rfl
  rw [e₁, pow_one, neg_neg, one_mul] at h
  simpa only [cutoffCurrent_apply, sub_add_cancel] using h

variable (J : AlmostComplexStructure E)

/-- **Comparison of the cutoff current with the curvature current.** There is a constant `C`,
depending only on `J` and the basis `e`, with the following property. Let `χ` vanish below
`c > 0` with `|χ| ≤ 1`, and let `ζ` be a `C²` test form of degree `n` supported in a compact set
`K`, with `|dζ| ≤ A₁` and `|D(dζ)| ≤ A₂`. Then

`|∫ (Θ - i F_a) ∧ ζ| ≤ C (A₂ / c ∫_K |1 - |α|²| + A₁ / √c ∫_K |∂bar_a α|)`,

where `Θ - i F_a = Θ + db`. Top-degree coefficients are taken on `e` and integrated against its
Haar measure. -/
theorem exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le
    (e : Module.Basis (Fin (2 + n)) ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃χ : ℝ → ℝ⦄ ⦃b : E → E [⋀^Fin 1]→L[ℝ] ℝ⦄ ⦃α : E → ℂ⦄
      ⦃ζ : E → E [⋀^Fin n]→L[ℝ] ℝ⦄ ⦃K : Set E⦄ ⦃c A₁ A₂ : ℝ⦄, 0 < c →
      (∀ t < c, χ t = 0) → (∀ t, |χ t| ≤ 1) → ContDiff ℝ 1 χ → ContDiff ℝ 2 α →
      ContDiff ℝ 1 b → ContDiff ℝ 2 ζ → IsCompact K → tsupport ζ ⊆ K →
      (∀ x, ‖extDeriv ζ x‖ ≤ A₁) → (∀ x, ‖fderiv ℝ (extDeriv ζ) x‖ ≤ A₂) →
      |∫ x, wedge (cutoffCurrent χ b α x + extDeriv b x) (ζ x) e ∂e.addHaar| ≤
        C * (A₂ / c * ∫ x in K, |normSq (α x) - 1| ∂e.addHaar +
          A₁ / √c * ∫ x in K, ‖covariantDBar J b α x‖ ∂e.addHaar) := by
  let e₁ := e.reindex (finCongr (by omega : 2 + n = 1 + (n + 1)))
  obtain ⟨C₁, hC₁, hIA⟩ := J.exists_abs_integral_twistedDifferential_wedge_le e₁
  obtain ⟨C₂, _, hIB⟩ := e₁.exists_abs_integral_wedge_le
  refine ⟨max C₁ (2 * C₂), by positivity, ?_⟩
  intro χ b α ζ K c A₁ A₂ hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc).mono hχc
  have hcζ : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport ζ) hζK
  set η := extDeriv ζ
  have hη : ContDiff ℝ 1 η := contDiff_extDeriv hζ (by norm_num)
  have hcη : HasCompactSupport η := hcζ.extDeriv
  -- Outside `K` the form `dζ` vanishes.
  have hηK : tsupport η ⊆ K := tsupport_extDeriv_subset.trans hζK
  have hη0 (x) (hx : x ∉ K) : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηK h)
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hA₂0 : 0 ≤ A₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hA₂ 0)
  -- The modulus potential `H(|α|²)` and the decomposition `χ(|α|²) τ = d^c_J H(|α|²) + E`.
  set H := modulusPotential χ
  have hH (t : ℝ) : HasDerivAt H (χ t / t) t := hasDerivAt_modulusPotential hχ.continuous hχ₀ t
  have hs : ContDiff ℝ 1 fun y ↦ normSq (α y) := by
    simp_rw [normSq_eq_norm_sq]
    exact (contDiff_norm_sq ℝ).comp (hα.of_le one_le_two)
  have hg : ContDiff ℝ 1 fun y ↦ H (normSq (α y)) :=
    (contDiff_modulusPotential hχ.continuous hχ₀).comp hs
  have hdec (x : E) : cutoffPhaseForm χ b α x =
      J.twistedDifferential (fun y ↦ H (normSq (α y))) x + cutoffDBarForm J χ b α x :=
    cutoffPhaseForm_eq_twistedDifferential_add J (hH _) (hχc 0 hc)
      (hα.differentiable two_ne_zero x)
  -- Reduce to the pairing of the cutoff phase form with `dζ`, evaluated on `e₁`.
  have he₁ : ⇑e ∘ Fin.cast (show 1 + (n + 1) = 2 + n by omega) = ⇑e₁ :=
    (e.reindex_finCongr_comp_cast _ rfl).symm
  have hμ : e₁.addHaar = e.addHaar := Module.Basis.addHaar_reindex _ _
  rw [integral_cutoffCurrent_add_extDeriv_wedge_eq e hα hb hχ hχ₀ (hζ.of_le one_le_two) hcζ, he₁,
    ← hμ]
  set g := fun y ↦ H (normSq (α y))
  set A := fun x ↦ wedge (J.twistedDifferential g x) (η x) e₁
  set B := fun x ↦ wedge (cutoffDBarForm J χ b α x) (η x) e₁
  have hcw (φ : E → E [⋀^Fin 1]→L[ℝ] ℝ) : HasCompactSupport fun x ↦ wedge (φ x) (η x) e₁ :=
    hcη.wedge_left.comp_left (g := fun ω : E [⋀^Fin (1 + (n + 1))]→L[ℝ] ℝ ↦ ω e₁) rfl
  have hA : Integrable A e₁.addHaar :=
    (((J.contDiff_twistedDifferential (n := 0) hg (by simp)).wedge
      (hη.of_le zero_le_one)).continuous.eval_const _).integrable_of_hasCompactSupport
      (hcw _)
  have hT : Integrable (fun x ↦ wedge (cutoffPhaseForm χ b α x) (η x) e₁) e₁.addHaar :=
    (((contDiff_cutoffPhaseForm (n := 0) (by simpa using hα.of_le one_le_two)
      (hb.of_le zero_le_one) (hχ.of_le zero_le_one) hχ₀).wedge
      (hη.of_le zero_le_one)).continuous.eval_const _).integrable_of_hasCompactSupport
      (hcw _)
  have hsplit (x : E) : wedge (cutoffPhaseForm χ b α x) (η x) e₁ = A x + B x := by
    simp only [A, B, hdec, wedge_add_left, add_apply]
  have hB : Integrable B e₁.addHaar :=
    (hT.sub hA).congr (Eventually.of_forall fun x ↦ by
      rw [Pi.sub_apply, hsplit, add_sub_cancel_left])
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hA hB]
  -- The `d^c_J H(|α|²)` term, by `|H(s)| ≤ |s - 1| / c`.
  have hA' : |∫ x, A x ∂e₁.addHaar| ≤
      C₁ * (A₂ / c * ∫ x in K, |normSq (α x) - 1| ∂e₁.addHaar) :=
    calc |∫ x, A x ∂e₁.addHaar|
        ≤ C₁ * (A₂ * ∫ x in K, |normSq (α x) - 1| / c ∂e₁.addHaar) :=
          hIA hg hη hK hηK
            (((hs.continuous.sub continuous_const).abs.div_const c).continuousOn
              |>.integrableOn_compact hK)
            (fun x _ ↦ abs_modulusPotential_le hc (fun t _ ht ↦ hχc t ht) hχ₁ (normSq_nonneg _))
            hA₂
      _ = _ := by
          rw [integral_div]
          ring
  -- The correction term `E = 2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J`, by `|E| ≤ (2 / √c) |∂bar_a α|`.
  have hB' : |∫ x, B x ∂e₁.addHaar| ≤
      2 * C₂ * (A₁ / √c * ∫ x in K, ‖covariantDBar J b α x‖ ∂e₁.addHaar) :=
    calc |∫ x, B x ∂e₁.addHaar|
        ≤ C₂ * (A₁ * ∫ x in K, 2 / √c * ‖covariantDBar J b α x‖ ∂e₁.addHaar) :=
          hIB hK.measurableSet hη0
            ((continuous_const.mul (continuous_covariantDBar J (hα.of_le one_le_two)
              hb.continuous).norm).continuousOn.integrableOn_compact hK)
            (fun x _ ↦ norm_cutoffDBarForm_le J hc (fun t _ ht ↦ hχc t ht) hχ₁ b α x) hA₁
      _ = _ := by
          rw [integral_const_mul]
          ring
  calc |∫ x, A x ∂e₁.addHaar + ∫ x, B x ∂e₁.addHaar|
      ≤ |∫ x, A x ∂e₁.addHaar| + |∫ x, B x ∂e₁.addHaar| := abs_add_le _ _
    _ ≤ C₁ * (A₂ / c * ∫ x in K, |normSq (α x) - 1| ∂e₁.addHaar) +
        2 * C₂ * (A₁ / √c * ∫ x in K, ‖covariantDBar J b α x‖ ∂e₁.addHaar) := add_le_add hA' hB'
    _ ≤ _ := by
        rw [mul_add]
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]

/-! ### The comparison at large parameter -/

variable {B : Type*} [NormedAddCommGroup B]

section Decomposition

variable {c C r : ℝ}

/-- **The `L¹` bound on the modulus potential.** Let `χ` vanish on `(0, c)` for some `c > 0`, with
`|χ| ≤ 1`, and let `H = modulusPotential χ`. Let `S` be a set of finite measure on which `H(|α|²)`
is almost everywhere strongly measurable, the spinor defect `1 - |α|² - |β|²` is integrable with
`r ∫_S |1 - |α|² - |β|²| ≤ C`, and `|β|² ≤ (C / r) w₊ + C / r²` almost everywhere, with
`w₊ = max (1 - |α|²) 0`, where `0 < r` and `2 C ≤ r`. Then `H(|α|²)` is integrable on `S` and

`∫_S |H(|α|²)| ≤ (2 C + μ(S)) / (c r)`,

so `‖H(|α|²)‖₁ = O(h²)` for `h = (2 r)^(-1/2)`. -/
theorem integrableOn_and_setIntegral_abs_modulusPotential_le_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} {α : X → ℂ} {β : X → B} (hc : 0 < c)
    (hχc : ∀ t, 0 < t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hm : AEStronglyMeasurable (fun x ↦ modulusPotential χ (normSq (α x))) (μ.restrict S))
    (hμS : μ S ≠ ⊤) (hr : 0 < r) (hCr : 2 * C ≤ r)
    (hδ : IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) S μ)
    (hL1 : r * ∫ x in S, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ.restrict S, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) :
    IntegrableOn (fun x ↦ modulusPotential χ (normSq (α x))) S μ ∧
      ∫ x in S, |modulusPotential χ (normSq (α x))| ∂μ ≤ (2 * C + μ.real S) / (c * r) := by
  have hC : 0 ≤ C := (mul_nonneg hr.le (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL1
  set V := μ.real S
  set I := ∫ x in S, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ
  have hd : IntegrableOn (fun x ↦ 2 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + 2 * (C / r ^ 2)) S μ :=
    (hδ.abs.const_mul 2).add (integrableOn_const hμS)
  -- Pointwise, `|H(s)| ≤ |1 - s| / c ≤ (2 |1 - s - t| + 2 C / r²) / c`.
  have hpt : ∀ᵐ x ∂μ.restrict S, |modulusPotential χ (normSq (α x))| ≤
      (2 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| + 2 * (C / r ^ 2)) / c := by
    filter_upwards [hβ] with x hx
    have hH := abs_modulusPotential_le hc hχc hχ₁ (normSq_nonneg (α x))
    rw [normSq_eq_norm_sq, abs_sub_comm] at hH
    rw [normSq_eq_norm_sq]
    exact hH.trans (div_le_div_of_nonneg_right
      (abs_one_sub_le_two_mul_abs_sub_add hC hCr (by positivity) hx) hc.le)
  refine ⟨(hd.div_const c).mono' hm hpt, ?_⟩
  have hle := integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hd.div_const c) hpt
  rw [integral_div, integral_add (hδ.abs.const_mul 2) (integrableOn_const hμS),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hle
  have hI : I ≤ C / r := by
    rw [le_div_iff₀ hr, mul_comm]
    exact hL1
  -- Since `2 C ≤ r`, the constant term `2 C / r²` integrates to at most `μ(S) / r`.
  have hV : V * (2 * (C / r ^ 2)) ≤ V / r := by
    have h2C : 2 * C / r ≤ 1 := (div_le_one hr).2 hCr
    calc V * (2 * (C / r ^ 2)) = V / r * (2 * C / r) := by
          field_simp
      _ ≤ V / r := mul_le_of_le_one_right (div_nonneg measureReal_nonneg hr.le) h2C
  calc ∫ x in S, |modulusPotential χ (normSq (α x))| ∂μ
      ≤ (2 * I + V * (2 * (C / r ^ 2))) / c := hle
    _ ≤ (2 * (C / r) + V / r) / c := div_le_div_of_nonneg_right (by linarith) hc.le
    _ = (2 * C + V) / (c * r) := by
        field_simp

omit [BorelSpace E] in
/-- **The `L²` bound on the correction form.** Let `χ` vanish on `[0, c)` for some `c > 0`, with
`|χ| ≤ 1`, and let `E = 2 χ(|α|²) Re (α⁻¹ ∂bar_a α) ∘ J` be the correction form of the
modulus-potential decomposition `χ(|α|²) τ = d^c_J H(|α|²) + E`
(`TauCeti.SeibergWitten.cutoffDBarForm`). Let `S` be a set of finite measure on which `E` is almost
everywhere strongly measurable, `r ∫_S |1 - |α|² - |β|²| ≤ C`, and `|β|² ≤ (C / r) w₊ + C / r²`
and `|∇_a α|² ≤ C r w₊ + C` hold almost everywhere, with `w₊ = max (1 - |α|²) 0`, `0 < r` and
`2 C ≤ r`. If `|∂bar_a α|²` is integrable on `S` and `‖∂bar_a α‖₂ ≤ C r^(-1/2) (‖∇_a α‖₂ + 1)`,
with `L²` norms over `S`, then `|E|²` is integrable on `S` and

`∫_S |E|² ≤ 4 C² (√(2 C (C + μ(S))) + 1)² / (c r)`,

so `‖E‖₂ = O(h)` for `h = (2 r)^(-1/2)`. -/
theorem integrableOn_and_setIntegral_norm_cutoffDBarForm_sq_le_div {μ : Measure E} {S : Set E}
    {β : E → B} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hm : AEStronglyMeasurable (cutoffDBarForm J χ b α) (μ.restrict S))
    (hμS : μ S ≠ ⊤) (hr : 0 < r) (hCr : 2 * C ≤ r)
    (hδ : IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) S μ)
    (hL1 : r * ∫ x in S, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ᵐ x ∂μ.restrict S, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ᵐ x ∂μ.restrict S,
      ‖covariantDeriv b α x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C)
    (hint : IntegrableOn (fun x ↦ ‖covariantDBar J b α x‖ ^ 2) S μ)
    (hDbar : √(∫ x in S, ‖covariantDBar J b α x‖ ^ 2 ∂μ) ≤
      C / √r * (√(∫ x in S, ‖covariantDeriv b α x‖ ^ 2 ∂μ) + 1)) :
    IntegrableOn (fun x ↦ ‖cutoffDBarForm J χ b α x‖ ^ 2) S μ ∧
      ∫ x in S, ‖cutoffDBarForm J χ b α x‖ ^ 2 ∂μ ≤
        4 * C ^ 2 * (√(2 * C * (C + μ.real S)) + 1) ^ 2 / (c * r) := by
  have hC : 0 ≤ C := (mul_nonneg hr.le (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL1
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS
  -- The `L²` bound on `∂bar_a α` over `S`.
  have hD := integral_norm_sq_le_div (μ := μ.restrict S) (Dβ := fun _ : E ↦ (0 : ℝ))
    (Dα' := covariantDeriv b α) hr hC hCr hδ hL1 hβ (by simpa using hgrad)
    (.of_forall fun _ ↦ le_rfl) hDbar
  rw [measureReal_restrict_apply_univ] at hD
  -- Pointwise, `|E| ≤ (2 / √c) |∂bar_a α|`.
  have hpt (x : E) :
      ‖cutoffDBarForm J χ b α x‖ ^ 2 ≤ (2 / √c) ^ 2 * ‖covariantDBar J b α x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_cutoffDBarForm_le J hc hχc hχ₁ b α x) 2
  have hg := hint.const_mul ((2 / √c) ^ 2)
  refine ⟨hg.mono' (hm.norm.pow 2) (.of_forall fun x ↦ ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x
  have hE := integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hg (.of_forall hpt)
  rw [integral_const_mul, div_pow, Real.sq_sqrt hc.le] at hE
  calc ∫ x in S, ‖cutoffDBarForm J χ b α x‖ ^ 2 ∂μ
      ≤ 2 ^ 2 / c * (C ^ 2 * (√(2 * C * (C + μ.real S)) + 1) ^ 2 / r) :=
        hE.trans (by gcongr)
    _ = 4 * C ^ 2 * (√(2 * C * (C + μ.real S)) + 1) ^ 2 / (c * r) := by
        field_simp
        ring

end Decomposition

/-- **The two integrals of the comparison at large parameter.** On a compact set `K` of measure
`V` on which `(a, α, β)`, `a = i b`, satisfies the coarse bounds of a large-parameter solution at
parameter `r > 0` with constant `C`, `2 C ≤ r`, the modulus defect and `∂bar_a α` have the
integrals `∫_K |1 - |α|²| ≤ (2 C + V) / r` and
`∫_K |∂bar_a α| ≤ √V C (√(2 C (C + V)) + 1) / √r`. -/
private theorem setIntegral_abs_normSq_sub_one_le_and_setIntegral_norm_covariantDBar_le
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {β : E → B} {K : Set E} {C r : ℝ}
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hK : IsCompact K) (hr : 0 < r)
    (hCr : 2 * C ≤ r) (hδ : IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) K μ)
    (hL1 : r * ∫ x in K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ C)
    (hβ : ∀ x ∈ K, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ x ∈ K, ‖covariantDeriv b α x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C)
    (hDbar : √(∫ x in K, ‖covariantDBar J b α x‖ ^ 2 ∂μ) ≤
      C / √r * (√(∫ x in K, ‖covariantDeriv b α x‖ ^ 2 ∂μ) + 1)) :
    ∫ x in K, |normSq (α x) - 1| ∂μ ≤ (2 * C + μ.real K) / r ∧
      ∫ x in K, ‖covariantDBar J b α x‖ ∂μ ≤
        √(μ.real K) * (C * (√(2 * C * (C + μ.real K)) + 1)) / √r := by
  set V := μ.real K
  have hC : 0 ≤ C := (mul_nonneg hr.le (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL1
  have hμK : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨?_, ?_⟩
  · -- The modulus defect, by the bound on `|β|²`.
    have h := mul_setIntegral_abs_one_sub_le (s := fun x ↦ ‖α x‖ ^ 2)
      (t := fun x ↦ ‖β x‖ ^ 2) hK.measurableSet hμK hC hCr hδ (fun _ _ ↦ by positivity) hβ hL1
    have hCr' : 2 * (C / r) * V ≤ V := by
      refine mul_le_of_le_one_left hV ?_
      rw [mul_div_assoc', div_le_one hr]
      exact hCr
    simp_rw [normSq_eq_norm_sq, abs_sub_comm _ (1 : ℝ)]
    rw [le_div_iff₀ hr, mul_comm]
    linarith
  · -- The `∂bar_a α` term, by the `L²` bound and Cauchy–Schwarz on `K`.
    have hcont : Continuous fun x ↦ ‖covariantDBar J b α x‖ :=
      (continuous_covariantDBar J (hα.of_le one_le_two) hb.continuous).norm
    exact setIntegral_norm_le_div_sqrt hK.measurableSet hμK hCr hδ hL1 hβ hgrad
      ((hcont.pow 2).continuousOn.integrableOn_compact hK) hDbar

/-- **The cutoff current and the curvature current at large parameter.** There is a constant
`C₀`, depending only on `J` and the basis `e`, with the following property. Let `χ`, `ζ`, `K`,
`c`, `A₁` and `A₂` be as in
`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le`, and let
`(a, α, β)`, `a = i b`, satisfy on `K` the coarse bounds of a large-parameter solution at
parameter `r > 0` with constant `C`, `2 C ≤ r`, where `w₊ = max (1 - |α|²) 0`:

* the spinor defect `1 - |α|² - |β|²` is integrable on `K` with `r ∫_K |1 - |α|² - |β|²| ≤ C`;
* `|β|² ≤ (C / r) w₊ + C / r²` and `|∇_a α|² ≤ C r w₊ + C` on `K`;
* `‖∂bar_a α‖₂ ≤ C r^(-1/2) (‖∇_a α‖₂ + 1)`, with `L²` norms over `K`.

Then, with `V` the measure of `K`,

`|∫ (Θ - i F_a) ∧ ζ| ≤ C₀ (A₂ / c (2 C + V) / r + A₁ / √c √V C (√(2 C (C + V)) + 1) / √r)`.

With `h = (2 r)^(-1/2)` this is `O(h)`, uniformly over all fields satisfying the bounds. Taubes's
estimate is stated with `‖∂_a α‖₂` in place of `‖∇_a α‖₂`; it implies the one used here when `J`
preserves the norm, by `TauCeti.SeibergWitten.norm_covariantDeriv_sub_covariantDBar_le`. -/
theorem exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt
    (e : Module.Basis (Fin (2 + n)) ℝ E) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ ⦃χ : ℝ → ℝ⦄ ⦃b : E → E [⋀^Fin 1]→L[ℝ] ℝ⦄ ⦃α : E → ℂ⦄ ⦃β : E → B⦄
      ⦃ζ : E → E [⋀^Fin n]→L[ℝ] ℝ⦄ ⦃K : Set E⦄ ⦃c A₁ A₂ C r : ℝ⦄, 0 < c →
      (∀ t < c, χ t = 0) → (∀ t, |χ t| ≤ 1) → ContDiff ℝ 1 χ → ContDiff ℝ 2 α →
      ContDiff ℝ 1 b → ContDiff ℝ 2 ζ → IsCompact K → tsupport ζ ⊆ K →
      (∀ x, ‖extDeriv ζ x‖ ≤ A₁) → (∀ x, ‖fderiv ℝ (extDeriv ζ) x‖ ≤ A₂) → 0 < r →
      2 * C ≤ r → IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) K e.addHaar →
      r * ∫ x in K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂e.addHaar ≤ C →
      (∀ x ∈ K, ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) →
      (∀ x ∈ K, ‖covariantDeriv b α x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C) →
      √(∫ x in K, ‖covariantDBar J b α x‖ ^ 2 ∂e.addHaar) ≤
        C / √r * (√(∫ x in K, ‖covariantDeriv b α x‖ ^ 2 ∂e.addHaar) + 1) →
      |∫ x, wedge (cutoffCurrent χ b α x + extDeriv b x) (ζ x) e ∂e.addHaar| ≤
        C₀ * (A₂ / c * (2 * C + e.addHaar.real K) / r + A₁ / √c * √(e.addHaar.real K) *
          (C * (√(2 * C * (C + e.addHaar.real K)) + 1)) / √r) := by
  obtain ⟨C₀, hC₀, hcmp⟩ := exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le J e
  refine ⟨C₀, hC₀, ?_⟩
  intro χ b α β ζ K c A₁ A₂ C r hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂ hr hCr hδ hL1 hβ hgrad
    hDbar
  set V := e.addHaar.real K
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hA₂0 : 0 ≤ A₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hA₂ 0)
  obtain ⟨h₁, h₂⟩ := setIntegral_abs_normSq_sub_one_le_and_setIntegral_norm_covariantDBar_le J
    hα hb hK hr hCr hδ hL1 hβ hgrad hDbar
  calc |∫ x, wedge (cutoffCurrent χ b α x + extDeriv b x) (ζ x) e ∂e.addHaar|
      ≤ C₀ * (A₂ / c * ∫ x in K, |normSq (α x) - 1| ∂e.addHaar +
          A₁ / √c * ∫ x in K, ‖covariantDBar J b α x‖ ∂e.addHaar) :=
        hcmp hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂
    _ ≤ C₀ * (A₂ / c * ((2 * C + V) / r) +
          A₁ / √c * (√V * (C * (√(2 * C * (C + V)) + 1)) / √r)) := by gcongr
    _ = _ := by ring

/-- **The cutoff current and the curvature current have the same limits: the difference.** Let
`(a_i, α_i, β_i)`, `a_i = i b_i`, be fields indexed along a filter `l` which eventually satisfy on
the compact set `K` the coarse bounds of
`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt`
at parameters `r_i → ∞`, with a fixed constant `C`. Then for every fixed `C²` test form `ζ`
supported in `K`, `∫ (Θ_i - i F_(a_i)) ∧ ζ → 0`. -/
theorem tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero
    (e : Module.Basis (Fin (2 + n)) ℝ E) {ι : Type*} {l : Filter ι}
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ} {β : ι → E → B} {r : ι → ℝ} {K : Set E}
    {c C : ℝ} (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i))
    (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i)) (hζ : ContDiff ℝ 2 ζ) (hK : IsCompact K)
    (hζK : tsupport ζ ⊆ K) (hr : Tendsto r l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2) K e.addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l, √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.addHaar) ≤
      C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.addHaar) + 1)) :
    Tendsto (fun i ↦ ∫ x, wedge (cutoffCurrent χ (b i) (α i) x + extDeriv (b i) x) (ζ x) e
      ∂e.addHaar) l (𝓝 0) := by
  obtain ⟨C₀, -, hbd⟩ :=
    exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt (B := B) J e
  -- Uniform bounds on `dζ` and its derivative.
  have hcζ : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport ζ) hζK
  have hη : ContDiff ℝ 1 (extDeriv ζ) := contDiff_extDeriv hζ (by norm_num)
  obtain ⟨A₁, hA₁⟩ := hη.continuous.bounded_above_of_compact_support hcζ.extDeriv
  obtain ⟨A₂, hA₂⟩ := (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcζ.extDeriv.fderiv (𝕜 := ℝ))
  set V := e.addHaar.real K
  -- The bound of the previous theorem tends to zero as `r → ∞`.
  have hg : Tendsto (fun i ↦ C₀ * (A₂ / c * (2 * C + V) / r i + A₁ / √c * √V *
      (C * (√(2 * C * (C + V)) + 1)) / √(r i))) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop hr).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hr))).const_mul C₀
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hα, hb, hδ, hL1, hβ, hgrad, hDbar, hr.eventually_gt_atTop 0,
    hr.eventually_ge_atTop (2 * C)] with i hαi hbi hδi hL1i hβi hgradi hDbari hri hCri
  rw [Real.norm_eq_abs]
  exact hbd hc hχc hχ₁ hχ hαi hbi hζ hK hζK hA₁ hA₂ hri hCri hδi hL1i hβi hgradi hDbari

/-- **The cutoff currents and the curvature currents have the same limits.** Under the
hypotheses of `TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero`,
for every fixed `C²` test form `ζ` supported in `K`, the pairings `∫ Θ_i ∧ ζ` of the cutoff
currents converge to `T` exactly when the pairings `∫ i F_(a_i) ∧ ζ = ∫ (-d b_i) ∧ ζ` of the
curvature currents do. -/
theorem tendsto_integral_cutoffCurrent_wedge_iff (e : Module.Basis (Fin (2 + n)) ℝ E)
    {ι : Type*} {l : Filter ι} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ}
    {β : ι → E → B} {r : ι → ℝ} {K : Set E} {c C T : ℝ} (hc : 0 < c)
    (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 1 χ)
    (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i))
    (hζ : ContDiff ℝ 2 ζ) (hK : IsCompact K) (hζK : tsupport ζ ⊆ K) (hr : Tendsto r l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2) K e.addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l, √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.addHaar) ≤
      C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.addHaar) + 1)) :
    Tendsto (fun i ↦ ∫ x, wedge (cutoffCurrent χ (b i) (α i) x) (ζ x) e ∂e.addHaar) l (𝓝 T) ↔
      Tendsto (fun i ↦ ∫ x, wedge (-extDeriv (b i) x) (ζ x) e ∂e.addHaar) l (𝓝 T) := by
  have h₀ := tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero J e hc hχc hχ₁ hχ hα hb
    hζ hK hζK hr hδ hL1 hβ hgrad hDbar
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc).mono hχc
  have hcζ : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport ζ) hζK
  -- A continuous two-form pairs integrably with `ζ`.
  have hint {φ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hφ : ContDiff ℝ 0 φ) :
      Integrable (fun x ↦ wedge (φ x) (ζ x) e) e.addHaar :=
    ((hφ.wedge (hζ.of_le (by norm_num))).continuous.eval_const _).integrable_of_hasCompactSupport
      (hcζ.wedge_left.comp_left (g := fun ω : E [⋀^Fin (2 + n)]→L[ℝ] ℝ ↦ ω e) rfl)
  -- Split `∫ Θ_i ∧ ζ = ∫ (Θ_i - i F_(a_i)) ∧ ζ + ∫ i F_(a_i) ∧ ζ`.
  have hsplit : ∀ᶠ i in l,
      ∫ x, wedge (cutoffCurrent χ (b i) (α i) x + extDeriv (b i) x) (ζ x) e ∂e.addHaar +
        ∫ x, wedge (-extDeriv (b i) x) (ζ x) e ∂e.addHaar =
      ∫ x, wedge (cutoffCurrent χ (b i) (α i) x) (ζ x) e ∂e.addHaar := by
    filter_upwards [hα, hb] with i hαi hbi
    have hdb : ContDiff ℝ 0 (extDeriv (b i)) := contDiff_extDeriv hbi (by norm_num)
    have hΘ : ContDiff ℝ 0 (cutoffCurrent χ (b i) (α i)) :=
      contDiff_cutoffCurrent (n := 1) hαi hbi hχ hχ₀ (by norm_num)
    rw [← integral_add (hint (hΘ.add hdb)) (hint hdb.neg)]
    congr 1 with x
    rw [← add_apply, ← wedge_add_left, add_neg_cancel_right]
  constructor
  · intro h
    simpa using (h.congr' (hsplit.mono fun _ h ↦ h.symm)).sub h₀
  · intro h
    simpa using (h₀.add h).congr' hsplit

/-! ### The comparison after a linear change of coordinates -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The pulled-back pair.** For a continuous linear map `L`, the connection `L^* b` of the
pulled-back pair `(L^* b, α ∘ L)` is `C¹`, and `L^* (Θ + db)` is the sum of its cutoff current and
the differential of its connection. -/
private theorem contDiff_and_compContinuousLinearMap_cutoffCurrent_add_extDeriv (L : E →L[ℝ] E)
    (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContDiff ℝ 1 (fun x ↦ (b (L x)).compContinuousLinearMap L) ∧ ∀ x,
      (cutoffCurrent χ b α (L x) + extDeriv b (L x)).compContinuousLinearMap L =
        cutoffCurrent χ (fun x ↦ (b (L x)).compContinuousLinearMap L) (α ∘ L) x +
          extDeriv (fun x ↦ (b (L x)).compContinuousLinearMap L) x := by
  have hb' : ContDiff ℝ 1 fun x ↦ (b (L x)).compContinuousLinearMap L := by
    simpa [Function.comp_def] using
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ) L).contDiff.comp
        (hb.comp L.contDiff)
  refine ⟨hb', fun x ↦ ?_⟩
  have h := cutoffCurrent_comp (f := L) (y := x) hα.contDiffAt hb.contDiffAt hχ hχ₀
    L.contDiff.contDiffAt
  simp only [L.fderiv] at h
  rw [h, L.extDeriv_pullback (hb.differentiable one_ne_zero (L x))]
  ext v
  simp

/-- **The comparison for a pulled-back pair.** There is a constant `C`, depending only on `J` and
the basis `e`, with the following property. Let `L` be an invertible linear map of `E` commuting
with `J`, such as the normal dilation `(z, W) ↦ (z, a W)` of a chart adapted to a curve, and let
`χ`, `ζ`, `K`, `c`, `A₁` and `A₂` be as in
`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le`. Then

`|∫ L^* (Θ - i F_a) ∧ ζ|`
`  ≤ C |det L|⁻¹ (A₂ / c ∫_{L K} |1 - |α|²| + ‖L‖ A₁ / √c ∫_{L K} |∂bar_a α|)`,

where `Θ - i F_a = Θ + db`. By `TauCeti.SeibergWitten.integral_cutoffCurrent_add_extDeriv_wedge_eq`
the left side is `|∫ L^* (χ(|α|²) τ) ∧ dζ|`. The integrals on the right are over the image `L K`
of the support, where the pulled-back current is read, and the change of coordinates costs only
the Jacobian `|det L|⁻¹` and the norm of `L`. -/
theorem exists_abs_integral_compContinuousLinearMap_cutoffCurrent_add_extDeriv_wedge_le
    (e : Module.Basis (Fin (2 + n)) ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃L : E →L[ℝ] E⦄ ⦃χ : ℝ → ℝ⦄ ⦃b : E → E [⋀^Fin 1]→L[ℝ] ℝ⦄ ⦃α : E → ℂ⦄
      ⦃ζ : E → E [⋀^Fin n]→L[ℝ] ℝ⦄ ⦃K : Set E⦄ ⦃c A₁ A₂ : ℝ⦄,
      LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 → (∀ v, L (J v) = J (L v)) → 0 < c →
      (∀ t < c, χ t = 0) → (∀ t, |χ t| ≤ 1) → ContDiff ℝ 1 χ → ContDiff ℝ 2 α →
      ContDiff ℝ 1 b → ContDiff ℝ 2 ζ → IsCompact K → tsupport ζ ⊆ K →
      (∀ x, ‖extDeriv ζ x‖ ≤ A₁) → (∀ x, ‖fderiv ℝ (extDeriv ζ) x‖ ≤ A₂) →
      |∫ x, wedge ((cutoffCurrent χ b α (L x) + extDeriv b (L x)).compContinuousLinearMap L)
          (ζ x) e ∂e.addHaar| ≤
        C * |LinearMap.det (L : E →ₗ[ℝ] E)|⁻¹ *
          (A₂ / c * ∫ y in L '' K, |normSq (α y) - 1| ∂e.addHaar +
            ‖L‖ * A₁ / √c * ∫ y in L '' K, ‖covariantDBar J b α y‖ ∂e.addHaar) := by
  obtain ⟨C, hC, hcmp⟩ := exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le J e
  refine ⟨C, hC, ?_⟩
  intro L χ b α ζ K c A₁ A₂ hL hLJ hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc).mono hχc
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  -- The pulled-back pair `(L^* b, α ∘ L)` has cutoff current `L^* Θ`.
  set b' : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦ (b (L x)).compContinuousLinearMap L
  obtain ⟨hb', hpull⟩ :=
    contDiff_and_compContinuousLinearMap_cutoffCurrent_add_extDeriv L hα hb hχ hχ₀
  simp_rw [hpull]
  -- Change of variables: `∫_K f (L x) = |det L|⁻¹ ∫_{L K} f`.
  set d := |LinearMap.det (L : E →ₗ[ℝ] E)|
  have hcv (f : E → ℝ) : ∫ x in K, f (L x) ∂e.addHaar = d⁻¹ * ∫ y in L '' K, f y ∂e.addHaar := by
    have h := LinearMap.integral_image_affine (L : E →ₗ[ℝ] E) 0 f K e.addHaar
    simp only [zero_add, ContinuousLinearMap.coe_coe, smul_eq_mul, integral_const_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (abs_pos.2 hL).ne', one_mul]
  -- `∂bar` of the pulled-back pair is `∂bar_a α ∘ L`, of norm at most `‖L‖ |∂bar_a α|`.
  have h₂ : ∫ x in K, ‖covariantDBar J b' (α ∘ L) x‖ ∂e.addHaar ≤
      ‖L‖ * (d⁻¹ * ∫ y in L '' K, ‖covariantDBar J b α y‖ ∂e.addHaar) := by
    rw [← hcv fun y ↦ ‖covariantDBar J b α y‖, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ((continuous_const.mul
      ((continuous_covariantDBar J (hα.of_le one_le_two) hb.continuous).comp
        L.continuous).norm).continuousOn.integrableOn_compact hK) (.of_forall fun x ↦ ?_)
    have h := covariantDBar_comp J J (b := b) (f := L) (y := x) (hα.differentiable two_ne_zero _)
      L.differentiableAt (by simpa only [L.fderiv] using hLJ)
    simp only [L.fderiv] at h
    simp only [b', h]
    rw [mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  calc |∫ x, wedge (cutoffCurrent χ b' (α ∘ L) x + extDeriv b' x) (ζ x) e ∂e.addHaar|
      ≤ C * (A₂ / c * ∫ x in K, |normSq ((α ∘ L) x) - 1| ∂e.addHaar +
          A₁ / √c * ∫ x in K, ‖covariantDBar J b' (α ∘ L) x‖ ∂e.addHaar) :=
        hcmp hc hχc hχ₁ hχ (hα.comp L.contDiff) hb' hζ hK hζK hA₁ hA₂
    _ ≤ C * (A₂ / c * (d⁻¹ * ∫ y in L '' K, |normSq (α y) - 1| ∂e.addHaar) +
          A₁ / √c * (‖L‖ * (d⁻¹ * ∫ y in L '' K, ‖covariantDBar J b α y‖ ∂e.addHaar))) := by
        rw [Function.comp_def, hcv fun y ↦ |normSq (α y) - 1|]
        gcongr
        exact h₂
    _ = _ := by ring

/-! ### The normal dilation

In a chart `F × ℂ` adapted to a curve, with `F` the tangent directions and `ℂ` the normal line,
the normal dilation is `Φ_a (z, W) = (z, a W)`, the continuous linear map
`(ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ)`. It commutes with `J` when
both factors are `J`-invariant, it has determinant `a²` and, for `0 < a ≤ 1`, norm at most `1`. -/

section NormalDilation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normal dilation `Φ_a (z, W) = (z, a W)` in coordinates. -/
private theorem prodMap_smul_apply (a : ℝ) (v : F × ℂ) :
    (ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ) v = (v.1, a • v.2) := by
  simp [Prod.map]

/-- An almost complex structure of `F × ℂ` preserving both factors commutes with the normal
dilation `(z, W) ↦ (z, a W)`. -/
private theorem prodMap_smul_almostComplexStructure_apply (J : AlmostComplexStructure (F × ℂ))
    (hJF : ∀ z : F, (J (z, 0)).2 = 0) (hJN : ∀ w : ℂ, (J (0, w)).1 = 0) (a : ℝ) (v : F × ℂ) :
    (ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ) (J v) =
      J ((ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ) v) := by
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  have hav : (v.1, a • v.2) = (v.1, 0) + a • ((0 : F), v.2) := by simp
  rw [prodMap_smul_apply, prodMap_smul_apply]
  conv_lhs => rw [hv]
  rw [hav]
  rw [map_add, map_add, map_smul]
  ext
  · simp [hJN v.2]
  · simp [hJF v.1]

/-- For `0 < a ≤ 1` the normal dilation `(z, W) ↦ (z, a W)` has norm at most `1`. -/
private theorem norm_prodMap_smul_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ‖(ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [prodMap_smul_apply, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, one_mul]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ha₁)

variable [FiniteDimensional ℝ F]

/-- The normal dilation `(z, W) ↦ (z, a W)` of `F × ℂ` has determinant `a²`. -/
private theorem det_prodMap_smul (a : ℝ) :
    LinearMap.det (((ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ) :
      F × ℂ →L[ℝ] F × ℂ) : F × ℂ →ₗ[ℝ] F × ℂ) = a ^ 2 := by
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp [LinearMap.det_smul, Complex.finrank_real_complex]

variable [MeasurableSpace F] [BorelSpace F]

/-- **The comparison after the normal dilation, at large parameter.** Let `J` be an almost
complex structure of `F × ℂ` preserving both factors. There is a constant `C₀`, depending only on
`J` and the basis `e`, with the following property. Let `0 < a ≤ 1`, let `χ`, `ζ`, `K`, `c`, `A₁`
and `A₂` be as in `TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le`,
and let the fields `(α, β)`, with connection `i b`, satisfy on the tube `Φ_a K` the coarse bounds of
`TauCeti.SeibergWitten.exists_abs_integral_cutoffCurrent_add_extDeriv_wedge_le_div_add_div_sqrt`
at parameter `r > 0` with constant `C`, `2 C ≤ r`. Then, with `V` the measure of `K`,

`|∫ Φ_a^* (Θ + db) ∧ ζ|`
`  ≤ C₀ (A₂ / c (2 C + V) / (a² r) + A₁ / √c √V C (√(2 C (C + V)) + 1) / (a √r))`.

With `h = (2 r)^(-1/2)` this is `O((h / a)² A₂ + (h / a) A₁)`, uniformly over all fields satisfying
the bounds and all `0 < a ≤ 1`: Taubes's comparison of the dilated cutoff current `Φ_a^* Θ` with the
dilated curvature current, whose test norms `A₁` and `A₂` are the `C¹` and `C²` norms of `ζ`. The
tube `Φ_a K` has measure `a² V`, which is what turns the `L¹` and `L²` bounds of the coarse
estimates into the factors `(h / a)²` and `h / a`. -/
theorem exists_abs_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_le
    (J : AlmostComplexStructure (F × ℂ)) (hJF : ∀ z : F, (J (z, 0)).2 = 0)
    (hJN : ∀ w : ℂ, (J (0, w)).1 = 0) (e : Module.Basis (Fin (2 + n)) ℝ (F × ℂ)) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ ⦃a : ℝ⦄ ⦃χ : ℝ → ℝ⦄ ⦃b : F × ℂ → (F × ℂ) [⋀^Fin 1]→L[ℝ] ℝ⦄
      ⦃α : F × ℂ → ℂ⦄ ⦃β : F × ℂ → B⦄ ⦃ζ : F × ℂ → (F × ℂ) [⋀^Fin n]→L[ℝ] ℝ⦄ ⦃K : Set (F × ℂ)⦄
      ⦃c A₁ A₂ C r : ℝ⦄, 0 < a → a ≤ 1 → 0 < c →
      (∀ t < c, χ t = 0) → (∀ t, |χ t| ≤ 1) → ContDiff ℝ 1 χ → ContDiff ℝ 2 α →
      ContDiff ℝ 1 b → ContDiff ℝ 2 ζ → IsCompact K → tsupport ζ ⊆ K →
      (∀ x, ‖extDeriv ζ x‖ ≤ A₁) → (∀ x, ‖fderiv ℝ (extDeriv ζ) x‖ ≤ A₂) → 0 < r →
      2 * C ≤ r →
      IntegrableOn (fun x ↦ 1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2) ((fun x ↦ (x.1, a • x.2)) '' K) e.addHaar →
      r * ∫ x in (fun x ↦ (x.1, a • x.2)) '' K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂e.addHaar ≤ C →
      (∀ x ∈ (fun x ↦ (x.1, a • x.2)) '' K,
        ‖β x‖ ^ 2 ≤ C / r * max (1 - ‖α x‖ ^ 2) 0 + C / r ^ 2) →
      (∀ x ∈ (fun x ↦ (x.1, a • x.2)) '' K,
        ‖covariantDeriv b α x‖ ^ 2 ≤ C * r * max (1 - ‖α x‖ ^ 2) 0 + C) →
      √(∫ x in (fun x ↦ (x.1, a • x.2)) '' K, ‖covariantDBar J b α x‖ ^ 2 ∂e.addHaar) ≤
        C / √r * (√(∫ x in (fun x ↦ (x.1, a • x.2)) '' K,
          ‖covariantDeriv b α x‖ ^ 2 ∂e.addHaar) + 1) →
      |∫ x, wedge
        ((cutoffCurrent χ b α (x.1, a • x.2) + extDeriv b (x.1, a • x.2)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
          ∂e.addHaar| ≤
        C₀ * (A₂ / c * (2 * C + e.addHaar.real K) / (a ^ 2 * r) + A₁ / √c * √(e.addHaar.real K) *
          (C * (√(2 * C * (C + e.addHaar.real K)) + 1)) / (a * √r)) := by
  obtain ⟨C₀, hC₀, hcmp⟩ :=
    exists_abs_integral_compContinuousLinearMap_cutoffCurrent_add_extDeriv_wedge_le J e
  refine ⟨C₀, hC₀, ?_⟩
  intro a χ b α β ζ K c A₁ A₂ C r ha ha₁ hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂ hr hCr hδ hL1 hβ
    hgrad hDbar
  set L := (ContinuousLinearMap.id ℝ F).prodMap (a • ContinuousLinearMap.id ℝ ℂ) with hLdef
  have hLK : (fun x ↦ (x.1, a • x.2)) '' K = L '' K := by
    simp only [hLdef, prodMap_smul_apply]
  rw [hLK] at hδ hL1 hβ hgrad hDbar
  have hC : 0 ≤ C := (mul_nonneg hr.le (integral_nonneg fun _ ↦ abs_nonneg _)).trans hL1
  have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 0)
  have hA₂0 : 0 ≤ A₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hA₂ 0)
  have hdet := det_prodMap_smul (F := F) a
  have ha₂ : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha₁
  -- The tube `Φ_a K` has measure `a² V`.
  set V := e.addHaar.real K
  have hV : 0 ≤ V := measureReal_nonneg
  have hVL : e.addHaar.real (L '' K) = a ^ 2 * V := by
    have h := Measure.addHaar_image_linearMap e.addHaar (L : F × ℂ →ₗ[ℝ] F × ℂ) K
    rw [ContinuousLinearMap.coe_coe] at h
    rw [measureReal_def, h, hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (sq_nonneg a), ← measureReal_def]
  obtain ⟨h₁, h₂⟩ := setIntegral_abs_normSq_sub_one_le_and_setIntegral_norm_covariantDBar_le J
    hα hb (hK.image L.continuous) hr hCr hδ hL1 hβ hgrad hDbar
  rw [hVL] at h₁ h₂
  -- Since `a ≤ 1`, the tube is no larger than `K`, and `√(a² V) = a √V`.
  have h₁' : ∫ y in L '' K, |normSq (α y) - 1| ∂e.addHaar ≤ (2 * C + V) / r :=
    h₁.trans (by gcongr; exact mul_le_of_le_one_left hV ha₂)
  have h₂' : ∫ y in L '' K, ‖covariantDBar J b α y‖ ∂e.addHaar ≤
      a * (√V * (C * (√(2 * C * (C + V)) + 1))) / √r := by
    refine h₂.trans ?_
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_assoc]
    gcongr
    exact mul_le_of_le_one_left hV ha₂
  have hmain := hcmp (L := L) (by rw [hdet]; exact pow_ne_zero 2 ha.ne')
    (prodMap_smul_almostComplexStructure_apply J hJF hJN a) hc hχc hχ₁ hχ hα hb hζ hK hζK hA₁ hA₂
  rw [hdet, abs_of_pos (pow_pos ha 2)] at hmain
  simp only [hLdef, prodMap_smul_apply] at hmain
  calc _ ≤ _ := hmain
    _ ≤ C₀ * (a ^ 2)⁻¹ * (A₂ / c * ((2 * C + V) / r) +
          1 * A₁ / √c * (a * (√V * (C * (√(2 * C * (C + V)) + 1))) / √r)) := by
        gcongr
        · rw [hLK]
          exact h₁'
        · exact norm_prodMap_smul_le (F := F) ha ha₁
        · rw [hLK]
          exact h₂'
    _ = _ := by
        field_simp

/-- **The dilated cutoff current and the dilated curvature current: the difference.** Let `J` be
an almost complex structure of `F × ℂ` preserving both factors, and let `(α_i, β_i)`, with
connections `i b_i`, be fields indexed along a filter `l`, with dilation factors `0 < a_i ≤ 1` and
parameters `r_i` such that `a_i² r_i → ∞`, that is `h_i / a_i → 0` for `h_i = (2 r_i)^(-1/2)`.
Suppose they eventually satisfy on the tubes `Φ_(a_i) K` the coarse bounds of
`TauCeti.SeibergWitten.exists_abs_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_le` with
a fixed constant `C`. Then for every fixed `C²` test form `ζ` supported in `K`,
`∫ Φ_(a_i)^* (Θ_i + d b_i) ∧ ζ → 0`. No rate of `a_i` is assumed: `a_i` may stay fixed or
tend to `0`. -/
theorem tendsto_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_nhds_zero
    (J : AlmostComplexStructure (F × ℂ)) (hJF : ∀ z : F, (J (z, 0)).2 = 0)
    (hJN : ∀ w : ℂ, (J (0, w)).1 = 0) (e : Module.Basis (Fin (2 + n)) ℝ (F × ℂ)) {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} {b : ι → F × ℂ → (F × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → F × ℂ → ℂ}
    {β : ι → F × ℂ → B} {r : ι → ℝ} {χ : ℝ → ℝ} {ζ : F × ℂ → (F × ℂ) [⋀^Fin n]→L[ℝ] ℝ}
    {K : Set (F × ℂ)} {c C : ℝ} (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i))
    (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i)) (hζ : ContDiff ℝ 2 ζ) (hK : IsCompact K)
    (hζK : tsupport ζ ⊆ K) (ha : ∀ᶠ i in l, 0 < a i ∧ a i ≤ 1)
    (har : Tendsto (fun i ↦ a i ^ 2 * r i) l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2)
      ((fun x ↦ (x.1, a i • x.2)) '' K) e.addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in (fun x ↦ (x.1, a i • x.2)) '' K,
      |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ (fun x ↦ (x.1, a i • x.2)) '' K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ (fun x ↦ (x.1, a i • x.2)) '' K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l,
      √(∫ x in (fun x ↦ (x.1, a i • x.2)) '' K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.addHaar) ≤
        C / √(r i) * (√(∫ x in (fun x ↦ (x.1, a i • x.2)) '' K,
          ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.addHaar) + 1)) :
    Tendsto (fun i ↦ ∫ x, wedge ((cutoffCurrent χ (b i) (α i) (x.1, a i • x.2) +
        extDeriv (b i) (x.1, a i • x.2)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
        ∂e.addHaar) l (𝓝 0) := by
  obtain ⟨C₀, -, hbd⟩ :=
    exists_abs_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_le (B := B) J hJF hJN e
  -- Uniform bounds on `dζ` and its derivative.
  have hcζ : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport ζ) hζK
  have hη : ContDiff ℝ 1 (extDeriv ζ) := contDiff_extDeriv hζ (by norm_num)
  obtain ⟨A₁, hA₁⟩ := hη.continuous.bounded_above_of_compact_support hcζ.extDeriv
  obtain ⟨A₂, hA₂⟩ := (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcζ.extDeriv.fderiv (𝕜 := ℝ))
  set V := e.addHaar.real K
  -- The bound of the previous theorem tends to zero as `a_i² r_i → ∞`.
  have hg : Tendsto (fun i ↦ C₀ * (A₂ / c * (2 * C + V) / (a i ^ 2 * r i) + A₁ / √c * √V *
      (C * (√(2 * C * (C + V)) + 1)) / √(a i ^ 2 * r i))) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop har).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp har))).const_mul C₀
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hα, hb, ha, hδ, hL1, hβ, hgrad, hDbar, har.eventually_gt_atTop 0,
    har.eventually_ge_atTop (2 * C)] with i hαi hbi ⟨hai, hai₁⟩ hδi hL1i hβi hgradi hDbari hpos h2C
  -- Since `0 < a_i ≤ 1`, `r_i ≥ a_i² r_i`, so `r_i > 0` and `2 C ≤ r_i`.
  have hri : 0 < r i := pos_of_mul_pos_right hpos (sq_nonneg _)
  have hCri : 2 * C ≤ r i := h2C.trans (mul_le_of_le_one_left hri.le (pow_le_one₀ hai.le hai₁))
  rw [Real.norm_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hai.le]
  exact hbd hai hai₁ hc hχc hχ₁ hχ hαi hbi hζ hK hζK hA₁ hA₂ hri hCri hδi hL1i hβi hgradi hDbari

/-- **The dilated cutoff currents and the dilated curvature currents have the same limits.** Under
the hypotheses of
`TauCeti.SeibergWitten.tendsto_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_nhds_zero`,
in particular `0 < a_i ≤ 1` and `a_i² r_i → ∞`, for every fixed `C²` test form `ζ` supported in
`K`, the pairings `∫ Φ_(a_i)^* Θ_i ∧ ζ` of the dilated cutoff currents converge to `T` exactly when
the pairings `∫ Φ_(a_i)^* (-d b_i) ∧ ζ` of the dilated curvature
currents do. This identifies the weak limits of Taubes's dilated currents `T_(h,a)` with those of
the dilated curvature currents in every regime with `h / a → 0`. -/
theorem tendsto_integral_prodMap_smul_cutoffCurrent_wedge_iff
    (J : AlmostComplexStructure (F × ℂ)) (hJF : ∀ z : F, (J (z, 0)).2 = 0)
    (hJN : ∀ w : ℂ, (J (0, w)).1 = 0) (e : Module.Basis (Fin (2 + n)) ℝ (F × ℂ)) {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} {b : ι → F × ℂ → (F × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → F × ℂ → ℂ}
    {β : ι → F × ℂ → B} {r : ι → ℝ} {χ : ℝ → ℝ} {ζ : F × ℂ → (F × ℂ) [⋀^Fin n]→L[ℝ] ℝ}
    {K : Set (F × ℂ)} {c C T : ℝ} (hc : 0 < c) (hχc : ∀ t < c, χ t = 0)
    (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 1 χ) (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i))
    (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i)) (hζ : ContDiff ℝ 2 ζ) (hK : IsCompact K)
    (hζK : tsupport ζ ⊆ K) (ha : ∀ᶠ i in l, 0 < a i ∧ a i ≤ 1)
    (har : Tendsto (fun i ↦ a i ^ 2 * r i) l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2)
      ((fun x ↦ (x.1, a i • x.2)) '' K) e.addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in (fun x ↦ (x.1, a i • x.2)) '' K,
      |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ (fun x ↦ (x.1, a i • x.2)) '' K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ (fun x ↦ (x.1, a i • x.2)) '' K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l,
      √(∫ x in (fun x ↦ (x.1, a i • x.2)) '' K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.addHaar) ≤
        C / √(r i) * (√(∫ x in (fun x ↦ (x.1, a i • x.2)) '' K,
          ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.addHaar) + 1)) :
    Tendsto (fun i ↦ ∫ x, wedge
        ((cutoffCurrent χ (b i) (α i) (x.1, a i • x.2)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
        ∂e.addHaar) l (𝓝 T) ↔
      Tendsto (fun i ↦ ∫ x, wedge ((-extDeriv (b i) (x.1, a i • x.2)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
        ∂e.addHaar) l (𝓝 T) := by
  have h₀ := tendsto_integral_prodMap_smul_cutoffCurrent_add_extDeriv_wedge_nhds_zero J hJF hJN e
    hc hχc hχ₁ hχ hα hb hζ hK hζK ha har hδ hL1 hβ hgrad hDbar
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc).mono hχc
  have hcζ : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport ζ) hζK
  -- The pullback of a continuous two-form by a linear map pairs integrably with `ζ`.
  have hint {φ : F × ℂ → (F × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hφ : ContDiff ℝ 0 φ)
      (L : F × ℂ →L[ℝ] F × ℂ) :
      Integrable (fun x ↦ wedge ((φ (L x)).compContinuousLinearMap L) (ζ x) e) e.addHaar := by
    have hψ : ContDiff ℝ 0 fun x ↦ (φ (L x)).compContinuousLinearMap L := by
      simpa [Function.comp_def] using
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ) L).contDiff.comp
          (hφ.comp L.contDiff)
    exact Continuous.integrable_of_hasCompactSupport
      ((hψ.wedge (hζ.of_le (by norm_num))).continuous.eval_const _)
      (hcζ.wedge_left.comp_left (g := fun ω : (F × ℂ) [⋀^Fin (2 + n)]→L[ℝ] ℝ ↦ ω e) rfl)
  -- Split `∫ Φ^* Θ_i ∧ ζ = ∫ Φ^* (Θ_i + d b_i) ∧ ζ + ∫ Φ^* (-d b_i) ∧ ζ`.
  have hsplit : ∀ᶠ i in l,
      ∫ x, wedge ((cutoffCurrent χ (b i) (α i) (x.1, a i • x.2) +
          extDeriv (b i) (x.1, a i • x.2)).compContinuousLinearMap
            ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
          ∂e.addHaar +
        ∫ x, wedge ((-extDeriv (b i) (x.1, a i • x.2)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
          ∂e.addHaar =
      ∫ x, wedge ((cutoffCurrent χ (b i) (α i) (x.1, a i • x.2)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ))) (ζ x) e
        ∂e.addHaar := by
    filter_upwards [hα, hb] with i hαi hbi
    set L := (ContinuousLinearMap.id ℝ F).prodMap (a i • ContinuousLinearMap.id ℝ ℂ) with hLdef
    have hL (x : F × ℂ) : (x.1, a i • x.2) = L x := by rw [hLdef, prodMap_smul_apply]
    have hdb : ContDiff ℝ 0 (extDeriv (b i)) := contDiff_extDeriv hbi (by norm_num)
    have hΘ : ContDiff ℝ 0 (cutoffCurrent χ (b i) (α i)) :=
      contDiff_cutoffCurrent (n := 1) hαi hbi hχ hχ₀ (by norm_num)
    simp only [hL]
    rw [← integral_add (hint (hΘ.add hdb) L) (hint hdb.neg L)]
    congr 1 with x
    rw [← add_apply, ← wedge_add_left]
    congr 2
    ext v
    simp
  constructor
  · intro h
    simpa using (h.congr' (hsplit.mono fun _ h ↦ h.symm)).sub h₀
  · intro h
    simpa using (h₀.add h).congr' hsplit

end NormalDilation

end TauCeti.SeibergWitten
