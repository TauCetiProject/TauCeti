/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.Holder

/-!
# The weak equation of a cutoff

Let `a` be a bounded measurable coefficient matrix on `ℝ^{n+1}`, with no ellipticity or continuity
assumed, and let `u ∈ W^{1,q}(Ω)` be a local weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`, that is
`∫_Ω ⟨∇φ, a ∇u⟩ = ∫_Ω f φ + ∫_Ω ⟪G, ∇φ⟫` for the test functions `φ` on `Ω`. This file localizes that
equation. Tested against functions supported in a set `U`, it is an equation between integrals over
`U`. For a smooth compactly supported `ζ` and a constant `c`, the cutoff `w = ζ (u - c)` solves

`-div(a ∇w) = -div (ζ G + (u - c) a ∇ζ) + ζ f + ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫`,

and its extension by zero solves the same equation on the whole space. This is the first step of the
interior regularity theory, which applies whole-space estimates to `w`.

## Main declarations

* `TauCeti.PDE.exists_extendByZero_cutoff`, `TauCeti.PDE.energyFormH1_extendByZero_cutoff_eq` and
  `TauCeti.PDE.setIntegral_cutoff_forcing_eq_zero`: the localization of a local weak solution for
  bounded measurable coefficients. A cutoff of the solution, extended by zero, solves a
  whole-space equation whose scalar forcing has mean zero.
* `TauCeti.PDE.setIntegral_matrixBilinearForm_eq_of_tsupport_subset`: the weak equation of a local
  weak solution, tested against one test function supported in a set `U`, as integrals over `U`.
* `TauCeti.PDE.exists_w1p_forall_setIntegral_eq`: the restriction of a local weak solution to an
  open `V ⊆ Ω` where it has another integrability solves the same equation there.
* `TauCeti.PDE.setIntegral_matrixBilinearForm_smul_eq`: multiplying the coefficients and the
  data of a weak solution by a constant.
* `TauCeti.PDE.setIntegral_matrixBilinearForm_cutoff_eq`: the weak equation of a cutoff
  `ζ (u - c)` of a local weak solution `u ∈ W^{1,q}(Ω)` with a scalar datum, as integrals over a set
  `U ⊆ Ω` of finite measure, for test functions `φ` on any open set with `ζ φ` supported in `U`.
* `TauCeti.PDE.integral_matrixBilinearForm_add_mul_cutoff_eq`: for a local weak solution
  `u ∈ W^{1,p}(Ω)` with a scalar datum, the extension by zero of a cutoff `ζ (u - c)` solves a
  whole-space equation with any zero-order shift `κ`.
* `TauCeti.PDE.integrable_matrixBilinearForm_gradient_and_mul_value_mul`: the left-side terms of
  that equation are integrable.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal ContDiff Distributions Gradient InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ} {Ω U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- **The extension by zero of a cutoff.** For `u ∈ H¹(Ω)`, a constant `c`, and a smooth compactly
supported `ζ` with `tsupport ζ ⊆ U ⊆ Ω`, the function `ζ (u - c)`, extended by zero, lies in
`H¹(ℝ^{n+1})`, with weak gradient `ζ ∇u + (u - c) ∇ζ` on `U` and zero outside. -/
theorem exists_extendByZero_cutoff (hUΩ : U ≤ Ω)
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
    (u : W1p volume Ω 2) {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ U) (c : ℝ) :
    ∃ w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      ∀ᵐ x, W1p.gradient w x = (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
        (fun y => ζ y • W1p.gradient u y + (W1p.value u y - c) • ∇ ζ y) x := by
  obtain ⟨N, hN, hζN, hgradN⟩ := (hζ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hζc
  set uU : W1p volume U 2 := W1p.restrictL hUΩ u + W1p.const (-c)
  have hval : ∀ᵐ x ∂volume.restrict U, W1p.value uU x = W1p.value u x - c := by
    filter_upwards [W1p.value_add_const_ae (W1p.restrictL hUΩ u) (-c),
      W1p.value_restrictL_ae hUΩ u] with x h1 h2
    rw [h1, h2, sub_eq_add_neg]
  have hgr : ∀ᵐ x ∂volume.restrict U, W1p.gradient uU x = W1p.gradient u x := by
    filter_upwards [W1p.gradient_restrictL_ae hUΩ u] with x h
    rw [W1p.gradient_add_const, h]
  have hv := W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (p := 2) (by norm_num) hζ hN
    (fun x _ => hζN x) (fun x _ => hgradN x) hζc hts uU
  refine ⟨W1p0.extendByZeroL le_top ⟨_, hv⟩, ?_⟩
  have h := W1p.gradient_extendByZeroL_contDiffSMul_ae le_top hζ hN (fun x _ => hζN x)
    (fun x _ => hgradN x) uU hv
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h, ae_imp_of_ae_restrict hval, ae_imp_of_ae_restrict hgr] with x hx h1 h2
  rw [hx]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, h1 hxU, h2 hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

/-- The left-side terms of the weak equation of `v ∈ W^{1,p}(ℝ^{n+1})`, tested against a test
function `φ`, are integrable. -/
theorem integrable_matrixBilinearForm_gradient_and_mul_value_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Lam κ : ℝ} (ha : AEStronglyMeasurable a volume)
    (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (v : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (∇ φ x) (W1p.gradient v x)) volume ∧
    Integrable (fun x => κ * W1p.value v x * φ x) volume := by
  have hgφ := (ContDiff.continuous_gradient φ.contDiff (by simp)).memLp_of_hasCompactSupport
    (p := p.conjExponent) (μ := volume) φ.hasCompactSupport.gradient
  have hφ := φ.continuous.memLp_of_hasCompactSupport (p := p.conjExponent) (μ := volume)
    φ.hasCompactSupport
  refine ⟨(memLp_top_matrixBilinearForm ha (ae_of_all _ hbd)).integrable_bilinear_apply hgφ
    (W1p.memLp_gradient v), ?_⟩
  simpa only [Pi.mul_apply, mul_assoc] using ((W1p.memLp_value v).integrable_mul hφ).const_mul κ

/-- Pairings with an essentially bounded field `V` that are integrable on a set `U ⊆ Ω` of finite
measure: `⟪G, V⟫` and `⟪V, a ∇u⟫`, for `u ∈ W^{1,q}(Ω)` and `G ∈ L¹(U)`. -/
private theorem integrable_inner_and_matrixBilinearForm (ha : AEStronglyMeasurable a volume)
    {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUΩ : U ⊆ Ω) [IsFiniteMeasure (volume.restrict U)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : W1p volume Ω q}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : Integrable G (volume.restrict U))
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : MemLp V ∞ (volume.restrict U)) :
    Integrable (fun x => ⟪G x, V x⟫_ℝ) (volume.restrict U) ∧
    Integrable (fun x => matrixBilinearForm (a x) (V x) (W1p.gradient u x))
      (volume.restrict U) := by
  have hgu : Integrable (W1p.gradient u) (volume.restrict U) :=
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hUΩ le_rfl)).integrable
      Fact.out
  exact ⟨(memLp_one_iff_integrable.2 hG).integrable_inner_of_holderConjugate hV,
    (memLp_top_matrixBilinearForm ha.restrict (ae_of_all _ hbd)).integrable_bilinear_apply hV
      (memLp_one_iff_integrable.2 hgu)⟩

/-- The five terms of the weak equation of a cutoff `ζ (u - c)`, tested against a test function `φ`
on any open set, are integrable on a set `U ⊆ Ω` of finite measure, for `u ∈ W^{1,q}(Ω)` and
`f, G ∈ L¹(U)`. -/
private theorem integrable_cutoff_terms (ha : AEStronglyMeasurable a volume)
    {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUΩ : U ⊆ Ω) [IsFiniteMeasure (volume.restrict U)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : W1p volume Ω q}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hG : Integrable G (volume.restrict U)) (hf : Integrable f (volume.restrict U))
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (c : ℝ) {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ : 𝓓(V, ℝ)) :
    Integrable (fun x => matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x)
      (W1p.gradient u x)) (volume.restrict U) ∧
    Integrable (fun x => φ x * matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x))
      (volume.restrict U) ∧
    Integrable (fun x => (W1p.value u x - c) *
      matrixBilinearForm (a x) (∇ φ x) (∇ ζ x)) (volume.restrict U) ∧
    Integrable (fun x => ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ) (volume.restrict U) ∧
    Integrable (fun x => f x * (ζ x * φ x)) (volume.restrict U) := by
  have hφc := φ.hasCompactSupport
  have hgζ : Continuous (∇ ζ) := ContDiff.continuous_gradient hζ (by simp)
  have hgφ : Continuous (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
    ContDiff.continuous_gradient φ.contDiff (by simp)
  have hgζ' := hgζ.memLp_top_of_hasCompactSupport hζc.gradient (volume.restrict U)
  have hgφ' := hgφ.memLp_top_of_hasCompactSupport hφc.gradient (volume.restrict U)
  have hvu : Integrable (fun x => W1p.value u x - c) (volume.restrict U) :=
    (((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hUΩ le_rfl)).integrable
      Fact.out).sub (integrable_const c)
  obtain ⟨hT4, hT1⟩ := integrable_inner_and_matrixBilinearForm ha hbd hUΩ hG (u := u)
    (((hζ.continuous.smul hgφ).add (φ.continuous.smul hgζ)).memLp_top_of_hasCompactSupport
      (hζc.smul_right.add hφc.smul_right) _)
  have hT2 := (integrable_inner_and_matrixBilinearForm ha hbd hUΩ hG (u := u) hgζ').2
  have hT3 := (memLp_top_matrixBilinearForm ha.restrict (ae_of_all _ hbd)).integrable_bilinear_apply
    hgφ' (memLp_one_iff_integrable.2 (hvu.smul_of_top_left hgζ'))
  refine ⟨hT1, hT2.mul_of_top_right (φ.continuous.memLp_top_of_hasCompactSupport hφc _), ?_, hT4,
    hf.mul_of_top_left
      ((hζ.continuous.mul φ.continuous).memLp_top_of_hasCompactSupport hζc.mul_right _)⟩
  simpa only [Pi.smul_apply', map_smul, smul_eq_mul] using hT3

/-- The weak equation `∫_Ω ⟨∇ψ, a ∇u⟩ = ∫_Ω f ψ + ∫_Ω ⟪G, ∇ψ⟫` of `u ∈ W^{1,q}(Ω)`, tested
against one test function `ψ` on `Ω` supported in a set `U`, as integrals over `U`. The set `U`
need be neither measurable nor contained in `Ω`. -/
theorem setIntegral_matrixBilinearForm_eq_of_tsupport_subset
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : W1p volume Ω q}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {ψ : 𝓓(Ω, ℝ)} (hψ : tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ⊆ U)
    (hu : ∫ x in Ω, matrixBilinearForm (a x) (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
      (W1p.gradient u x) = (∫ x in Ω, f x * ψ x) +
        ∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) :
    ∫ x in U, matrixBilinearForm (a x) (∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)
      (W1p.gradient u x) = (∫ x in U, f x * ψ x) +
        ∫ x in U, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ := by
  -- Every integrand vanishes off the support of `ψ`, so its integrals over `U` and `Ω` agree.
  have key (F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (hF : ∀ x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), F x = 0) :
      ∫ x in U, F x = ∫ x in Ω, F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hψ h)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hF x fun h => hx (ψ.tsupport_subset h)).symm
  rw [key _ fun x hx => by simp [(eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx).2],
    key _ fun x hx => by simp [(eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx).1],
    key _ fun x hx => by simp [(eq_zero_and_gradient_eq_zero_of_notMem_tsupport hx).2]]
  exact hu

/-- **Restricting a solution and changing its exponent.** Let `u ∈ W^{1,p}(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in `Ω`, and let the value and gradient of `u` lie in `Lˢ(V)` for
an open `V ⊆ Ω`. Then the restriction of `u` to `V` is represented in `W^{1,s}(V)`, and it solves
the same equation there. -/
theorem exists_w1p_forall_setIntegral_eq {p s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ s)]
    {V : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hVΩ : V ⊆ Ω) (hV : IsOpen V) (u : W1p volume Ω p)
    (hvu : MemLp (W1p.value u) s (volume.restrict V))
    (hgu : MemLp (W1p.gradient u) s (volume.restrict V))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) :
    ∃ v : W1p volume (⟨V, hV⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) s,
      W1p.value v =ᵐ[volume.restrict V] W1p.value u ∧
      W1p.gradient v =ᵐ[volume.restrict V] W1p.gradient u ∧
      ∀ φ : 𝓓((⟨V, hV⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ),
        ∫ x in V, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient v x) =
          (∫ x in V, f x * φ x) + ∫ x in V, ⟪G x, ∇ φ x⟫_ℝ := by
  have hle : (⟨V, hV⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤ Ω := hVΩ
  have h1 := W1p.value_restrictL_ae hle u
  have h2 := W1p.gradient_restrictL_ae hle u
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_memLp (W1p.restrictL hle u)
    (hvu.ae_eq h1.symm) (hgu.ae_eq h2.symm)
  have hgrad := hv2.trans h2
  refine ⟨v, hv1.trans h1, hgrad, fun φ => ?_⟩
  have h := setIntegral_matrixBilinearForm_eq_of_tsupport_subset (U := V)
    (ψ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVΩ⟩) φ.tsupport_subset
    (hu _)
  simp only [TestFunction.coe_mk] at h
  rw [← h]
  exact integral_congr_ae (hgrad.mono fun x hx => by simp only [hx])

/-- Multiplying the coefficients and the data of a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` by
`c` gives a weak solution of the multiplied equation. -/
theorem setIntegral_matrixBilinearForm_smul_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p volume Ω p}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ) (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, matrixBilinearForm ((c • a) x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, (c • f) x * φ x) + ∫ x in Ω, ⟪(c • G) x, ∇ φ x⟫_ℝ := by
  simp only [Pi.smul_apply, matrixBilinearForm_smul_apply, smul_eq_mul, real_inner_smul_left,
    mul_assoc, integral_const_mul, hu φ, mul_add]

/-- The weak equation of `u ∈ W^{1,q}(Ω)` tested against `ζ φ`, for a test function `φ` on any open
set, when `ζ φ` is supported in `U ⊆ Ω`. The equation of `u` is needed only for test functions
supported in `U`. -/
private theorem setIntegral_cutoff_test_eq {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hUΩ : U ⊆ Ω) {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : W1p volume Ω q}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
      ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
        (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ : 𝓓(V, ℝ))
    (hts : tsupport (fun x => ζ x * φ x) ⊆ U) :
    ∫ x in U, matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x)
      (W1p.gradient u x) = (∫ x in U, f x * (ζ x * φ x)) +
        ∫ x in U, ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ := by
  obtain ⟨ψ, hψ, hgradψ⟩ := exists_testFunction_mul (Ω := ⊤) le_top hζ.contDiffOn φ (by simp)
  rw [← hψ] at hts
  have h := setIntegral_matrixBilinearForm_eq_of_tsupport_subset
    (ψ := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts.trans hUΩ⟩) hts (hu _ hts)
  simp only [TestFunction.coe_mk, hgradψ] at h
  simpa only [hψ] using h

/-- **The weak equation of a cutoff, as integrals over `U`.** Let `a` be measurable and bounded by
`Lam`, and let `u ∈ W^{1,q}(Ω)`, `1 ≤ q ≤ ∞`, satisfy the weak form of `-div(a ∇u) = f - div G` for
the test functions supported in a set `U ⊆ Ω` of finite measure, with `f, G ∈ L¹(U)`. For a cutoff
`ζ`, a constant `c` and a test function `φ` on any open set such that `ζ φ` is supported in `U`,

`∫_U a(∇φ, ζ ∇u + (u - c) ∇ζ) =`
`  ∫_U (⟪ζ G + (u - c) a ∇ζ, ∇φ⟫ + (ζ f + (⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫)) φ)`. -/
theorem setIntegral_matrixBilinearForm_cutoff_eq (ha : AEStronglyMeasurable a volume)
    {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hUΩ : U ⊆ Ω) [IsFiniteMeasure (volume.restrict U)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : W1p volume Ω q}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hG : Integrable G (volume.restrict U)) (hf : Integrable f (volume.restrict U))
    (hu : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U →
      ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
        (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (c : ℝ) {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ : 𝓓(V, ℝ))
    (hts : tsupport (fun x => ζ x * φ x) ⊆ U) :
    ∫ x in U, matrixBilinearForm (a x) (∇ φ x)
        (ζ x • W1p.gradient u x + (W1p.value u x - c) • ∇ ζ x) =
      ∫ x in U, (⟪ζ x • G x + (W1p.value u x - c) • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x),
          ∇ φ x⟫_ℝ +
        (ζ x * f x + (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x))) *
          φ x) := by
  obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ :=
    integrable_cutoff_terms ha hbd hUΩ hG hf hζ hζc c φ (u := u)
  have hψeq := setIntegral_cutoff_test_eq hUΩ hu hζ φ hts
  calc ∫ x in U, matrixBilinearForm (a x) (∇ φ x)
        (ζ x • W1p.gradient u x + (W1p.value u x - c) • ∇ ζ x)
      = ∫ x in U, (matrixBilinearForm (a x) (ζ x • ∇ φ x + φ x • ∇ ζ x) (W1p.gradient u x)
          - φ x * matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)
          + (W1p.value u x - c) * matrixBilinearForm (a x) (∇ φ x) (∇ ζ x)) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        ring
    _ = ∫ x in U, ((f x * (ζ x * φ x) + ⟪G x, ζ x • ∇ φ x + φ x • ∇ ζ x⟫_ℝ)
          - φ x * matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)
          + (W1p.value u x - c) * matrixBilinearForm (a x) (∇ φ x) (∇ ζ x)) := by
        have e1 := integral_add (hT1.sub hT2) hT3
        have e3 := integral_add ((hT5.add hT4).sub hT2) hT3
        have e4 := integral_sub (hT5.add hT4) hT2
        simp only [Pi.sub_apply, Pi.add_apply] at e1 e3 e4
        rw [e1, integral_sub hT1 hT2, hψeq, e3, e4, integral_add hT5 hT4]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [inner_add_right, real_inner_smul_right, inner_toEuclideanCLM,
          ← matrixBilinearForm_apply, real_inner_comm (∇ φ x)]
        ring

/-- **The weak equation of a cutoff of a local weak solution.** Let `a` be measurable and bounded
by `Lam`, with no ellipticity or continuity assumed. If `u` solves `-div(a ∇u) = -div G` weakly in
`Ω`, and `w` is the extension by zero of `ζ (u - c)` for a cutoff `ζ` supported in `U ⊆ Ω`, then
`w` solves on the whole space

`-div(a ∇w) = -div (ζ G + (u - c) a ∇ζ) + ⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫`,

both data being supported in `U`. -/
theorem energyFormH1_extendByZero_cutoff_eq (ha : AEStronglyMeasurable a volume)
    {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hUΩ : U ≤ Ω)
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
    {u : W1p volume Ω 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hts : tsupport ζ ⊆ U) (c : ℝ)
    {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2}
    (hw : ∀ᵐ x, W1p.gradient w x = (U : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
      (fun y => ζ y • W1p.gradient u y + (W1p.value u y - c) • ∇ ζ y) x)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x in U, (⟪ζ x • G x + (W1p.value u x - c) • toEuclideanCLM (𝕜 := ℝ) (a x) (∇ ζ x),
          ∇ φ x⟫_ℝ +
        (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) * φ x) := by
  set V := (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
  have hUm : MeasurableSet V := U.isOpen.measurableSet
  -- The energy of `w` is an integral over `U`.
  have hlhs : energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =
      ∫ x in V, matrixBilinearForm (a x) (∇ φ x)
        (ζ x • W1p.gradient u x + (W1p.value u x - c) • ∇ ζ x) := by
    rw [energyFormH1_zero_zero_eq_setIntegral, ← integral_indicator hUm]
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine integral_congr_ae ?_
    have hφg := gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφg
    filter_upwards [hφg, hw] with x h1 h2
    rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
    by_cases hxU : x ∈ V
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, map_zero]
  rw [hlhs]
  simpa only [Pi.zero_apply, mul_zero, zero_add] using
    setIntegral_matrixBilinearForm_cutoff_eq ha hbd (SetLike.coe_subset_coe.2 hUΩ)
      (hG.integrable one_le_two) (f := 0) (integrable_zero _ _ _)
      (fun ψ _ => setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq ((hu ψ).trans (by simp)))
      hζ hζc c φ (tsupport_mul_subset_left.trans hts)

/-- **The cutoff forcing has mean zero.** For measurable coefficients `a` bounded by `Lam`, testing
the equation of a local weak solution with the cutoff `ζ` itself gives
`∫_U (⟪G, ∇ζ⟫ - ⟪∇ζ, a ∇u⟫) = 0`. -/
theorem setIntegral_cutoff_forcing_eq_zero (ha : AEStronglyMeasurable a volume)
    {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam) (hUΩ : U ≤ Ω)
    [IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
    {u : W1p volume Ω 2}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : MemLp G 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ)
    {ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hts : tsupport ζ ⊆ U) :
    ∫ x in U, (⟪G x, ∇ ζ x⟫_ℝ - matrixBilinearForm (a x) (∇ ζ x) (W1p.gradient u x)) = 0 := by
  obtain ⟨hT1, hT2⟩ := integrable_inner_and_matrixBilinearForm ha hbd
    (SetLike.coe_subset_coe.2 hUΩ) (hG.integrable one_le_two) (u := u)
    ((ContDiff.continuous_gradient hζ (by simp)).memLp_top_of_hasCompactSupport hζc.gradient _)
  have h := setIntegral_matrixBilinearForm_eq_of_tsupport_subset
    (ψ := ⟨ζ, hζ, hζc, hts.trans hUΩ⟩) hts
    (setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq (G := G) (f := 0)
      ((hu _).trans (by simp)))
  simp only [TestFunction.coe_mk, Pi.zero_apply, zero_mul, integral_zero, zero_add] at h
  rw [integral_sub hT1 hT2, h, sub_self]

/-- **A cutoff of a local `W^{1,p}` solution solves a shifted problem on the whole space.** Let `a`
be measurable and bounded by `Λ`, and let `u ∈ W^{1,p}(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly
in `Ω`, with `f, G ∈ Lᵖ(V)` on a measurable set `V ⊆ Ω` of finite measure. If
`w ∈ W^{1,p}(ℝ^{n+1})` is `ζ (u - c)` on `V` and zero outside, for a cutoff `ζ` supported in `V`
and a constant `c`, then for every `κ` it solves on the whole space

`-∂ᵢ(aⁱʲ ∂ⱼw) + κ w = F - div H`, `F = ζ f + κ ζ (u - c) + ⟪G, ∇ζ⟫ - ⟨∇ζ, a ∇u⟩`,
`H = ζ G + (u - c) a ∇ζ`,

both data being cut off to `V` and assumed to lie in `Lᵖ` (see
`TauCeti.PDE.eLpNorm_indicator_cutoff_scalar_datum_le` and
`TauCeti.PDE.memLp_indicator_smul_add_smul_toEuclideanCLM`). -/
theorem integral_matrixBilinearForm_add_mul_cutoff_eq
    (ha : AEStronglyMeasurable a volume) {Lam : ℝ} (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    {V : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hV : MeasurableSet V) (hVΩ : V ⊆ Ω)
    [IsFiniteMeasure (volume.restrict V)] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p volume Ω p}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {f ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hG : MemLp G p (volume.restrict V))
    (hf : MemLp f p (volume.restrict V))
    (hu : ∀ φ : 𝓓(Ω, ℝ), ∫ x in Ω, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient u x) =
      (∫ x in Ω, f x * φ x) + ∫ x in Ω, ⟪G x, ∇ φ x⟫_ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hts : tsupport ζ ⊆ V) (c κ : ℝ)
    (hF : MemLp (V.indicator fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - c)) +
      (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) p volume)
    (hH : MemLp (V.indicator fun y => ζ y • G y +
      (W1p.value u y - c) • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)) p volume)
    {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) p}
    (hwv : ∀ᵐ x, W1p.value w x = V.indicator (fun y => ζ y * (W1p.value u y - c)) x)
    (hwg : ∀ᵐ x, W1p.gradient w x =
      V.indicator (fun y => ζ y • W1p.gradient u y + (W1p.value u y - c) • ∇ ζ y) x)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    ∫ x, (matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) + κ * W1p.value w x * φ x) =
      (∫ x, V.indicator (fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - c)) +
          (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))) x * φ x) +
        ∫ x, ⟪V.indicator (fun y => ζ y • G y +
          (W1p.value u y - c) • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)) x, ∇ φ x⟫_ℝ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  replace hF := (memLp_indicator_iff_restrict hV.nullMeasurableSet).1 hF
  replace hH := (memLp_indicator_iff_restrict hV.nullMeasurableSet).1 hH
  set F := fun y => ζ y * f y + κ * (ζ y * (W1p.value u y - c)) +
    (⟪G y, ∇ ζ y⟫_ℝ - matrixBilinearForm (a y) (∇ ζ y) (W1p.gradient u y))
  set H := fun y => ζ y • G y + (W1p.value u y - c) • toEuclideanCLM (𝕜 := ℝ) (a y) (∇ ζ y)
  have hFφ : Integrable (fun x => F x * φ x) (volume.restrict V) :=
    (hF.integrable hp1).mul_of_top_left
      (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)
  have hHφ := integrable_inner_gradient_testFunction hH φ
  have hFH : Integrable (fun x => F x * φ x + ⟪H x, ∇ φ x⟫_ℝ) (volume.restrict V) := hFφ.add hHφ
  obtain ⟨hwB, hwφ⟩ :=
    integrable_matrixBilinearForm_gradient_and_mul_value_mul (κ := κ) ha hbd w φ
  have heq := setIntegral_matrixBilinearForm_cutoff_eq ha hbd hVΩ (hG.integrable hp1)
    (hf.integrable hp1) (fun ψ _ => hu ψ) hζ hζc c φ (tsupport_mul_subset_left.trans hts)
  -- On `V`, the equation of the cutoff is the asserted one without the term `κ w φ`.
  have hB : ∫ x in V, matrixBilinearForm (a x) (∇ φ x) (W1p.gradient w x) =
      ∫ x in V, ((F x * φ x + ⟪H x, ∇ φ x⟫_ℝ) - κ * W1p.value w x * φ x) := by
    refine (setIntegral_congr_ae hV (hwg.mono fun x h hx => ?_)).trans
      (heq.trans (setIntegral_congr_ae hV (hwv.mono fun x h hx => ?_)))
    · rw [h, indicator_of_mem hx]
    · rw [h, indicator_of_mem hx]
      ring
  -- The left side is an integral over `V`.
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := V) (by
      filter_upwards [hwv, hwg] with x h1 h2 hx
      simp [h1, h2, indicator_of_notMem hx]),
    integral_add hwB.restrict hwφ.restrict, hB, integral_sub hFH hwφ.restrict, sub_add_cancel,
    integral_add hFφ hHφ]
  congr 1 <;> rw [← integral_indicator hV] <;>
    refine integral_congr_ae (ae_of_all _ fun x => ?_) <;> by_cases hx : x ∈ V <;> simp [hx]

end PDE

end TauCeti
