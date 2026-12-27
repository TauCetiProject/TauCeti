/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Distribution.Homogeneous
public import TauCeti.Analysis.Distribution.WaveFrontSet.Product
import TauCeti.Analysis.Distribution.RenormalizedExtension.Homogeneous
import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Submersion
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Products of homogeneous distributions

Under Hörmander's wave front condition the product of two distributions homogeneous of degrees `s`
and `t` is homogeneous of degree `s + t`, since the product commutes with dilations. This separates
the product from an extension chosen by renormalization. Suppose that `S` and `T` are given away
from the origin by functions `u` and `v`, and that `s + t = -d`, where `d` is the dimension of `E`.
If the wave front condition held over the origin, then `S T` would be a homogeneous extension of
`u v`. Such an extension exists only if the integral of `u v` over the unit sphere vanishes
(`Distribution.exists_isHomogeneous_restrictCLM_eq_ofFun_iff`).

For `α, β > 0` with `α + β = d` this shows that `‖x‖ ^ (-α)` and `‖x‖ ^ (-β)` do not satisfy the
condition over the origin. Both are locally integrable, but their pointwise product `‖x‖ ^ (-d)` is
not. It has the renormalized extensions of `Distribution.renormalizedExtension`, which depend on a
cutoff, and none of its extensions is homogeneous
(`Distribution.not_exists_isHomogeneous_restrictCLM_eq_ofFun_norm_rpow`). For `d = 4` and
`α = β = 2` this is the square of the function `‖x‖ ^ (-2)`, a multiple of the fundamental solution
of the Laplacian on `ℝ⁴`.

## Main results

* `Distribution.IsHomogeneous.product`: the product of homogeneous distributions is homogeneous.
* `Distribution.ofFun_product_ofFun`: the product of a smooth function and a locally integrable
  function is their pointwise product.
* `Distribution.NoOppositeCovectorsOn.integral_toSphere_mul_eq_zero`: the wave front condition over
  the origin forces the integral of `u v` over the unit sphere to vanish.
* `Distribution.not_noOppositeCovectorsOn_ofFun_norm_rpow_neg`: the condition fails for
  `‖x‖ ^ (-α)` and `‖x‖ ^ (-β)` with `α + β = d`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 3.2 and Theorem 8.2.10.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S T : 𝓓'((⊤ : Opens E), ℂ)} {s t : ℝ}

/-- **The product of homogeneous distributions is homogeneous.** If `S` and `T` are homogeneous of
degrees `s` and `t` and satisfy Hörmander's wave front condition, then `S T` is homogeneous of
degree `s + t`. -/
theorem IsHomogeneous.product (hS : S.IsHomogeneous s) (hT : T.IsHomogeneous t)
    (h : ∀ x, NoOppositeCovectorsOn S T {x}) : (S.product T h).IsHomogeneous (s + t) := by
  refine isHomogeneous_iff.2 fun r hr ↦ ?_
  set e : E ≃L[ℝ] E := .smulLeft (Units.mk0 r hr.ne')
  have he : MapsTo e (⊤ : Opens E) (⊤ : Opens E) := by simp
  have hpull := compCLMOfOpenPartialHomeomorph_product (U := (⊤ : Opens E))
    (e := e.toHomeomorph.toOpenPartialHomeomorph) e.contDiff.contDiffOn e.symm.contDiff.contDiffOn
    (subset_univ _) he h
  have hlin (R : 𝓓'((⊤ : Opens E), ℂ)) : compCLMOfOpenPartialHomeomorph
      e.toHomeomorph.toOpenPartialHomeomorph e.contDiff.contDiffOn e.symm.contDiff.contDiffOn
      (subset_univ _) he R = compCLMOfContinuousLinearEquiv e he R :=
    DFunLike.congr_fun (compCLMOfOpenPartialHomeomorph_eq_compCLMOfContinuousLinearEquiv e he) R
  simp only [hlin] at hpull
  have hS' : compCLMOfContinuousLinearEquiv e he S = ((r ^ s : ℝ) : ℂ) • S := by
    rw [isHomogeneous_iff.1 hS r hr]
    ext φ
    simp
  have hT' : compCLMOfContinuousLinearEquiv e he T = ((r ^ t : ℝ) : ℂ) • T := by
    rw [isHomogeneous_iff.1 hT r hr]
    ext φ
    simp
  simp only [hS', hT'] at hpull
  rw [hpull, product_smul_left (fun x ↦ (h x).smul_right _), product_smul_right h]
  ext φ
  simp [Real.rpow_add hr, mul_assoc]

/-- **The product of a smooth function and a locally integrable function.** If `u` is smooth on `Ω`
and `v` is locally integrable on `Ω`, the product of their distributions is the distribution of
their pointwise product. -/
theorem ofFun_product_ofFun {Ω : Opens E} {u v : E → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hv : LocallyIntegrableOn v Ω)
    (h : ∀ x, NoOppositeCovectorsOn (ofFun Ω u volume ⊤) (ofFun Ω v volume ⊤) {x}) :
    (ofFun Ω u volume ⊤).product (ofFun Ω v volume ⊤) h =
      ofFun Ω (fun x ↦ u x * v x) volume ⊤ := by
  have huv : LocallyIntegrableOn (fun x ↦ u x * v x) Ω :=
    hv.continuousOn_smul Ω.isOpen.isLocallyClosed hu.continuousOn
  ext ψ
  obtain ⟨χ, hχ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hu
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ)
  rw [product_apply_of_apply_eq_integral_left h Ω.isOpen hu
      (fun _ _ ↦ ofFun_apply (hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet))
      ψ.tsupport_subset (χ := χ) (fun x ↦ by simp [hχ, mul_comm]),
    complexPairing_ofFun hv, ofFun_apply huv]
  congr with x
  simp only [hχ, TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.real_smul]
  ring

/-- **An obstruction to the product of homogeneous distributions.** Let `S` and `T` be homogeneous
of degrees `s` and `t` with `s + t = -dim E`, given away from the origin by functions `u` and `v`,
smooth and continuous there. If `S` and `T` have no opposite covectors over the origin, then the
integral of `u v` over the unit sphere vanishes: the product `S T` is a homogeneous extension of
`u v`. -/
theorem NoOppositeCovectorsOn.integral_toSphere_mul_eq_zero {u v : E → ℂ}
    (h : NoOppositeCovectorsOn S T {0}) (hS : S.IsHomogeneous s) (hT : T.IsHomogeneous t)
    (hst : s + t = -finrank ℝ E) (hu : ContDiffOn ℝ ∞ u {0}ᶜ) (hv : ContinuousOn v {0}ᶜ)
    (huv : ∀ r : ℝ, 0 < r → ∀ x ≠ 0,
      u (r • x) * v (r • x) = r ^ (-finrank ℝ E : ℝ) • (u x * v x))
    {Ω' : Opens E} (hΩ' : (Ω' : Set E) = {0}ᶜ)
    (hSu : (Distribution.restrictCLM S : 𝓓'(Ω', ℂ)) = ofFun Ω' u volume ⊤)
    (hTv : (Distribution.restrictCLM T : 𝓓'(Ω', ℂ)) = ofFun Ω' v volume ⊤) :
    ∫ θ : sphere (0 : E) 1, u θ * v θ ∂(volume : Measure E).toSphere = 0 := by
  have hu' : ContDiffOn ℝ ∞ u Ω' := by rwa [hΩ']
  have hv' : LocallyIntegrableOn v Ω' :=
    (hΩ' ▸ hv : ContinuousOn v Ω').locallyIntegrableOn Ω'.isOpen.measurableSet
  -- Away from the origin `S` is smooth, so Hörmander's condition holds everywhere.
  have hall (x : E) : NoOppositeCovectorsOn S T {x} := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact h
    refine noOppositeCovectorsOn_of_apply_eq_integral_left Ω'.isOpen hu' (fun χ hχ ↦ ?_)
      (singleton_subset_iff.2 (hΩ' ▸ hx))
    obtain ⟨ψ, rfl⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ le_top hχ
    rw [← Distribution.restrictCLM_apply, hSu,
      ofFun_apply (hu'.continuousOn.locallyIntegrableOn Ω'.isOpen.measurableSet),
      TestFunction.coe_monoCLM_of_le le_rfl le_top]
  refine (exists_isHomogeneous_restrictCLM_eq_ofFun_iff (n := ⊤)
    (f := fun x ↦ u x * v x) le_top
    (TauCeti.locallyIntegrable_norm_smul_of_continuousOn (hu.continuousOn.mul hv) huv)
    huv hΩ').1 ⟨S.product T hall, ?_, hst ▸ hS.product hT hall⟩
  have hres := restrictCLM_product (U := Ω') le_top hall
  simp only [hSu, hTv] at hres
  rw [hres, ofFun_product_ofFun hu' hv']

/-- The complex function `‖x‖ ^ (-α)` with `α < dim E` is locally integrable. -/
private theorem locallyIntegrable_ofReal_norm_rpow_neg {α : ℝ} (hα : α < finrank ℝ E) :
    LocallyIntegrable (fun x : E ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ)) := by
  have h : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (-α)) := by
    simpa using TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) (neg_lt_neg hα) (0 : E)
  exact locallyIntegrableOn_univ.1
    (Complex.ofRealCLM.locallyIntegrableOn_comp (locallyIntegrableOn_univ.2 h))

/-- The function `‖x‖ ^ (-α)` with `α < dim E` defines a distribution homogeneous of degree `-α`. -/
theorem isHomogeneous_ofFun_norm_rpow_neg {α : ℝ} (hα : α < finrank ℝ E) :
    (ofFun ⊤ (fun x : E ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ)) volume ⊤ :
      𝓓'((⊤ : Opens E), ℂ)).IsHomogeneous (-α) := by
  refine isHomogeneous_ofFun (locallyIntegrable_ofReal_norm_rpow_neg hα)
    fun r hr ↦ ae_of_all _ fun x ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x)]
  simp

/-- **A product that needs renormalization.** On a space of dimension `d = α + β` with `α, β > 0`,
the locally integrable functions `‖x‖ ^ (-α)` and `‖x‖ ^ (-β)` have opposite covectors in their wave
front sets over the origin: Hörmander's criterion does not define their product, `‖x‖ ^ (-d)`. -/
theorem not_noOppositeCovectorsOn_ofFun_norm_rpow_neg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β = finrank ℝ E) :
    ¬ NoOppositeCovectorsOn
      (ofFun ⊤ (fun x : E ↦ ((‖x‖ ^ (-α) : ℝ) : ℂ)) volume ⊤ : 𝓓'((⊤ : Opens E), ℂ))
      (ofFun ⊤ (fun x : E ↦ ((‖x‖ ^ (-β) : ℝ) : ℂ)) volume ⊤) {0} := by
  intro h
  have hd : 0 < finrank ℝ E := by exact_mod_cast hαβ ▸ add_pos hα hβ
  have : Nontrivial E := nontrivial_of_finrank_pos hd
  have hsmooth (γ : ℝ) : ContDiffOn ℝ ∞ (fun x : E ↦ ((‖x‖ ^ (-γ) : ℝ) : ℂ)) {0}ᶜ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_id.norm ℝ fun _ hx ↦ hx).rpow_const_of_ne fun _ hx ↦ norm_ne_zero_iff.2 hx)
  have hloc {γ : ℝ} (hγ : γ < finrank ℝ E) :
      LocallyIntegrableOn (fun x : E ↦ ((‖x‖ ^ (-γ) : ℝ) : ℂ)) (⊤ : Opens E) :=
    (locallyIntegrable_ofReal_norm_rpow_neg hγ).locallyIntegrableOn _
  have hαd : α < finrank ℝ E := by linarith
  have hβd : β < finrank ℝ E := by linarith
  have h0 := h.integral_toSphere_mul_eq_zero (Ω' := ⟨{0}ᶜ, isOpen_compl_singleton⟩)
    (isHomogeneous_ofFun_norm_rpow_neg hαd) (isHomogeneous_ofFun_norm_rpow_neg hβd)
    (by linarith) (hsmooth α) (hsmooth β).continuousOn (fun r hr x _ ↦ ?_) rfl
    (restrictCLM_ofFun le_top (hloc hαd)) (restrictCLM_ofFun le_top (hloc hβd))
  · have hone (θ : sphere (0 : E) 1) :
        ((‖(θ : E)‖ ^ (-α) : ℝ) : ℂ) * ((‖(θ : E)‖ ^ (-β) : ℝ) : ℂ) = 1 := by simp
    simp only [hone, integral_const, mul_one, Complex.real_smul, Complex.ofReal_eq_zero] at h0
    exact (volume : Measure E).toSphere_real_univ_pos.ne' h0
  · rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x),
      Real.mul_rpow hr.le (norm_nonneg x), ← hαβ, neg_add, Real.rpow_add hr, Complex.real_smul]
    push_cast
    ring

end Distribution
