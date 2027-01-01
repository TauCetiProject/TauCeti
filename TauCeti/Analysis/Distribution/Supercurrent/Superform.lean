/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Superform.Integral
public import TauCeti.Analysis.Distribution.Supercurrent.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.RightComm

/-!
# The supercurrent of a superform

Let `E` be a real vector space with a basis `b` of `r` elements and `Ω` an open subset of `E`. A
superform `α` of degree `k` whose coefficients are locally integrable on `Ω` defines the
supercurrent

`[α](η) = ∫ α ∧ η`

on the test superforms `η` of degree `l = 2r - k` on `Ω`. No derivative of `η` occurs, so the same
formula defines a continuous functional on the test superforms of any class `C^n`, and
`Module.Basis.superformCurrent` is this functional; the supercurrent is the case `n = ∞`. The
integral is the one of `Module.Basis.superformIntegral`, normalized by `b`, and the coefficients are
multiplied along a bilinear pairing `B`, which is the multiplication of `ℝ` in the literature. No
orientation of `E` is needed, and `b` enters only through its Haar measure.

The operations on supercurrents extend those on superforms: `D[α] = [Dα]` for a superform `α` that
is `C¹` on `Ω` and `D` one of the operators `d'` and `d''`, and `α ∧ [β] = [α ∧ β]` for `α` smooth
and `β` locally integrable on `Ω`. These identities fix the signs in the definitions of the
operations. The first one is Stokes' theorem for superforms.

## Main definitions

* `Module.Basis.superformCurrent`: the supercurrent `[α]` of a superform `α`.

## Main results

* `Module.Basis.superformCurrent_apply`: `[α](η) = ∫ α ∧ η` for `α` locally integrable on `Ω`.
* `Module.Basis.superformCurrent_comp_monoCLM`: the restriction of `[α]` to an open subset.
* `Module.Basis.supercurrentDerivAlong_superformCurrent`: `d'[α] = [d'α]` and `d''[α] = [d''α]`
  for `α` of class `C¹` on `Ω`.
* `Module.Basis.supercurrentWedge_superformCurrent`: `α ∧ [β] = [α ∧ β]` for `α` smooth and `β`
  locally integrable on `Ω`.
* `Module.Basis.superformCurrent_mem_supercurrentBidegree`: the supercurrent of a superform that has
  bidegree `(p, q)` almost everywhere on `Ω` has bidegree `(p, q)`.
* `Module.Basis.superformCurrent_eq_abs_det_smul`: the dependence on the basis.

## References

* A. Lagerberg, *Super currents and tropical geometry*, Math. Z. 270 (2012), §1.
* A. Mihatsch, *δ-forms on Lubin–Tate space*, arXiv:2112.10018, §2.
-/

public section

noncomputable section

open ContinuousAlternatingMap Filter MeasureTheory TauCeti TestFunction TopologicalSpace
open scoped ContDiff Distributions

namespace Module.Basis

variable {E F₁ F₂ G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G] {r k l : ℕ} {Ω Ω' : Opens E}
  {n n' : ℕ∞} {α β : E → (E × E) [⋀^Fin k]→L[ℝ] F₁}

/-- **The supercurrent `[α]` of a superform `α`** of degree `k`, on a space with a basis `b` of `r`
elements: the functional `η ↦ ∫ α ∧ η` on the test superforms of degree `l = 2r - k` on `Ω`, where
the coefficients are multiplied along the bilinear pairing `B`. It is defined on the test superforms
of any class `C^n`; supercurrents are the case `n = ∞`. If `α` is not locally integrable on `Ω`, it
is zero. -/
def superformCurrent (b : Basis (Fin r) ℝ E) (h : r * 2 = k + l) (B : F₁ →L[ℝ] F₂ →L[ℝ] G)
    (Ω : Opens E) (α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) :
    𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G :=
  integralAgainstBilinCLM
    (ContinuousLinearMap.compL ℝ _ _ G (ContinuousAlternatingMap.apply ℝ (E × E) G (b.interleave h))
      ∘L (ContinuousAlternatingMap.pairedWedgeCLM B).flip) b.addHaar α

variable (b : Basis (Fin r) ℝ E)

section

variable (h : r * 2 = k + l) (B : F₁ →L[ℝ] F₂ →L[ℝ] G)

/-- The supercurrent of a locally integrable superform `α` is `[α](η) = ∫ α ∧ η`. -/
theorem superformCurrent_apply (hα : LocallyIntegrableOn α Ω b.addHaar)
    (η : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂)) :
    b.superformCurrent h B Ω α η =
      b.superformIntegral h fun x ↦ pairedWedge B B.continuous₂ (α x) (η x) := by
  simp [superformCurrent, superformIntegral_def, integralAgainstBilinCLM_eq_integral hα]

/-- The supercurrent of a superform that is not locally integrable is zero. -/
theorem superformCurrent_of_not_locallyIntegrableOn (hα : ¬LocallyIntegrableOn α Ω b.addHaar) :
    (b.superformCurrent h B Ω α : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) = 0 :=
  integralAgainstBilinCLM_eq_zero hα

/-- The coefficient of the product of a locally integrable superform with a test superform is
integrable. -/
theorem integrable_pairedWedge_apply_interleave (hα : LocallyIntegrableOn α Ω b.addHaar)
    (η : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂)) :
    Integrable (fun x ↦ pairedWedge B B.continuous₂ (α x) (η x) (b.interleave h)) b.addHaar := by
  simpa using η.integrable_bilin (ContinuousLinearMap.compL ℝ _ _ G
    (ContinuousAlternatingMap.apply ℝ (E × E) G (b.interleave h)) ∘L
      (ContinuousAlternatingMap.pairedWedgeCLM B).flip) hα

/-- Superforms that agree almost everywhere on `Ω` have the same supercurrent. -/
theorem superformCurrent_congr_ae (hαβ : α =ᵐ[b.addHaar.restrict Ω] β) :
    (b.superformCurrent h B Ω α : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) =
      b.superformCurrent h B Ω β := by
  unfold superformCurrent
  exact integralAgainstBilinCLM_congr_ae _ hαβ

/-- **The supercurrent of a superform commutes with the restriction to an open subset**, for a
superform that is locally integrable on the larger open set. The class of the test superforms may be
raised at the same time. -/
theorem superformCurrent_comp_monoCLM (hn : n ≤ n') (hΩ : Ω' ≤ Ω)
    (hα : LocallyIntegrableOn α Ω b.addHaar) :
    (b.superformCurrent h B Ω α : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) ∘L
        (monoCLM ℝ : 𝓓^{n'}(Ω', (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] _) =
      b.superformCurrent h B Ω' α := by
  ext η
  rw [ContinuousLinearMap.comp_apply, superformCurrent_apply b h B hα,
    superformCurrent_apply b h B (hα.mono_set hΩ), coe_monoCLM_of_le hn hΩ]

@[simp]
theorem superformCurrent_zero :
    (b.superformCurrent h B Ω (0 : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) :
      𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) = 0 := by
  have h0 : LocallyIntegrableOn (0 : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) Ω b.addHaar :=
    fun _ _ ↦ integrableAtFilter_zero
  ext η
  rw [superformCurrent_apply b h B h0]
  simp [superformIntegral_def]

/-- The supercurrent of a sum of locally integrable superforms is the sum of the supercurrents. -/
theorem superformCurrent_add (hα : LocallyIntegrableOn α Ω b.addHaar)
    (hβ : LocallyIntegrableOn β Ω b.addHaar) :
    (b.superformCurrent h B Ω (α + β) : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) =
      b.superformCurrent h B Ω α + b.superformCurrent h B Ω β := by
  ext η
  rw [_root_.add_apply, superformCurrent_apply b h B (hα.add hβ), superformCurrent_apply b h B hα,
    superformCurrent_apply b h B hβ, ← superformIntegral_add b h
      (b.integrable_pairedWedge_apply_interleave h B hα η)
      (b.integrable_pairedWedge_apply_interleave h B hβ η)]
  congr 1
  ext x v
  simp [pairedWedge_add_left]

@[simp]
theorem superformCurrent_smul (c : ℝ) (α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) :
    (b.superformCurrent h B Ω (c • α) : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) =
      c • b.superformCurrent h B Ω α := by
  by_cases hα : LocallyIntegrableOn α Ω b.addHaar
  · ext η
    rw [_root_.smul_apply, superformCurrent_apply b h B (hα.smul c),
      superformCurrent_apply b h B hα, ← superformIntegral_smul]
    congr 1
    ext x v
    simp [pairedWedge_smul_left]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [superformCurrent_of_not_locallyIntegrableOn b h B hα,
        superformCurrent_of_not_locallyIntegrableOn b h B fun hcα ↦
          hα (((locallyIntegrableOn_smul_iff c).1 hcα).resolve_left hc), smul_zero]

@[simp]
theorem superformCurrent_neg (α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) :
    (b.superformCurrent h B Ω (-α) : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) =
      -b.superformCurrent h B Ω α := by
  rw [← neg_one_smul ℝ α, superformCurrent_smul, neg_one_smul]

/-- The supercurrent of a superform depends on the basis only through its Haar measure: for another
basis `b'` it is multiplied by the absolute value of the determinant of `b'` in the basis `b`. -/
theorem superformCurrent_eq_abs_det_smul (b' : Basis (Fin r) ℝ E)
    (α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁) :
    (b'.superformCurrent h B Ω α : 𝓓^{n}(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G) =
      |b.det b'| • b.superformCurrent h B Ω α := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  by_cases hα : LocallyIntegrableOn α Ω b.addHaar
  · ext η
    rw [_root_.smul_apply, superformCurrent_apply b' h B (hα.of_isAddHaarMeasure b'.addHaar),
      superformCurrent_apply b h B hα, superformIntegral_eq_abs_det_smul b h b']
  · rw [superformCurrent_of_not_locallyIntegrableOn b h B hα,
      superformCurrent_of_not_locallyIntegrableOn b' h B fun hα' ↦
        hα (hα'.of_isAddHaarMeasure b.addHaar), smul_zero]

/-- **The supercurrent of a superform of bidegree `(p, q)` almost everywhere on `Ω` has bidegree
`(p, q)`.** -/
theorem superformCurrent_mem_supercurrentBidegree {p q : ℕ}
    (hα : ∀ᵐ x ∂b.addHaar.restrict Ω, α x ∈ bidegree ℝ E E F₁ (Fin k) p q) :
    b.superformCurrent h B Ω α ∈ supercurrentBidegree F₂ G Ω l p q := by
  by_cases hi : LocallyIntegrableOn α Ω b.addHaar
  · refine mem_supercurrentBidegree_iff.2 fun p' q' hpq η hη ↦ ?_
    rw [superformCurrent_apply b h B hi, superformIntegral_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hα] with x hαx
    by_cases hx : x ∈ (Ω : Set E)
    · refine b.apply_interleave_eq_zero_of_mem_bidegree h
        (pairedWedge_mem_bidegree B B.continuous₂ (hαx hx) (hη x)) ?_
      rwa [finrank_eq_card_basis b, Fintype.card_fin] at hpq
    · simp [η.zero_on_compl hx]
  · rw [superformCurrent_of_not_locallyIntegrableOn b h B hi]
    exact Submodule.zero_mem _

end

/-- **The derivative of the supercurrent of a superform is the supercurrent of its derivative**:
`D[α] = [Dα]` for a superform `α` that is `C¹` on `Ω`, where `D` is the derivative along a linear
map `P : E × E → E`. For the two projections this is `d'[α] = [d'α]` and `d''[α] = [d''α]`. -/
theorem supercurrentDerivAlong_superformCurrent (P : E × E →L[ℝ] E) (h : r * 2 = k + (l + 1))
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (hα : ContDiffOn ℝ 1 α Ω) :
    P.supercurrentDerivAlong (b.superformCurrent h B Ω α) =
      b.superformCurrent (h.trans (by ring)) B Ω (P.extDerivAlong α) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hDα := (hα.extDerivAlong (s := 0) P Ω.isOpen (by simp)).continuousOn
  ext η
  rw [ContinuousLinearMap.supercurrentDerivAlong_apply,
    superformCurrent_apply b _ B (hα.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet),
    superformCurrent_apply b (h.trans (by ring)) B (hDα.locallyIntegrableOn Ω.isOpen.measurableSet)]
  simp only [extDerivAlongCLM_apply]
  rw [b.superformIntegral_pairedWedge_extDerivAlong h P B
    (fun x hx ↦ hα.contDiffAt (Ω.isOpen.mem_nhds (η.tsupport_subset hx)))
    (η.contDiff.of_le (by simp)) η.hasCompactSupport,
    neg_one_pow_congr (show Even (k + 1) ↔ Even l by grind), neg_one_pow_smul_neg_one_pow_smul]

/-- **The product of a smooth superform `α` with the supercurrent of a superform `β`** that is
locally integrable on `Ω` is the supercurrent of the product: `α ∧ [β] = [α ∧ β]`, for pairings of
the coefficients whose composites agree. -/
theorem supercurrentWedge_superformCurrent {F₃ F₁₂ F₁₃ : Type*} [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup F₁₃]
    [NormedSpace ℝ F₁₃] {j m : ℕ} {γ : E → (E × E) [⋀^Fin j]→L[ℝ] F₂}
    (μ : F₁ →L[ℝ] F₃ →L[ℝ] F₁₃) (ν : F₂ →L[ℝ] F₁₃ →L[ℝ] G) (μ' : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂)
    (ν' : F₁₂ →L[ℝ] F₃ →L[ℝ] G) (hμ : ∀ x y z, ν y (μ x z) = ν' (μ' x y) z)
    (hl : k + l = m) (h : r * 2 = j + m) (hα : ContDiffOn ℝ ∞ α Ω)
    (hγ : LocallyIntegrableOn γ Ω b.addHaar) :
    μ.supercurrentWedge hl hα (b.superformCurrent h ν Ω γ) =
      b.superformCurrent (show r * 2 = k + j + l by omega) ν' Ω
        fun x ↦ pairedWedge μ' μ'.continuous₂ (α x) (γ x) := by
  subst hl
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hαγ : LocallyIntegrableOn (fun x ↦ pairedWedge μ' μ'.continuous₂ (α x) (γ x)) Ω
      b.addHaar := by
    refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hK hKc ↦ ?_
    simpa using (ContinuousAlternatingMap.pairedWedgeCLM
      μ').flip.integrableOn_of_bilin_of_continuousOn_of_ae_mem
        (hγ.integrableOn_compact_subset hK hKc) (hα.continuousOn.mono hK) hKc
        (ae_restrict_mem hKc.measurableSet)
  ext η
  rw [ContinuousLinearMap.supercurrentWedge_apply, superformCurrent_apply b h ν hγ,
    superformCurrent_apply b _ ν' hαγ, ← superformIntegral_smul, superformIntegral_def,
    superformIntegral_def]
  congr 1
  ext x
  have key := pairedWedge_pairedWedge_left_comm μ' ν' μ ν μ'.continuous₂ ν'.continuous₂
    μ.continuous₂ ν.continuous₂ hμ (α x) (γ x) (η x) (b.interleave h)
  rw [interleave_comp_cast] at key
  rw [Pi.smul_apply, _root_.smul_apply, pairedWedgeCLM_rfl_apply, key, smul_smul, ← pow_add,
    Even.neg_one_pow (by grind), one_smul]

end Module.Basis
