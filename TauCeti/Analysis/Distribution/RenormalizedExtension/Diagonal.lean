/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.RenormalizedExtension.Basic
public import TauCeti.Analysis.Distribution.Submersion
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Renormalized extensions across the diagonal

Let `g` be a function on `E` with a singularity at the origin such that `‖v‖ ^ (k + 1) g v` is
locally integrable. The function `(x, y) ↦ g (x - y)` on `E × E` is singular along the diagonal, and
in general it is not locally integrable there. With the retraction `(x, y) ↦ (y, y)` onto the
diagonal and the cutoff `χ (x - y)`, where `χ` is a cutoff at the origin of `E`, its renormalized
extension is

`φ ↦ ∫∫ (φ (x, y) - χ (x - y) T^k_{(y, y)} φ (x, y)) g (x - y) dx dy`.

This file compares it with the pullback of distributions along the submersion `s (x, y) = x - y`.
A submersion pulls back every distribution, without any choice, and the extension above is `s^* R`,
where `R` is the renormalized extension of `g` across the origin with cutoff `χ`. So the pullback is
canonical and the whole ambiguity is in the extension of `g`: if `χ` is replaced by `χ'`, then for
`k = 0` the extension across the diagonal changes by the multiple `(∫ (χ' - χ) g) δ(x - y)` of the
distribution `φ ↦ ∫ φ (y, y) dy`. By contrast the restriction of `δ(x - y)` itself to the diagonal
is not an admissible pullback
(`Distribution.mem_waveFrontSet_ofFun_one_map_diagonal_and_adjoint_fderiv_apply_eq_zero`).

In quantum field theory `g` is a product of propagators, and `δ(x - y)` is a local counterterm.

## Main results

* `Distribution.IsRenormalizationCutoff.comp_sub`: `(x, y) ↦ χ (x - y)` is a cutoff for the
  retraction onto the diagonal.
* `Distribution.compCLMOfSubmersion_sub_renormalizedExtension`: the renormalized extension of
  `g (x - y)` across the diagonal is the pullback along `(x, y) ↦ x - y` of the renormalized
  extension of `g` across the origin.
* `Distribution.restrictCLM_eq_ofFun_comp_sub_iff`: the extensions of `g (x - y)` across the
  diagonal are the distributions differing from this one by a distribution supported in the
  diagonal.
* `Distribution.renormalizedExtension_diagonal_sub_apply`: the effect of changing the cutoff.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Sections 3.2 and 6.1.
* H. Epstein, V. Glaser, *The role of locality in perturbation theory*, Ann. Inst. H. Poincaré
  Sect. A 19 (1973), 211–295.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TestFunction TopologicalSpace
open scoped ContDiff Distributions LineDeriv Topology

namespace Distribution

open TauCeti

/-! ### The cutoff -/

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] {χ : E → ℝ}

/-- If `χ` is a cutoff at the origin of `E`, then `(x, y) ↦ χ (x - y)` is a cutoff on `E × E` for
the retraction `(x, y) ↦ (y, y)` onto the diagonal. -/
theorem IsRenormalizationCutoff.comp_sub (hχ : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ) :
    IsRenormalizationCutoff ⊤ (fun p : E × E ↦ (p.2, p.2)) fun p ↦ χ (p.1 - p.2) where
  continuousOn_map := by fun_prop
  continuousOn := hχ.continuousOn.comp (by fun_prop) fun _ _ ↦ trivial
  eventually_eq_one p _ hp := by
    have h0 : p.1 - p.2 = 0 := sub_eq_zero.2 (congrArg Prod.fst hp).symm
    have hs : Tendsto (fun q : E × E ↦ q.1 - q.2) (𝓝 p) (𝓝 0) :=
      h0 ▸ (continuous_fst.sub continuous_snd).tendsto p
    exact hs.eventually (hχ.eventually_eq_one 0 trivial rfl)
  exists_isCompact K hK _ := by
    obtain ⟨L, hL, -, h⟩ := hχ.exists_isCompact {0} isCompact_singleton (subset_univ _)
    refine ⟨(fun q : E × E ↦ (q.1 + q.2, q.2)) '' (L ×ˢ (Prod.snd '' K)),
      (hL.prod (hK.image continuous_snd)).image (by fun_prop), subset_univ _, fun p hp hχp ↦ ?_⟩
    exact ⟨(p.1 - p.2, p.2), ⟨h _ rfl hχp, _, hp, rfl⟩, by simp⟩

end Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → F} {k : ℕ} {χ χ' : E → ℝ}

/-! ### Fibre integrals along `(x, y) ↦ x - y` -/

/-- The homeomorphism `(x, y) ↦ (x - y, y)` of `E × E`. -/
private def subShear (E : Type*) [NormedAddCommGroup E] : E × E ≃ₜ E × E where
  toFun p := (p.1 - p.2, p.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by simp
  right_inv q := by simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem measurePreserving_subShear [SecondCountableTopology E] (μ : Measure E) [SFinite μ]
    [μ.IsAddRightInvariant] : MeasurePreserving (subShear E) (μ.prod μ) (μ.prod μ) :=
  measurePreserving_sub_prod μ μ

/-- **Fibre integrals along `(x, y) ↦ x - y`**: the fibre integral of `φ` at `v` is
`∫ φ (v + y, y) dy`. -/
theorem _root_.TestFunction.fiberIntegralCLM_sub_apply {Ω : Opens (E × E)} {Ω' : Opens E}
    {hs : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) Ω}
    {hsΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) Ω Ω'}
    {hsurj : ∀ p ∈ Ω, Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)} (φ : 𝓓(Ω, ℝ)) (v : E) :
    fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj φ v =
      ∫ y, φ (v + y, y) ∂μ :=
  fiberIntegralCLM_apply_eq_integral_of_measurePreserving _ μ μ hs hsΩ hsurj (subShear E)
    (measurePreserving_subShear μ) (fun _ _ ↦ rfl) φ v

/-- The Taylor polynomial at the origin of the fibre integral of `φ` along `(x, y) ↦ x - y` is the
integral over `y` of the Taylor polynomials of `φ` at the points `(y, y)`. -/
private theorem integrable_and_taylorPolynomial_fiberIntegralCLM_sub
    {hs : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E))}
    {hsΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E)) (⊤ : Opens E)}
    {hsurj : ∀ p ∈ (⊤ : Opens (E × E)), Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)}
    (φ : 𝓓((⊤ : Opens (E × E)), ℝ)) (v : E) :
    Integrable (fun y ↦ taylorPolynomial k φ (y, y) (v + y, y)) μ ∧
      taylorPolynomial k (fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj φ)
        0 v = ∫ y, taylorPolynomial k φ (y, y) (v + y, y) ∂μ := by
  -- The term of degree `j` is an iterated derivative of `φ` in the direction `(v, 0)`.
  have hterm (j : ℕ) (y : E) : iteratedFDeriv ℝ j φ (y, y) (fun _ ↦ (v + y, y) - (y, y)) =
      (∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ) (0 + y, y) := by
    rw [iteratedLineDerivOp_apply_eq_iteratedFDeriv, zero_add]
    simp
  have hint (j : ℕ) : Integrable
      (fun y ↦ (∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ) (0 + y, y)) μ := by
    set ψ := ∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ
    refine (ψ.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport ?_
    exact ψ.hasCompactSupport.comp_isClosedEmbedding
      ((show LeftInverse Prod.snd fun y : E ↦ (0 + y, y) from fun _ ↦ rfl).isClosedEmbedding
        continuous_snd (by fun_prop))
  have hderiv (j : ℕ) : ∂^{fun _ : Fin j ↦ v}
      (fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj φ) =
      fiberIntegralCLM (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj
        (∂^{fun _ : Fin j ↦ ((v, 0) : E × E)} φ) := by
    have h := fiberIntegralCLM_iteratedLineDerivOp (μ.prod μ) μ
      (A := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) hs hsΩ hsurj φ
      fun _ : Fin j ↦ (v, 0)
    have hA : (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E) (v, 0) = v := by simp
    rw [hA] at h
    -- The function `p ↦ p.1 - p.2` is the coercion of the linear map `fst - snd`, by definition.
    exact h.symm
  simp only [taylorPolynomial_apply, hterm]
  refine ⟨integrable_finsetSum _ fun j _ ↦ (hint j).fun_smul _, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (hint j).fun_smul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul, ← fiberIntegralCLM_sub_apply (hs := hs) (hsΩ := hsΩ) (hsurj := hsurj),
    ← hderiv, iteratedLineDerivOp_apply_eq_iteratedFDeriv, sub_zero]

/-! ### The extension across the diagonal -/

/-- If `‖v‖ ^ j g v` is locally integrable on `E`, then the function `g (x - y)` times the `j`-th
power of the distance from `(x, y)` to its retraction `(y, y)` is locally integrable on `E × E`. -/
theorem locallyIntegrableOn_norm_sub_pow_smul_comp_sub {j : ℕ}
    (hg : LocallyIntegrable (fun v ↦ ‖v‖ ^ j • g v) μ) (Ω : Opens (E × E)) :
    LocallyIntegrableOn (fun p : E × E ↦ ‖p - (p.2, p.2)‖ ^ j • g (p.1 - p.2)) Ω (μ.prod μ) := by
  have h := (hg.locallyIntegrableOn univ).comp_fst (Y := E) (ν := μ) isOpen_univ
  rw [preimage_univ, locallyIntegrableOn_univ] at h
  have h' : LocallyIntegrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ j • g (p.1 - p.2)) (μ.prod μ) := by
    rw [← (measurePreserving_subShear μ).map_eq] at h
    exact (locallyIntegrable_map_homeomorph (subShear E)).1 h
  refine LocallyIntegrable.locallyIntegrableOn (h'.congr (ae_of_all _ fun p ↦ ?_)) _
  simp [Prod.norm_def]

/-- **The renormalized extension across the diagonal is a pullback.** Let `‖v‖ ^ (k + 1) g v` be
locally integrable on `E`, and let `χ` be a cutoff at the origin. The pullback along
`(x, y) ↦ x - y` of the renormalized extension of `g` across the origin with cutoff `χ` is the
renormalized extension of `(x, y) ↦ g (x - y)` across the diagonal with cutoff `χ (x - y)`. -/
theorem compCLMOfSubmersion_sub_renormalizedExtension
    {hs : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E))}
    {hsΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E)) (⊤ : Opens E)}
    {hsurj : ∀ p ∈ (⊤ : Opens (E × E)), Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)}
    (hg : LocallyIntegrable (fun v ↦ ‖v‖ ^ (k + 1) • g v) μ)
    (hχ : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ) :
    compCLMOfSubmersion (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj
        (renormalizedExtension ⊤ g μ (fun _ ↦ 0) k χ ⊤) =
      renormalizedExtension ⊤ (fun p : E × E ↦ g (p.1 - p.2)) (μ.prod μ) (fun p ↦ (p.2, p.2)) k
        (fun p ↦ χ (p.1 - p.2)) ⊤ := by
  have hg' := locallyIntegrableOn_norm_sub_pow_smul_comp_sub hg ⊤
  have hg0 : LocallyIntegrableOn (fun v ↦ ‖v - 0‖ ^ (k + 1) • g v) (⊤ : Opens E) μ := by
    simpa using hg.locallyIntegrableOn _
  ext φ
  rw [compCLMOfSubmersion_apply, renormalizedExtension_apply le_top hg0 hχ,
    renormalizedExtension_apply le_top hg' hχ.comp_sub]
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have hint := integrable_sub_mul_taylorPolynomial_smul le_top hg' hχ.comp_sub φ
  have he := (measurePreserving_subShear μ).symm (subShear E).toMeasurableEquiv
  have hem := (subShear E).symm.measurableEmbedding
  -- In the coordinates `(v, y) = (x - y, y)`, the right hand side is an integral over `v` of
  -- integrals over `y`.
  have hR := he.integral_comp hem fun p : E × E ↦
    (φ p - χ (p.1 - p.2) * taylorPolynomial k φ (p.2, p.2) p) • g (p.1 - p.2)
  have hint' := (he.integrable_comp_emb hem).2 hint
  refine Eq.trans ?_ hR
  refine Eq.trans ?_ (integral_prod _ hint').symm
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  obtain ⟨hT, hTeq⟩ := integrable_and_taylorPolynomial_fiberIntegralCLM_sub (k := k) (μ := μ)
    (hs := hs) (hsΩ := hsΩ) (hsurj := hsurj) φ v
  have hφv : Integrable (fun y ↦ φ (v + y, y)) μ :=
    (φ.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_isClosedEmbedding
        ((show LeftInverse Prod.snd fun y : E ↦ (v + y, y) from fun _ ↦ rfl).isClosedEmbedding
          continuous_snd (by fun_prop)))
  have hsymm (y : E) : (subShear E).symm (v, y) = (v + y, y) := rfl
  dsimp only
  rw [fiberIntegralCLM_sub_apply, hTeq, ← integral_const_mul, ← integral_sub hφv (hT.const_mul _),
    ← integral_smul_const]
  simp [hsymm]

/-- **The extensions across the diagonal.** Let `‖v‖ ^ (k + 1) g v` be locally integrable on `E`. A
distribution on `E × E` is given by `(x, y) ↦ g (x - y)` away from the diagonal if and only if it
differs from a renormalized extension by a distribution supported in the diagonal. -/
theorem restrictCLM_eq_ofFun_comp_sub_iff (hg : LocallyIntegrable (fun v ↦ ‖v‖ ^ (k + 1) • g v) μ)
    (hχ : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ) {T : 𝓓'((⊤ : Opens (E × E)), F)}
    {Ω' : Opens (E × E)} (hΩ' : (Ω' : Set (E × E)) = (diagonal E)ᶜ) :
    (restrictCLM T : 𝓓'(Ω', F)) = ofFun Ω' (fun p ↦ g (p.1 - p.2)) (μ.prod μ) ⊤ ↔
      dsupport (T - renormalizedExtension ⊤ (fun p : E × E ↦ g (p.1 - p.2)) (μ.prod μ)
        (fun p ↦ (p.2, p.2)) k (fun p ↦ χ (p.1 - p.2)) ⊤) ⊆ diagonal E :=
  restrictCLM_eq_ofFun_iff_dsupport_sub_renormalizedExtension_subset le_top
    (locallyIntegrableOn_norm_sub_pow_smul_comp_sub hg ⊤) hχ.comp_sub (fun _ _ _ ↦ rfl)
    isClosed_diagonal (fun p _ ↦ by simp [Prod.ext_iff, eq_comm])
    (by simp [hΩ', compl_eq_univ_sdiff])

/-- **Changing the cutoff, one subtraction along the diagonal.** Two renormalized extensions of
`g (x - y)` across the diagonal with one Taylor term subtracted differ by a multiple of the
distribution `δ(x - y)`, that is, of `φ ↦ ∫ φ (y, y) dy`. -/
theorem renormalizedExtension_diagonal_sub_apply
    (hg : LocallyIntegrable (fun v ↦ ‖v‖ • g v) μ)
    (hχ : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ)
    (hχ' : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ') (φ : 𝓓((⊤ : Opens (E × E)), ℝ)) :
    (renormalizedExtension ⊤ (fun p : E × E ↦ g (p.1 - p.2)) (μ.prod μ) (fun p ↦ (p.2, p.2)) 0
          (fun p ↦ χ (p.1 - p.2)) ⊤ -
        renormalizedExtension ⊤ (fun p : E × E ↦ g (p.1 - p.2)) (μ.prod μ) (fun p ↦ (p.2, p.2)) 0
          (fun p ↦ χ' (p.1 - p.2)) ⊤) φ =
      (∫ y, φ (y, y) ∂μ) • ∫ v, (χ' v - χ v) • g v ∂μ := by
  have hg1 : LocallyIntegrable (fun v ↦ ‖v‖ ^ (0 + 1) • g v) μ := by simpa using hg
  have hs : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E)) := by fun_prop
  have hsΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E)) (⊤ : Opens E) :=
    fun _ _ ↦ trivial
  have hsurj : ∀ p ∈ (⊤ : Opens (E × E)), Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p) :=
    fun p _ ↦ ContinuousLinearMap.surjective_fderiv_of_surjective
      (A := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
      (fun v ↦ ⟨(v, 0), by simp⟩) p
  rw [← compCLMOfSubmersion_sub_renormalizedExtension (hs := hs) (hsΩ := hsΩ)
      (hsurj := hsurj) hg1 hχ,
    ← compCLMOfSubmersion_sub_renormalizedExtension (hs := hs) (hsΩ := hsΩ)
      (hsurj := hsurj) hg1 hχ', ← map_sub,
    renormalizedExtension_zero_sub_renormalizedExtension_zero le_top
      (by simpa using hg.locallyIntegrableOn _) hχ hχ']
  simp [compCLMOfSubmersion_apply, fiberIntegralCLM_sub_apply]

end Distribution
