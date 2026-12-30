/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.RenormalizedExtension.Basic
public import TauCeti.Analysis.Distribution.Submersion
import TauCeti.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Topology.Algebra.Module.Equiv.Prod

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
where `R` is the renormalized extension of `g` across the origin with cutoff `χ`. So for these
extensions, made with the retraction `(x, y) ↦ (y, y)` and cutoffs of the form `χ (x - y)`, the
pullback is canonical and the only choice is that of the extension of `g` across the origin. Other
extensions across the diagonal differ from these by distributions supported in the diagonal that
need not be pullbacks along `s`. For `k = 0`, the extensions `R_χ` and `R_χ'` across the diagonal
with cutoffs `χ (x - y)` and `χ' (x - y)` satisfy
`R_χ - R_χ' = (∫ (χ' - χ) g) δ(x - y)`, where `δ(x - y)` is the distribution
`φ ↦ ∫ φ (y, y) dy`. By contrast the restriction of `δ(x - y)` itself to the diagonal is not an
admissible pullback
(`Distribution.mem_waveFrontSet_ofFun_one_map_diagonal_and_adjoint_fderiv_apply_eq_zero`).

In quantum field theory `g` is a product of propagators, and `δ(x - y)` is a local counterterm.

## Main results

* `Distribution.IsRenormalizationCutoff.comp_sub`: `(x, y) ↦ χ (x - y)` is a cutoff for the
  retraction onto the diagonal.
* `Distribution.compCLMOfSubmersion_fun_sub_renormalizedExtension_eq`: the renormalized extension of
  `g (x - y)` across the diagonal is the pullback along `(x, y) ↦ x - y` of the renormalized
  extension of `g` across the origin.
* `Distribution.restrictCLM_eq_ofFun_comp_sub_iff`: the extensions of `g (x - y)` across the
  diagonal are the distributions differing from this one by a distribution supported in the
  diagonal.
* `Distribution.renormalizedExtension_zero_sub_renormalizedExtension_zero_comp_sub_apply`: the
  effect of changing the cutoff.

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

/-! ### The extension across the diagonal -/

/-- If `‖v‖ ^ j g v` is locally integrable on `E`, then the function `g (x - y)` times the `j`-th
power of the distance from `(x, y)` to its retraction `(y, y)` is locally integrable on `E × E`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.locallyIntegrableOn_norm_sub_pow_smul_comp_sub
    {j : ℕ} (hg : LocallyIntegrable (fun v ↦ ‖v‖ ^ j • g v) μ) (Ω : Opens (E × E)) :
    LocallyIntegrableOn (fun p : E × E ↦ ‖p - (p.2, p.2)‖ ^ j • g (p.1 - p.2)) Ω (μ.prod μ) := by
  -- Pull back along the surjective linear map `(x, y) ↦ x - y`.
  set A := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  have h := (hg.locallyIntegrableOn univ).comp_surjective (μ := μ.prod μ) (A := A) isOpen_univ
    fun v ↦ ⟨(v, 0), by simp [A]⟩
  rw [preimage_univ] at h
  convert h.mono_set (subset_univ _) using 1
  ext p
  simp [A, Prod.norm_def]

/-- **The renormalized extension across the diagonal is a pullback.** Let `‖v‖ ^ (k + 1) g v` be
locally integrable on `E`, and let `χ` be a cutoff at the origin. The pullback along
`(x, y) ↦ x - y` of the renormalized extension of `g` across the origin with cutoff `χ` is the
renormalized extension of `(x, y) ↦ g (x - y)` across the diagonal with cutoff `χ (x - y)`. -/
theorem compCLMOfSubmersion_fun_sub_renormalizedExtension_eq
    {hs : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E))}
    {hsΩ : MapsTo (fun p : E × E ↦ p.1 - p.2) (⊤ : Opens (E × E)) (⊤ : Opens E)}
    {hsurj : ∀ p ∈ (⊤ : Opens (E × E)), Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p)}
    (hg : LocallyIntegrable (fun v ↦ ‖v‖ ^ (k + 1) • g v) μ)
    (hχ : IsRenormalizationCutoff ⊤ (fun _ : E ↦ 0) χ) :
    compCLMOfSubmersion (μ.prod μ) μ (fun p : E × E ↦ p.1 - p.2) hs hsΩ hsurj
        (renormalizedExtension ⊤ g μ (fun _ ↦ 0) k χ ⊤) =
      renormalizedExtension ⊤ (fun p : E × E ↦ g (p.1 - p.2)) (μ.prod μ) (fun p ↦ (p.2, p.2)) k
        (fun p ↦ χ (p.1 - p.2)) ⊤ := by
  have hg' := hg.locallyIntegrableOn_norm_sub_pow_smul_comp_sub ⊤
  have hg0 : LocallyIntegrableOn (fun v ↦ ‖v - 0‖ ^ (k + 1) • g v) (⊤ : Opens E) μ := by
    simpa using hg.locallyIntegrableOn _
  ext φ
  rw [compCLMOfSubmersion_apply, renormalizedExtension_apply le_top hg0 hχ,
    renormalizedExtension_apply le_top hg' hχ.comp_sub]
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  have hint := integrable_sub_mul_taylorPolynomial_smul le_top hg' hχ.comp_sub φ
  -- In the coordinates `(v, y) = (x - y, y)`, that is, `(x, y) = e (v, y) = (y + v, y)`, the right
  -- hand side is an integral over `v` of integrals over `y`.
  set e := (ContinuousLinearMap.id ℝ E).prodSliceCoords.toHomeomorph
  have hsymm (q : E × E) : e q = (q.1 + q.2, q.2) := by
    simp [e, add_comm]
  have he : MeasurePreserving e (μ.prod μ) (μ.prod μ) := by
    convert measurePreserving_add_prod μ μ using 1
    exact funext hsymm
  have hem := e.measurableEmbedding
  have hR := he.integral_comp hem fun p : E × E ↦
    (φ p - χ (p.1 - p.2) * taylorPolynomial k φ (p.2, p.2) p) • g (p.1 - p.2)
  have hint' := (he.integrable_comp_emb hem).2 hint
  refine Eq.trans ?_ hR
  refine Eq.trans ?_ (integral_prod _ hint').symm
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [fiberIntegralCLM_sub_apply, taylorPolynomial_fiberIntegralCLM_sub_zero_apply,
    ← integral_const_mul, ← integral_sub (integrable_apply_add_self φ v)
      ((integrable_taylorPolynomial_apply_add_self φ k v).const_mul _), ← integral_smul_const]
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
    (hg.locallyIntegrableOn_norm_sub_pow_smul_comp_sub ⊤) hχ.comp_sub (fun _ _ _ ↦ rfl)
    isClosed_diagonal (fun p _ h ↦ by simpa [Prod.ext_iff, eq_comm] using h)
    (by simp [hΩ', compl_eq_univ_sdiff])

/-- **Changing the cutoff, one subtraction along the diagonal.** Two renormalized extensions of
`g (x - y)` across the diagonal with one Taylor term subtracted, for the retraction
`(x, y) ↦ (y, y)` and cutoffs `χ (x - y)` and `χ' (x - y)`, differ by a multiple of the
distribution `δ(x - y)`, that is, of `φ ↦ ∫ φ (y, y) dy`. -/
theorem renormalizedExtension_zero_sub_renormalizedExtension_zero_comp_sub_apply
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
  have hsurj : ∀ p ∈ (⊤ : Opens (E × E)), Surjective (fderiv ℝ (fun p : E × E ↦ p.1 - p.2) p) := by
    intro p _
    rw [(hasFDerivAt_fst.fun_sub hasFDerivAt_snd).fderiv]
    exact fun v ↦ ⟨(v, 0), by simp⟩
  rw [← compCLMOfSubmersion_fun_sub_renormalizedExtension_eq (hs := hs) (hsΩ := hsΩ)
      (hsurj := hsurj) hg1 hχ,
    ← compCLMOfSubmersion_fun_sub_renormalizedExtension_eq (hs := hs) (hsΩ := hsΩ)
      (hsurj := hsurj) hg1 hχ', ← map_sub,
    renormalizedExtension_zero_sub_renormalizedExtension_zero le_top
      (by simpa using hg.locallyIntegrableOn _) hχ hχ']
  simp [compCLMOfSubmersion_apply, fiberIntegralCLM_sub_apply]

end Distribution
