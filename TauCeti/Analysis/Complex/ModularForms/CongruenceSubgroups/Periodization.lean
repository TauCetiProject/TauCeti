/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.QuotientMeasure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Energy
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.Topology.Algebra.ConstMulAction.Support
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Periodization to `Γ \ ℍ` and the symmetry of the hyperbolic Laplacian

For a subgroup `Γ ≤ SL(2, ℤ)` and a function `h : ℍ → ℂ`, the *periodization* of `h` is the
function on the quotient `Γ \ ℍ` given by the orbit sum
`Γ z ↦ ∑_{g ∈ G} h (g • z)` over the effective image `G = Γ.map sl2zToPSL2R` of `Γ` in
`PSL(2, ℝ)`. Summing over `G` rather than over `Γ` counts each translate once even when
`-I ∈ Γ`. For `h` with compact support the sum is locally finite, since `G` acts properly
discontinuously, so periodization carries continuous functions to continuous functions and
functions of class `Cⁿ` to functions of class `Cⁿ`. Periodizations of compactly supported smooth
functions serve as the compactly supported smooth test functions of `Γ \ ℍ`.

Two identities connect periodizations with analysis on `ℍ`.

* **Unfolding.** For `f` continuous on `Γ \ ℍ` and `h` continuous with compact support,
  `∫_{Γ \ ℍ} f · periodize h dμ_Γ = ∫_ℍ f(Γ z) h(z) dμ`, where `μ_Γ` is the hyperbolic measure
  `Subgroup.quotientVolume` of `Γ \ ℍ`. The integral over a fundamental domain of the orbit sum is
  the sum over `G` of the integrals over the translated domains, which tile `ℍ`.
* **Commutation with the Laplacian.** The hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)` commutes with
  every Möbius transformation, so `Δ (periodize h) = periodize (Δ h)` for `h` of class `C²` with
  compact support.

Together with Green's identity on `ℍ`, these give the symmetry of `Δ` on the periodizations in
`L²(Γ \ ℍ, μ_Γ)`: `⟨Δ u, v⟩ = ⟨u, Δ v⟩` for the periodizations `u, v` of compactly supported
`C²` functions. The Dirichlet integrand `y² (|∂ₓ u|² + |∂ᵧ u|²)` is invariant under Möbius
transformations, so unfolding once more identifies `⟨Δ u, u⟩` with the Dirichlet energy of `u` on
a fundamental domain, and in particular `Re ⟨Δ u, u⟩ ≥ 0`. Thus `Δ` is a nonnegative symmetric
operator on the compactly supported smooth functions of the quotient, the initial operator whose
closed form defines the Laplacian of `Γ \ ℍ`.

## Main declarations

* `Subgroup.periodize`: the periodization of a function on `ℍ` to `Γ \ ℍ`.
* `Subgroup.continuous_periodize`, `Subgroup.contDiffOn_periodize`: regularity of
  periodizations.
* `Subgroup.hyperbolicLaplacian_periodize`: `Δ (periodize h) = periodize (Δ h)`.
* `Subgroup.integral_mul_periodize`: the unfolding identity.
* `Subgroup.integral_periodize_hyperbolicLaplacian_mul_conj`: the symmetry of `Δ` on
  periodizations, `∫ periodize (Δ h₁) · conj (periodize h₂) dμ_Γ =
  ∫ periodize h₁ · conj (periodize (Δ h₂)) dμ_Γ`.
* `Subgroup.integral_periodize_hyperbolicLaplacian_mul_conj_self`: the energy identity
  `⟨Δ u, u⟩ = ∫_s y² (|∂ₓ u|² + |∂ᵧ u|²) dμ` over a fundamental domain `s`, and its consequence
  `Subgroup.re_integral_periodize_hyperbolicLaplacian_mul_conj_self_nonneg`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §§1.2 and 4.1.
* The unfolding argument adapts Mathlib's `QuotientGroup.integral_eq_integral_automorphize` from
  the quotient of a group by a subgroup to the quotient `Γ \ ℍ`.
-/

public section

noncomputable section

open MeasureTheory MulAction Set Filter Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open Complex (I)
open scoped MatrixGroups ComplexConjugate

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- The point `g • z` lies in the `Γ`-orbit of `z` for every `g` in the effective image of `Γ`. -/
private theorem quotientMk_smul (g : Γ.map sl2zToPSL2R) (z : ℍ) :
    Quotient.mk (orbitRel Γ ℍ) (g • z) = Quotient.mk (orbitRel Γ ℍ) z := by
  obtain ⟨_, γ, hγ, rfl⟩ := g
  exact Quotient.sound ⟨⟨γ, hγ⟩, (sl2zToPSL2R_smul γ z).symm⟩

/-- **The periodization of `h : ℍ → E` to `Γ \ ℍ`**: the orbit sum `Γ z ↦ ∑_g h (g • z)` over the
effective image `Γ.map sl2zToPSL2R` of `Γ` in `PSL(2, ℝ)`. It is well defined on orbits since
reindexing the sum by a group element does not change it; when the sum does not converge, the
value is `0`. Mathlib's `MulAction.automorphize` sums over the acting group itself, which for
`Γ ∋ -I` counts every translate twice; here the sum runs over the effective image while the
quotient remains the quotient by `Γ`, which carries the measure `Subgroup.quotientVolume`. -/
def periodize (h : ℍ → E) : orbitRel.Quotient Γ ℍ → E :=
  Quotient.lift (fun z ↦ ∑' g : Γ.map sl2zToPSL2R, h (g • z)) fun z w hzw ↦ by
    obtain ⟨g, rfl⟩ : ∃ g : Γ.map sl2zToPSL2R, g • w = z := by
      obtain ⟨γ, rfl⟩ := hzw
      exact ⟨⟨sl2zToPSL2R γ, mem_map_of_mem _ γ.property⟩, sl2zToPSL2R_smul γ w⟩
    simp_rw [smul_smul]
    exact (Equiv.mulRight g).tsum_eq fun g' ↦ h (g' • w)

/-- The periodization at the orbit of `z` is the orbit sum at `z`. -/
@[simp]
theorem periodize_mk (h : ℍ → E) (z : ℍ) :
    Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) = ∑' g : Γ.map sl2zToPSL2R, h (g • z) :=
  (rfl)

/-- Periodization commutes with complex conjugation. -/
theorem periodize_conj (h : ℍ → ℂ) (x : orbitRel.Quotient Γ ℍ) :
    Γ.periodize (fun z ↦ conj (h z)) x = conj (Γ.periodize h x) := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [periodize_mk, periodize_mk, Complex.conj_tsum]

variable {Γ}

/-- Near each point, the periodization of a compactly supported function is a finite sum of
translates, over a finite set of group elements outside of which every translate vanishes. -/
theorem exists_finset_eventually_periodize_eq_sum {h : ℍ → E} (hh : HasCompactSupport h)
    (z₀ : ℍ) :
    ∃ s : Finset (Γ.map sl2zToPSL2R), ∀ᶠ z in 𝓝 z₀, (∀ g ∉ s, h (g • z) = 0) ∧
      Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z) = ∑ g ∈ s, h (g • z) :=
  TauCeti.exists_finset_eventually_tsum_eq_sum_comp_smul hh z₀

/-- The periodization of a continuous function with compact support is continuous on `Γ \ ℍ`. -/
theorem continuous_periodize [ContinuousAdd E] {h : ℍ → E} (hh : HasCompactSupport h)
    (hc : Continuous h) : Continuous (Γ.periodize h) := by
  refine Continuous.quotient_lift (continuous_iff_continuousAt.2 fun z₀ ↦ ?_) _
  obtain ⟨s, hs⟩ := exists_finset_eventually_periodize_eq_sum (Γ := Γ) hh z₀
  refine ContinuousAt.congr ?_ (hs.mono fun z hz ↦ hz.2.symm)
  exact (continuous_finsetSum s fun g _ ↦ hc.comp (continuous_const_smul g)).continuousAt

variable {h : ℍ → ℂ}

/-- Read through `ofComplex`, the periodization of a compactly supported function is a finite sum
of translates near each point of `ℍ`, over a finite set of group elements outside of which every
translate vanishes near that point. -/
private theorem exists_finset_eventuallyEq_comp_ofComplex (hh : HasCompactSupport h) (z₀ : ℍ) :
    ∃ s : Finset (Γ.map sl2zToPSL2R),
      (∀ g ∉ s, (fun z ↦ h (g • z)) ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)] (fun _ : ℍ ↦ (0 : ℂ)) ∘ ofComplex) ∧
      (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)]
        (fun z ↦ ∑ g ∈ s, h (g • z)) ∘ ofComplex := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_periodize_eq_sum (Γ := Γ) hh z₀
  refine ⟨s, fun g hg ↦ ?_, ?_⟩ <;>
    rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map] <;>
    filter_upwards [hs] with z hz
  · simp [ofComplex_apply, hz.1 g hg]
  · simp only [Function.comp_apply, ofComplex_apply, hz.2]

/-- The periodization of a compactly supported function of class `Cⁿ` on `ℍ`, read through
`ofComplex`, is of class `Cⁿ` on `ℍ`. -/
theorem contDiffOn_periodize {n : WithTop ℕ∞} (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ n (h ∘ ofComplex) upperHalfPlaneSet) :
    ContDiffOn ℝ n ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex)
      upperHalfPlaneSet := by
  suffices H : ∀ z₀ : ℍ, ContDiffAt ℝ n
      ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z₀ from
    fun w hw ↦ (H ⟨w, hw⟩).contDiffWithinAt
  intro z₀
  obtain ⟨s, -, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ hs
  exact ContDiffAt.sum fun g _ ↦ contDiffAt_comp_psl_smul (g : PSL(2, ℝ))
    (hC.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (g • z₀).im_pos))

/-- **The hyperbolic Laplacian commutes with periodization**: for `h` of class `C²` on `ℍ` with
compact support, `Δ (periodize h) = periodize (Δ h)`. -/
theorem hyperbolicLaplacian_periodize (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) :
    hyperbolicLaplacian (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) =
      fun z ↦ Γ.periodize (hyperbolicLaplacian h) (Quotient.mk (orbitRel Γ ℍ) z) := by
  funext z₀
  have hC' (g : PSL(2, ℝ)) : ContDiffAt ℝ 2 (h ∘ ofComplex) (g • z₀ : ℍ) :=
    hC.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (g • z₀).im_pos)
  obtain ⟨s, hzero, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z₀
  rw [hyperbolicLaplacian_congr_nhds hs,
    hyperbolicLaplacian_fun_sum (s := s) (f := fun (g : Γ.map sl2zToPSL2R) τ ↦ h (g • τ))
      fun g _ ↦ contDiffAt_comp_psl_smul (g : PSL(2, ℝ)) (hC' g),
    periodize_mk, tsum_eq_sum fun g hg ↦ ?_]
  · exact Finset.sum_congr rfl fun g _ ↦ hyperbolicLaplacian_comp_psl_smul (g : PSL(2, ℝ)) (hC' g)
  · -- a translate vanishing near `z₀` has vanishing Laplacian at `z₀`
    rw [Subgroup.smul_def]
    refine (hyperbolicLaplacian_comp_psl_smul (g : PSL(2, ℝ)) (hC' g)).symm.trans ?_
    exact (hyperbolicLaplacian_congr_nhds (hzero g hg)).trans (by
      rw [hyperbolicLaplacian_const, Pi.zero_apply])

variable (Γ)

/-- **The unfolding identity.** For a continuous function `f` on `Γ \ ℍ` and a continuous function
`h` on `ℍ` with compact support, the integral of `f` against the periodization of `h` over
`Γ \ ℍ` is the integral of the lift of `f` against `h` over `ℍ`. -/
theorem integral_mul_periodize {f : orbitRel.Quotient Γ ℍ → ℂ} (hf : Continuous f)
    (hh : HasCompactSupport h) (hc : Continuous h) :
    ∫ x, f x * Γ.periodize h x ∂Γ.quotientVolume =
      ∫ z, f (Quotient.mk (orbitRel Γ ℍ) z) * h z := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  set F : ℍ → ℂ := fun z ↦ f (Quotient.mk (orbitRel Γ ℍ) z) * h z
  have hF : Integrable F :=
    ((hf.comp continuous_quotient_mk').mul hc).integrable_of_hasCompactSupport hh.mul_left
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Γ.periodize h x) Γ.quotientVolume :=
    (measurable_from_quotient.mpr
      ((hf.mul (continuous_periodize hh hc)).comp continuous_quotient_mk').measurable)
      |>.aestronglyMeasurable
  rw [Γ.integral_quotientVolume hs hmeas, hs.integral_eq_setIntegral_tsum hF]
  refine setIntegral_congr_fun₀ hs.nullMeasurableSet fun z _ ↦ ?_
  simp only [periodize_mk, F, quotientMk_smul, tsum_mul_left]

variable {Γ}

/-- The pairing of the periodizations of `Δ h₁` and `h₂` over `Γ \ ℍ`, unfolded to `ℍ`. -/
private theorem integral_periodize_hyperbolicLaplacian_mul_conj_eq {h₁ h₂ : ℍ → ℂ}
    (hh₁ : HasCompactSupport h₁) (hC₁ : ContDiffOn ℝ 2 (h₁ ∘ ofComplex) upperHalfPlaneSet)
    (hh₂ : HasCompactSupport h₂) (hc₂ : Continuous h₂) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h₁) x * conj (Γ.periodize h₂ x) ∂Γ.quotientVolume =
      ∫ z, hyperbolicLaplacian (fun z ↦ Γ.periodize h₁ (Quotient.mk (orbitRel Γ ℍ) z)) z *
        conj (h₂ z) := by
  simp_rw [← periodize_conj]
  rw [integral_mul_periodize Γ (h := fun z ↦ conj (h₂ z))
    (continuous_periodize hh₁.hyperbolicLaplacian (continuous_hyperbolicLaplacian hC₁))
    (hh₂.comp_left (map_zero _)) (Complex.continuous_conj.comp hc₂),
    hyperbolicLaplacian_periodize hh₁ hC₁]

variable (Γ)

/-- **The hyperbolic Laplacian is symmetric on periodizations.** For functions `h₁, h₂` of class
`C²` on `ℍ` with compact support, the periodizations `u = periodize h₁` and `v = periodize h₂`
satisfy `⟨Δ u, v⟩ = ⟨u, Δ v⟩` in `L²(Γ \ ℍ, μ_Γ)`, where `Δ u = periodize (Δ h₁)` and
`Δ v = periodize (Δ h₂)` by `Subgroup.hyperbolicLaplacian_periodize`. -/
theorem integral_periodize_hyperbolicLaplacian_mul_conj {h₁ h₂ : ℍ → ℂ}
    (hh₁ : HasCompactSupport h₁) (hC₁ : ContDiffOn ℝ 2 (h₁ ∘ ofComplex) upperHalfPlaneSet)
    (hh₂ : HasCompactSupport h₂) (hC₂ : ContDiffOn ℝ 2 (h₂ ∘ ofComplex) upperHalfPlaneSet) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h₁) x * conj (Γ.periodize h₂ x) ∂Γ.quotientVolume =
      ∫ x, Γ.periodize h₁ x * conj (Γ.periodize (hyperbolicLaplacian h₂) x)
        ∂Γ.quotientVolume := by
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_eq hh₁ hC₁ hh₂
      (continuous_of_contDiffOn_comp_ofComplex hC₂),
    integral_hyperbolicLaplacian_mul_conj_eq_integral_mul_conj_hyperbolicLaplacian
      (fun z _ ↦ (contDiffOn_periodize hh₁ hC₁).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)) hC₂ hh₂]
  simp_rw [← periodize_conj]
  exact (integral_mul_periodize Γ (h := fun z ↦ conj (hyperbolicLaplacian h₂ z))
    (continuous_periodize hh₁ (continuous_of_contDiffOn_comp_ofComplex hC₁))
    (hh₂.hyperbolicLaplacian.comp_left (map_zero _))
    (Complex.continuous_conj.comp (continuous_hyperbolicLaplacian hC₂))).symm

variable {Γ}

/-- The hyperbolic Dirichlet integrand `y² (∂ₓ u · conj (∂ₓ v) + ∂ᵧ u · conj (∂ᵧ v))` of
`u, v : ℍ → ℂ`, with derivatives read through `ofComplex`. -/
private def dirichletIntegrand (u v : ℍ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * (fderiv ℝ (u ∘ ofComplex) z 1 * conj (fderiv ℝ (v ∘ ofComplex) z 1) +
    fderiv ℝ (u ∘ ofComplex) z I * conj (fderiv ℝ (v ∘ ofComplex) z I))

/-- The orbit sum of the Dirichlet integrand of the periodization `u` of `h` against the
translates of `h` is the Dirichlet integrand of `u` against itself. -/
private theorem tsum_dirichletIntegrand_smul (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) (z : ℍ) :
    ∑' g : Γ.map sl2zToPSL2R,
        dirichletIntegrand (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) h (g • z) =
      dirichletIntegrand (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z))
        (fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) z := by
  set u : ℍ → ℂ := fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)
  have hu : ContDiffOn ℝ 2 (u ∘ ofComplex) upperHalfPlaneSet := contDiffOn_periodize hh hC
  have hdiff {f : ℍ → ℂ} (hf : ContDiffOn ℝ 2 (f ∘ ofComplex) upperHalfPlaneSet) (w : ℍ) :
      DifferentiableAt ℝ (f ∘ ofComplex) w :=
    (hf.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)).differentiableAt
      (by norm_num)
  have hhg (g : PSL(2, ℝ)) : DifferentiableAt ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z :=
    (contDiffAt_comp_psl_smul g
      (hC.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos))).differentiableAt
      (by norm_num)
  -- by conformal invariance, each term is the integrand of `u` against a translate of `h` at `z`
  have hterm (g : Γ.map sl2zToPSL2R) : dirichletIntegrand u h (g • z) =
      (z.im : ℂ) ^ 2 * (fderiv ℝ (u ∘ ofComplex) z 1 *
          conj (fderiv ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z 1) +
        fderiv ℝ (u ∘ ofComplex) z I *
          conj (fderiv ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z I)) := by
    have hinv : (fun τ ↦ u ((g : PSL(2, ℝ)) • τ)) = u :=
      funext fun τ ↦ congrArg (Γ.periodize h) (quotientMk_smul Γ g τ)
    have := im_sq_mul_fderiv_comp_psl_smul (g : PSL(2, ℝ)) (hdiff hu (g • z))
      (hdiff hC (g • z))
    rw [hinv] at this
    exact this.symm
  obtain ⟨s, hzero, hs⟩ := exists_finset_eventuallyEq_comp_ofComplex (Γ := Γ) hh z
  have hfd (e : ℂ) : fderiv ℝ (u ∘ ofComplex) z e =
      ∑ g ∈ s, fderiv ℝ ((fun τ ↦ h (g • τ)) ∘ ofComplex) z e := by
    have hsum := fderiv_fun_sum (𝕜 := ℝ) (x := (z : ℂ)) (u := s)
      (A := fun g ↦ (fun τ ↦ h (g • τ)) ∘ ofComplex) fun g _ ↦ hhg g
    rw [hs.fderiv_eq]
    simp only [Function.comp_def] at hsum ⊢
    simp [hsum]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := s) fun g hg ↦ ?_]
  · simp only [dirichletIntegrand, hfd, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · rw [(hzero g hg).fderiv_eq]
    simp [Function.comp_def]

/-- The Dirichlet integrand of a function of class `C²` on `ℍ` against a compactly supported one
is integrable for the invariant measure. -/
private theorem integrable_dirichletIntegrand {u : ℍ → ℂ}
    (hu : ContDiffOn ℝ 2 (u ∘ ofComplex) upperHalfPlaneSet) (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) :
    Integrable (dirichletIntegrand u h) := by
  have hcont {f : ℍ → ℂ} (hf : ContDiffOn ℝ 2 (f ∘ ofComplex) upperHalfPlaneSet) (e : ℂ) :
      Continuous fun z : ℍ ↦ fderiv ℝ (f ∘ ofComplex) z e :=
    ((hf.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet (by norm_num)).comp_continuous
      continuous_coe fun z ↦ z.im_pos).clm_apply continuous_const
  refine Continuous.integrable_of_hasCompactSupport ?_ (hh.mono' fun z hz ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow 2).mul
      (((hcont hu 1).mul (Complex.continuous_conj.comp (hcont hC 1))).add
        ((hcont hu I).mul (Complex.continuous_conj.comp (hcont hC I))))
  · -- off the support of `h`, the derivatives of `h` vanish
    by_contra hz'
    have h0 : h ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ : ℍ ↦ (0 : ℂ)) ∘ ofComplex := by
      rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      simp [ofComplex_apply, hw]
    exact hz (by simp only [dirichletIntegrand]; rw [h0.fderiv_eq]; simp [Function.comp_def])

/-- Integrated against the invariant measure `dx dy / y²`, the Dirichlet integrand gives the
Euclidean Dirichlet pairing `∫ (∂ₓ u · conj (∂ₓ v) + ∂ᵧ u · conj (∂ᵧ v)) dx dy`. -/
private theorem integral_dirichletIntegrand (u v : ℍ → ℂ) :
    ∫ z, dirichletIntegrand u v z = ∫ w in upperHalfPlaneSet,
      (fderiv ℝ (u ∘ ofComplex) w 1 * conj (fderiv ℝ (v ∘ ofComplex) w 1) +
        fderiv ℝ (u ∘ ofComplex) w I * conj (fderiv ℝ (v ∘ ofComplex) w I)) := by
  rw [integral_eq_setIntegral_inv_im_sq_smul]
  refine setIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun w hw ↦ ?_
  have hw' : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hw)
  simp only [dirichletIntegrand, ofComplex_apply_of_im_pos hw, UpperHalfPlane.coe_mk,
    UpperHalfPlane.mk_im]
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- **The energy identity on `Γ \ ℍ`.** For a function `h` of class `C²` on `ℍ` with compact
support, with periodization `u = periodize h`, and for any fundamental domain `s` of the effective
image of `Γ`, the quadratic form `⟨Δ u, u⟩` in `L²(Γ \ ℍ, μ_Γ)` is the Dirichlet energy
`∫_s (|∂ₓ u|² + |∂ᵧ u|²) dx dy = ∫_s y² (|∂ₓ u|² + |∂ᵧ u|²) dμ` of `u` on the fundamental
domain. -/
theorem integral_periodize_hyperbolicLaplacian_mul_conj_self (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) {s : Set ℍ}
    (hs : IsFundamentalDomain (Γ.map sl2zToPSL2R) s) :
    ∫ x, Γ.periodize (hyperbolicLaplacian h) x * conj (Γ.periodize h x) ∂Γ.quotientVolume =
      ((∫ z in s, z.im ^ 2 *
        (‖fderiv ℝ ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z 1‖ ^ 2 +
          ‖fderiv ℝ ((fun z ↦ Γ.periodize h (Quotient.mk (orbitRel Γ ℍ) z)) ∘ ofComplex) z I‖ ^
            2) : ℝ) : ℂ) := by
  have hu := contDiffOn_periodize (Γ := Γ) hh hC
  -- unfold to `ℍ`, apply Green's identity there, and fold the Dirichlet integrand back
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_eq hh hC hh
      (continuous_of_contDiffOn_comp_ofComplex hC),
    integral_hyperbolicLaplacian_mul_conj (fun z _ ↦ hu.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)) (hC.of_le one_le_two) hh,
    ← integral_dirichletIntegrand,
    hs.integral_eq_setIntegral_tsum (integrable_dirichletIntegrand hu hh hC),
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun₀ hs.nullMeasurableSet fun z _ ↦ ?_
  rw [tsum_dirichletIntegrand_smul hh hC z, dirichletIntegrand, Complex.mul_conj',
    Complex.mul_conj']
  push_cast
  ring

/-- **The hyperbolic Laplacian is nonnegative on periodizations**: for `h` of class `C²` on `ℍ`
with compact support and `u = periodize h`, the real part of `⟨Δ u, u⟩` in `L²(Γ \ ℍ, μ_Γ)` is
nonnegative. -/
theorem re_integral_periodize_hyperbolicLaplacian_mul_conj_self_nonneg (hh : HasCompactSupport h)
    (hC : ContDiffOn ℝ 2 (h ∘ ofComplex) upperHalfPlaneSet) :
    0 ≤ (∫ x, Γ.periodize (hyperbolicLaplacian h) x * conj (Γ.periodize h x)
      ∂Γ.quotientVolume).re := by
  obtain ⟨s, -, -, hs⟩ := exists_isFundamentalDomain (Γ.map sl2zToPSL2R)
  rw [integral_periodize_hyperbolicLaplacian_mul_conj_self hh hC hs, Complex.ofReal_re]
  exact integral_nonneg fun z ↦ by positivity

end Subgroup
