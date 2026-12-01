/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Normalizing the Hamiltonians of the associativity family

A Hamiltonian is determined by its Hamiltonian vector field only up to a function of time:
`H(t, x)` and `H(t, x) + k(t)` generate the same flow, have the same one-periodic orbits and give
the same Floer equation. This file shows how the energy identity of the associativity family,

`∫ E = ∫ u^*ω + (∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt) - ∫ R_{K_τ}(u)`

(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`),
absorbs a change of normalization of all four kinds of Hamiltonians of the family: the input
Hamiltonians `H i`, the output Hamiltonian `Hout`, and the neck Hamiltonians `G` and `G'` of the
two broken compositions `(x₁ x₂) x₃` and `x₁ (x₂ x₃)`, for a manifold target with a two-form `ω`,
such as a closed symplectic manifold. The integrated curvature of the family enters the support
bounds and energy cutoffs of the associativity homotopy, so this is the bookkeeping of those bounds
under the changes of normalization of the Hamiltonians.

The family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` is additive in the
Hamiltonians, so normalizing `H i` by `k i`, `Hout` by `kout`, `G` by `kG` and `G'` by `kG'` adds
to it the member `κ_τ` of the family of the target-independent Hamiltonians `k i`, `kout`, `kG`
and `kG'` (`TauCeti.Floer.associativityPerturbation_add_const`), which has no Hamiltonian vector
field and does not depend on the target at all
(`TauCeti.Floer.associativityPerturbation_const_target`). Consequently:

* the perturbed derivative `du - X_K`, hence the Floer equation, and the Floer energy density are
  unchanged (`TauCeti.SmoothTwoForm.perturbedMFDeriv_associativityPerturbation_add_const`,
  `TauCeti.SmoothTwoForm.floerEnergyDensity_associativityPerturbation_add_const`);
* off the input punctures of the configuration at `τ`, the curvature changes by the curvature of
  `κ_τ`, which does not depend on the target point
  (`TauCeti.SmoothTwoForm.hamiltonianCurvature_associativityPerturbation_add_const`,
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_associativityPerturbation_const_target`);
* for a neck length `L > 4` and period-one `C¹` functions `k i`, `kout`, `kG` and `kG'`, the
  curvature of `κ_τ` integrates over the sphere minus its punctures to `∑ i, ∫₀¹ k i - ∫₀¹ kout`,
  at every `τ`
  (`TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_associativityPerturbation_const`).
  The normalizations `kG` and `kG'` of the necks contribute nothing: a neck is glued between an
  output end and an input end carrying the same Hamiltonian, so its two boundary terms cancel.

So, for period-one `C¹` Hamiltonians and normalizations, along every map whose curvature for `H`,
`Hout`, `G` and `G'` is integrable, the integrated curvature changes by
`∑ i, ∫₀¹ k i - ∫₀¹ kout`
(`TauCeti.SmoothTwoForm.setIntegral_hamiltonianCurvature_associativityPerturbation_add_const`),
which is exactly the change of the Hamiltonian terms at the asymptotic loops. The two changes cancel
in the energy identity, as they must, since the energy itself is unchanged.

The curvature of `κ_τ` is the exterior derivative `∂_s κ_t - ∂_t κ_s` of a one-form on the domain,
the same for every target. Its integral is computed once, on `ℂ` with its standard symplectic form,
by the energy identity along the constant map `0`, whose energy and area vanish, as for the sphere
with moving input ends in
`TauCeti/Geometry/Symplectic/Floer/PairOfPants/Normalization/MovingEnds.lean`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the energy identity.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Topology

namespace TauCeti

namespace Floer

variable {M : Type*}

/-- A target-independent neck Hamiltonian placed at a puncture is the target-independent family of
its time function placed there. -/
private theorem pi_single_const_target (q : Puncture) (c : ℝ → ℝ) :
    (Pi.single q (fun t (_ : M) ↦ c t) : Puncture → ℝ → M → ℝ) =
      fun r t _ ↦ (Pi.single q c : Puncture → ℝ → ℝ) r t :=
  funext fun r ↦ (Pi.apply_single (fun _ (c : ℝ → ℝ) t (_ : M) ↦ c t) (fun _ ↦ rfl) q c r).symm

/-- **Normalizing the Hamiltonians of the associativity family.** Adding functions `k i`, `kout`,
`kG` and `kG'` of time to the input, output and neck Hamiltonians adds the member of the family of
the target-independent Hamiltonians `k i`, `kout`, `kG` and `kG'`. -/
theorem associativityPerturbation_add_const (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ)
    (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (w : ℂ) (x : M) :
    associativityPerturbation (fun i t y ↦ H i t y + k i t) (fun t y ↦ Hout t y + kout t)
        (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ w x =
      associativityPerturbation H Hout G G' L τ w x +
        associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ w x := by
  -- A neck Hamiltonian placed at a puncture is a family of Hamiltonians indexed by the punctures.
  have hs (q : Puncture) (F : ℝ → M → ℝ) (c : ℝ → ℝ) :
      (Pi.single q (fun t y ↦ F t y + c t) : Puncture → ℝ → M → ℝ) =
        fun r t y ↦ (Pi.single q F : Puncture → ℝ → M → ℝ) r t y +
          (Pi.single q c : Puncture → ℝ → ℝ) r t :=
    funext fun r ↦ (Pi.apply_single₂ (fun _ (F : ℝ → M → ℝ) (c : ℝ → ℝ) t y ↦ F t y + c t)
      (fun _ ↦ by funext t y; simp) q F c r).symm
  simp only [associativityPerturbation_def, puncturedSpherePerturbation_add_const, hs,
    plumbedPerturbation_add_const, pi_single_const_target, smul_add]
  abel

/-- **The associativity family of target-independent Hamiltonians does not depend on the
target**: its values at points of `M` and of `N` agree. -/
theorem associativityPerturbation_const_target {N : Type*} (k : Fin 3 → ℝ → ℝ)
    (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (w : ℂ) (x : M) (y : N) :
    associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ w x =
      associativityPerturbation (fun i t (_ : N) ↦ k i t) (fun t (_ : N) ↦ kout t)
        (fun t (_ : N) ↦ kG t) (fun t (_ : N) ↦ kG' t) L τ w y := by
  simp only [associativityPerturbation_def, pi_single_const_target (M := M),
    pi_single_const_target (M := N), plumbedPerturbation_const_target _ _ _ L w x y]
  congr 2
  ext v
  simp only [puncturedSpherePerturbation_def, add_apply, sum_apply, inputEndPerturbation_apply,
    positivePlanePerturbation_def, negativePlanePerturbation_def]

/-- The components of the family of target-independent Hamiltonians, as functions of the domain
point alone: their values at any target point `y`. -/
private theorem associativityPerturbation_const_target_fun (k : Fin 3 → ℝ → ℝ)
    (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (y : M) (v : ℂ) :
    (fun z (x : M) ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t)
        (fun t (_ : M) ↦ kout t) (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ
        (Complex.equivRealProdCLM.symm z) x v) =
      fun z _ ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) y
        v := by
  funext z x
  rw [associativityPerturbation_const_target k kout kG kG' L τ _ x y]

/-- The components of the normalized family are the components of the original one plus those of
the family of the normalizing functions, evaluated at any target point `y`. -/
private theorem associativityPerturbation_add_const_fun (H : Fin 3 → ℝ → M → ℝ)
    (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (y : M) (v : ℂ) :
    (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
        (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
        (Complex.equivRealProdCLM.symm z) x v) =
      fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x v +
        associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) y
          v := by
  funext z x
  rw [associativityPerturbation_add_const, add_apply,
    associativityPerturbation_const_target k kout kG kG' L τ _ x y]

end Floer

namespace SmoothTwoForm

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace E']
  {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold I ⊤ M]
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {k : Fin 3 → ℝ → ℝ} {kout kG kG' : ℝ → ℝ}
  {L : ℝ}

/-- **Normalizing the Hamiltonians does not change the Floer equation along the associativity
family.** The perturbed derivative `du - X_K` of any map into `M` is the same for the Hamiltonians
`H i`, `Hout`, `G`, `G'` and for `H i + k i`, `Hout + kout`, `G + kG`, `G' + kG'`. -/
@[simp]
theorem perturbedMFDeriv_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ)
    (L τ : ℝ) (u : ℝ × ℝ → M) :
    ω.perturbedMFDeriv
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) u =
      ω.perturbedMFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u := by
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    perturbedMFDeriv_add_const]

/-- **Normalizing the Hamiltonians does not change the energy density along the associativity
family.** -/
@[simp]
theorem floerEnergyDensity_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (H : Fin 3 → ℝ → M → ℝ) (Hout G G' : ℝ → M → ℝ) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ)
    (L τ : ℝ) (u : ℝ × ℝ → M) :
    ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) u =
      ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u := by
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ (u 0),
    floerEnergyDensity_add_const]

/-- The curvature of the associativity family of target-independent Hamiltonians does not depend
on the target point. -/
theorem hamiltonianCurvature_associativityPerturbation_const_target (ω : SmoothTwoForm I M)
    (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (z : ℝ × ℝ) (x y : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z x =
      ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z y := by
  rw [associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x, hamiltonianCurvature_const,
    hamiltonianCurvature_const]

omit [IsManifold I ⊤ M] in
/-- A period-one `C¹` function of time is a period-one `C¹` Hamiltonian on any target. -/
private theorem periodic_and_contMDiff_const_target {h : ℝ → ℝ} (hp : Periodic h 1)
    (hs : ContDiff ℝ 1 h) :
    Periodic (fun t (_ : M) ↦ h t) 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry fun t (_ : M) ↦ h t) :=
  ⟨hp.comp (Function.const M), hs.contMDiff.comp contMDiff_fst⟩

/-- Period-one continuous normalizations of the four kinds of Hamiltonian of the associativity
family are bounded. -/
private theorem exists_abs_le_associativity_const (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') :
    ∃ (B : Fin 3 → ℝ) (Bout BG BG' : ℝ), (∀ i t, |k i t| ≤ B i) ∧ (∀ t, |kout t| ≤ Bout) ∧
      (∀ t, |kG t| ≤ BG) ∧ ∀ t, |kG' t| ≤ BG' := by
  choose B hB using fun i ↦ (hk i).exists_forall_norm_le one_ne_zero (hks i).continuous
  obtain ⟨Bout, hBout⟩ := hkout.exists_forall_norm_le one_ne_zero hkouts.continuous
  obtain ⟨BG, hBG⟩ := hkG.exists_forall_norm_le one_ne_zero hkGs.continuous
  obtain ⟨BG', hBG'⟩ := hkG'.exists_forall_norm_le one_ne_zero hkG's.continuous
  exact ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩

omit [IsManifold I ⊤ M] in
/-- Off the input punctures of the configuration at `τ`, a component of the associativity family,
read in the real coordinates of the domain, is differentiable in the domain point. -/
private theorem differentiableAt_associativityPerturbation_domain (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ}
    {z : ℝ × ℝ} (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) (x : M) (v : ℂ) :
    DifferentiableAt ℝ (fun z' ↦ associativityPerturbation H Hout G G' L τ
      (Complex.equivRealProdCLM.symm z') x v) z := by
  have h := contMDiffAt_uncurry_associativityPerturbation_apply (n := 1) hH hHs hHout hHouts hG
    hGs hG' hG's hL v (q := (τ, z)) hz x
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) 1
      (fun z' : ℝ × ℝ ↦ ((τ, z'), x)) z :=
    (contMDiffAt_const.prodMk_space contMDiffAt_id).prodMk contMDiffAt_const
  exact ((h.comp z hg).mdifferentiableAt one_ne_zero).differentiableAt

/-- **The curvature of the normalized associativity family.** Off the input punctures of the
configuration at `τ`, for a neck length `L > 4`, the curvature of the family of the Hamiltonians
`H i + k i`, `Hout + kout`, `G + kG` and `G' + kG'` is the curvature for `H i`, `Hout`, `G` and
`G'` plus the curvature of the family of the target-independent Hamiltonians `k i`, `kout`, `kG`
and `kG'`. -/
theorem hamiltonianCurvature_associativityPerturbation_add_const (ω : SmoothTwoForm I M)
    (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) {τ : ℝ} {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) z x =
      ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z x +
        ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
            (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
            (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z x := by
  have hc (h : ℝ → ℝ) (hp : Periodic h 1) (hs : ContDiff ℝ 1 h) :=
    periodic_and_contMDiff_const_target (I := I) (M := M) hp hs
  have hdk (v : ℂ) := differentiableAt_associativityPerturbation_domain (I := I)
    (H := fun i t (_ : M) ↦ k i t) (Hout := fun t _ ↦ kout t) (G := fun t _ ↦ kG t)
    (G' := fun t _ ↦ kG' t) (fun i ↦ (hc _ (hk i) (hks i)).1) (fun i ↦ (hc _ (hk i) (hks i)).2)
    (hc _ hkout hkouts).1 (hc _ hkout hkouts).2 (hc _ hkG hkGs).1 (hc _ hkG hkGs).2
    (hc _ hkG' hkG's).1 (hc _ hkG' hkG's).2 hL hz x v
  rw [associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ x,
    associativityPerturbation_add_const_fun H Hout G G' k kout kG kG' L τ x,
    hamiltonianCurvature_add_const ω
      (differentiableAt_associativityPerturbation_domain hH hHs hHout hHouts hG hGs hG' hG's hL
        hz x 1)
      (differentiableAt_associativityPerturbation_domain hH hHs hHout hHouts hG hGs hG' hG's hL
        hz x Complex.I)
      (hdk 1) (hdk Complex.I),
    associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x]

/-- The curvature of the associativity family of target-independent Hamiltonians is the exterior
derivative of a one-form on the domain, whatever the target, so it is the curvature computed on
`ℂ` with its standard symplectic form, at `0`. -/
private theorem hamiltonianCurvature_associativityPerturbation_const_eq_complex
    (ω : SmoothTwoForm I M) (k : Fin 3 → ℝ → ℝ) (kout kG kG' : ℝ → ℝ) (L τ : ℝ) (z : ℝ × ℝ)
    (x : M) :
    ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z x =
      stdComplexSymplecticForm.constSmooth.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
          (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
          (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z 0 := by
  rw [associativityPerturbation_const_target_fun k kout kG kG' L τ x,
    associativityPerturbation_const_target_fun k kout kG kG' L τ x, hamiltonianCurvature_const,
    associativityPerturbation_const_target_fun k kout kG kG' L τ (0 : ℂ),
    associativityPerturbation_const_target_fun k kout kG kG' L τ (0 : ℂ),
    hamiltonianCurvature_const]
  -- Both sides are the same exterior derivative of a one-form on the domain.
  simp only [associativityPerturbation_const_target k kout kG kG' L τ _ x (0 : ℂ)]

/-- **The integrated curvature of a normalization of the associativity family.** For a neck length
`L > 4` and period-one `C¹` functions `k i`, `kout`, `kG` and `kG'` of time, the curvature of the
member at `τ` of the associativity family of the target-independent Hamiltonians `k i`, `kout`,
`kG` and `kG'` on `M` integrates over the sphere minus the input punctures of the configuration at
`τ` to `∑ i, ∫₀¹ k i - ∫₀¹ kout`, along any map `u` and at every `τ`. The normalizations of the
necks contribute nothing. -/
theorem setIntegral_hamiltonianCurvature_associativityPerturbation_const (ω : SmoothTwoForm I M)
    (hk : ∀ i, Periodic (k i) 1) (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1)
    (hkouts : ContDiff ℝ 1 kout) (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG)
    (hkG' : Periodic kG' 1) (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) (τ : ℝ) (u : ℝ × ℝ → M) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          1)
        (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
          (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z) =
      (∑ i, ∫ t in (0 : ℝ)..1, k i t) - ∫ t in (0 : ℝ)..1, kout t := by
  rw [integral_congr_ae (Eventually.of_forall fun z ↦
    hamiltonianCurvature_associativityPerturbation_const_eq_complex ω k kout kG kG' L τ z (u z))]
  obtain ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩ :=
    exists_abs_le_associativity_const hk hks hkout hkouts hkG hkGs hkG' hkG's
  -- Along the constant map `0`, the energy density and the area density vanish.
  have hE : stdComplexSymplecticForm.constSmooth.floerEnergyDensity
      (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
        (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i t (_ : ℂ) ↦ k i t) (fun t (_ : ℂ) ↦ kout t)
        (fun t (_ : ℂ) ↦ kG t) (fun t (_ : ℂ) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I)
      (fun _ ↦ (0 : ℂ)) = 0 := by
    funext z
    rw [SymplecticForm.floerEnergyDensity_constSmooth,
      associativityPerturbation_const_target_fun k kout kG kG' L τ 0,
      associativityPerturbation_const_target_fun k kout kG kG' L τ 0,
      SymplecticForm.floerEnergyDensity_def, SymplecticForm.perturbedFDeriv_const]
    simp
  have hA : (fun z : ℝ × ℝ ↦ (SmoothBundleForm.eval₂ stdComplexSymplecticForm.constSmooth
      ((fun _ ↦ (0 : ℂ)) z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun _ ↦ (0 : ℂ)) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun _ ↦ (0 : ℂ)) z stdComplexLineImag) : ℝ)) = 0 := by
    funext z
    rw [SymplecticForm.eval₂_constSmooth_mfderiv_stdComplexLine _ (fun _ ↦ (0 : ℂ)) z]
    simp
  have hc (h : ℝ → ℝ) (hp : Periodic h 1) (hs : ContDiff ℝ 1 h) :=
    periodic_and_contMDiff_const_target (I := 𝓘(ℝ, ℂ)) (M := ℂ) hp hs
  -- The energy identity for the constant map `0` leaves only the curvature and the end terms.
  have hid := IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation
    (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm)
    (H := fun i t (_ : ℂ) ↦ k i t) (Hout := fun t _ ↦ kout t) (G := fun t _ ↦ kG t)
    (G' := fun t _ ↦ kG' t) (fun i ↦ (hc _ (hk i) (hks i)).1) (fun i ↦ (hc _ (hk i) (hks i)).2)
    (hc _ hkout hkouts).1 (hc _ hkout hkouts).2 (hc _ hkG hkGs).1 (hc _ hkG hkGs).2
    (hc _ hkG' hkG's).1 (hc _ hkG' hkG's).2 hL τ (B := B) (fun i t _ ↦ hB i t)
    (fun t _ ↦ hBout t) (fun t _ ↦ hBG t) (fun t _ ↦ hBG' t) (u := fun _ ↦ (0 : ℂ))
    contMDiffOn_const (x := fun _ _ ↦ 0) (xout := fun _ ↦ 0) (fun _ _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_const_nhds) (by rw [hE]; exact integrableOn_zero)
    (by rw [hA]; exact integrableOn_zero)
  rw [hE, hA] at hid
  simp only [integral_zero', zero_add] at hid
  linarith

/-- **Normalizing the Hamiltonians shifts the integrated curvature of the associativity family.**
For a neck length `L > 4`, along a map whose curvature for `H i`, `Hout`, `G` and `G'` is
integrable over the sphere minus the input punctures of the configuration at `τ`, the integrated
curvature of the family of the Hamiltonians `H i + k i`, `Hout + kout`, `G + kG` and `G' + kG'` is
the integrated curvature for `H i`, `Hout`, `G` and `G'` plus `∑ i, ∫₀¹ k i - ∫₀¹ kout`. This is
also the change of the Hamiltonian terms
`∑ i, ∫₀¹ H_i(t, x_i(t)) dt - ∫₀¹ Hout(t, xout(t)) dt` of the energy identity
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, so the two
changes cancel and the energy identity for the normalized Hamiltonians is the one for `H i`,
`Hout`, `G` and `G'`. -/
theorem setIntegral_hamiltonianCurvature_associativityPerturbation_add_const
    (ω : SmoothTwoForm I M) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hk : ∀ i, Periodic (k i) 1)
    (hks : ∀ i, ContDiff ℝ 1 (k i)) (hkout : Periodic kout 1) (hkouts : ContDiff ℝ 1 kout)
    (hkG : Periodic kG 1) (hkGs : ContDiff ℝ 1 kG) (hkG' : Periodic kG' 1)
    (hkG's : ContDiff ℝ 1 kG') (hL : 4 < L) (τ : ℝ) {u : ℝ × ℝ → M}
    (hu : IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation (fun i t y ↦ H i t y + k i t)
          (fun t y ↦ Hout t y + kout t) (fun t y ↦ G t y + kG t) (fun t y ↦ G' t y + kG' t) L τ
          (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) =
      (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, k i t) - ∫ t in (0 : ℝ)..1, kout t) := by
  obtain ⟨B, Bout, BG, BG', hB, hBout, hBG, hBG'⟩ :=
    exists_abs_le_associativity_const hk hks hkout hkouts hkG hkGs hkG' hkG's
  have hS : IsOpen {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
    isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous
  have hc (h : ℝ → ℝ) (hp : Periodic h 1) (hs : ContDiff ℝ 1 h) :=
    periodic_and_contMDiff_const_target (I := I) (M := M) hp hs
  -- The curvature of the normalization is the exterior derivative of a one-form on the domain, so
  -- it is measurable, and its integrated absolute value is bounded uniformly in `τ`.
  have hκ : Integrable (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i t (_ : M) ↦ k i t) (fun t (_ : M) ↦ kout t)
        (fun t (_ : M) ↦ kG t) (fun t (_ : M) ↦ kG' t) L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) z (u z)) := by
    refine ⟨?_, (ω.lintegral_enorm_hamiltonianCurvature_associativityPerturbation_le
      (fun i ↦ (hc _ (hk i) (hks i)).1) (fun i ↦ (hc _ (hk i) (hks i)).2)
      (hc _ hkout hkouts).1 (hc _ hkout hkouts).2 (hc _ hkG hkGs).1 (hc _ hkG hkGs).2
      (hc _ hkG' hkG's).1 (hc _ hkG' hkG's).2 hL τ (B := B) (fun i t _ ↦ hB i t)
      (fun t _ ↦ hBout t) (fun t _ ↦ hBG t) (fun t _ ↦ hBG' t) u).trans_lt
      (by simp [ENNReal.mul_lt_top, ENNReal.add_lt_top, ENNReal.sum_lt_top])⟩
    simp_rw [associativityPerturbation_const_target_fun k kout kG kG' L τ (u 0),
      hamiltonianCurvature_const]
    fun_prop
  rw [← ω.setIntegral_hamiltonianCurvature_associativityPerturbation_const hk hks hkout hkouts hkG
    hkGs hkG' hkG's hL τ u, ← integral_add hu hκ.integrableOn]
  exact setIntegral_congr_fun hS.measurableSet fun z hz ↦
    ω.hamiltonianCurvature_associativityPerturbation_add_const hH hHs hHout hHouts hG hGs hG'
      hG's hk hks hkout hkouts hkG hkGs hkG' hkG's hL hz (u z)

end SmoothTwoForm

end TauCeti
