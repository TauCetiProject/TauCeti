/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange

/-!
# The input-exchange family with core perturbations

The moduli spaces of the input-exchange family `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, are made regular by perturbing the datum on the core of `S` by Hamiltonian one-forms
`δ = δ_s ds + δ_t dt` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Transversality`).
This file shows that `K_c + δ` is still a cylindrical datum with output end recentred at `c`, and
bounds its curvature, as `TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore` does for the
pair of pants.

Let `δ` vanish off a set `D`, contained in an open set `U` of the disc `|w| < 3` on which the
signed longitudinal coordinate of every end is at most `1`. On the disc `|w| ≤ 3` every member
`K_c` is the pair-of-pants datum (`TauCeti.Floer.exchangePerturbation_of_norm_le`), so every member
vanishes on `U`, and the curvature of `K_c + δ` is that of `K_c` plus that of `δ`. Since `U` lies
below the height `1` of every end, `K_c + δ` is `K_c` far out on the ends.

## Main results

* `TauCeti.Floer.contMDiffAt_exchangePerturbation_add_perturbationOfComponents`: the components of
  `K_c + δ` are smooth over `S`.
* `TauCeti.Floer.exchangePerturbation_add_perturbationOfComponents_eq_smul_endAngularForm`: beyond
  the height `2` of an input end `q`, `K_c + δ` is `H_q(t) dt`.
* `exchangePerturbation_add_perturbationOfComponents_add_eq_smul_endAngularForm`, in the namespace
  `TauCeti.Floer`: beyond the height `2` of the output end recentred at `c`, `K_c + δ` is
  `H_∞(t) dt`.
* `TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le`: along
  every map, the integral of `|R_{K_c + δ}(u)|` is at most `B₀ + B₁ + B_∞` plus that of
  `|R_δ(u)|`, when `|H_q| ≤ B_q`.
* `exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: for a compact family `δ_p` on a manifold with a
  nondegenerate two-form, along every map sending `D` into a compact target window `Q`, this is at
  most `B₀ + B₁ + B_∞ + C` for one constant `C ≥ 0`, uniformly in `p ∈ A` and `c ∈ [0, 1]`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations and their curvature.
-/

public section

open Set Function MeasureTheory TauCeti.ThricePuncturedSphere
open scoped _root_.Manifold

namespace TauCeti.Floer

/-! ### The core-perturbed members are cylindrical data -/

section Cylindrical

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {c : ℝ} {δs δt : ℝ × ℝ → M → ℝ}

/-- **The core-perturbed members of the input-exchange family are smooth over `S`.** For smooth
one-periodic Hamiltonians `H_q` and a perturbation `δ` with components of class `C^n`, the
components of `K_c + δ` are `C^n` jointly in the point of `S`, in real coordinates, and the target
point. -/
theorem contMDiffAt_exchangePerturbation_add_perturbationOfComponents {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
    [TopologicalSpace M] [ChartedSpace G M] {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (c : ℝ)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt)) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ (exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x +
        perturbationOfComponents δs δt (Complex.equivRealProdCLM.symm z) x) v) (z, x) := by
  have hKc := (contMDiffOn_uncurry_exchangePerturbation hH hHs c v (z, x) ⟨hz, mem_univ _⟩)
    |>.contMDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
      ⟨hz, mem_univ _⟩)
  refine (hKc.add ((contMDiffAt_const (c := v.re)).mul hδs.contMDiffAt |>.add
    ((contMDiffAt_const (c := v.im)).mul hδt.contMDiffAt))).congr_of_eventuallyEq
      (.of_forall fun q ↦ ?_)
  simp [uncurry]

/-- **The core-perturbed members are `H_q(t) dt` far out on an input end.** Let `δ` vanish off a set
`U` on which the signed longitudinal coordinate of the input end `q` is at most `1`, and let
`0 ≤ c ≤ 1`. Beyond the height `2` of the end, `K_c + δ` is `H_q(t) dt` in its end coordinate. -/
theorem exchangePerturbation_add_perturbationOfComponents_eq_smul_endAngularForm (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {q : Puncture} (hq : q ≠ .inf) {U : Set (ℝ × ℝ)}
    (hcore : ∀ z ∈ U, (positiveEndCoord q z).1 ≤ 1) (hs : ∀ z ∉ U, δs z = 0)
    (ht : ∀ z ∉ U, δt z = 0) {w : ℂ} (hw : 2 ≤ q.endSign * (q.endCoord w).re) (x : M) :
    exchangePerturbation H c w x + perturbationOfComponents δs δt w x =
      H q (q.endCoord w).im x • q.endAngularForm w := by
  have hwU : Complex.equivRealProdCLM w ∉ U := fun hwU ↦ by
    have h := hcore _ hwU
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at h
    linarith
  rw [exchangePerturbation_eq_smul_endAngularForm hc₀ hc₁ hq hw,
    perturbationOfComponents_eq (L := 0) (congrFun (hs _ hwU) x) (congrFun (ht _ hwU) x), add_zero]

/-- **The core-perturbed members are `H_∞(t) dt` far out on the output end recentred at `c`.** Let
`δ` vanish off a subset `U` of the disc `|w| < 3`, and let `0 ≤ c ≤ 1`. Beyond the height `2` of the
output end, `K_c + δ` at `w + c` is `H_∞(t) dt` in the end coordinate of `∞` at `w`. -/
theorem exchangePerturbation_add_perturbationOfComponents_add_eq_smul_endAngularForm (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {U : Set (ℝ × ℝ)} (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ z ∉ U, δs z = 0) (ht : ∀ z ∉ U, δt z = 0) {w : ℂ}
    (hw : 2 ≤ -(Puncture.inf.endCoord w).re) (x : M) :
    exchangePerturbation H c (w + c) x + perturbationOfComponents δs δt (w + c) x =
      H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w := by
  -- The point `w + c` is off the disc `|w| < 3`, which contains `U`.
  have hwU : Complex.equivRealProdCLM (w + c) ∉ U := fun hwU ↦ by
    have h3 := hU3 _ hwU
    have h8 := eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf
      (z := Complex.equivRealProdCLM w) (by
        rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply, Puncture.endSign_inf]
        linarith)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h3 h8
    have hcn : ‖(c : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hc₀]
    linarith [norm_le_add_norm_add w (c : ℂ)]
  rw [exchangePerturbation_add_eq_smul_endAngularForm hc₀ hc₁ hw,
    perturbationOfComponents_eq (L := 0) (congrFun (hs _ hwU) x) (congrFun (ht _ hwU) x), add_zero]

end Cylindrical

end TauCeti.Floer

/-! ### The curvature -/

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {c : ℝ}

/-- **The curvature of a core-perturbed member of the input-exchange family.** Let `δ` be a
perturbation supported in a closed set `D`, contained in an open set `U` of the disc `|w| < 3` on
which the signed longitudinal coordinate of every end is at most `1`, and let `0 ≤ c ≤ 1`. Then
along every map `u` into a manifold, the integral of `|R_{K_c + δ}(u)|` is at most
`B₀ + B₁ + B_∞` plus the integral of `|R_δ(u)|`, where `|H_q| ≤ B_q`. -/
theorem lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {δs δt : ℝ × ℝ → M → ℝ}
    {D U : Set (ℝ × ℝ)} (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (∑ q, B q) + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  -- Every member vanishes on `U`, so the curvature of the sum splits.
  have hzero (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ U) :
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x v) = 0 := by
    funext x
    simp [exchangePerturbation_of_norm_le hc₀ hc₁ (hU3 z hz).le,
      pairOfPantsPerturbation_eq_zero_of_forall_le
        (fun q ↦ (fst_positiveEndCoord q z).symm.trans_le (hcore z hz q)) x]
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU
    (hzero 1) (hzero Complex.I) hs ht u,
    ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hB₀ q]
  exact add_le_add_left
    (lintegral_enorm_hamiltonianCurvature_exchangePerturbation_le ω hH hHs hB hc₀ hc₁ u) _

variable [FiniteDimensional ℝ E]
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- **The curvature allowance of the core-perturbed input-exchange family, uniformly.** Let
`δ_p` be a jointly `C¹` family of perturbations, for parameters `p` in a compact set `A`,
vanishing off a common compact set `D`, contained in an open set `U` of the disc `|w| < 3` on which
the signed longitudinal coordinate of every end is at most `1`. Then there is a constant `C ≥ 0`
such that, along every map sending `D` into the compact target window `Q`, the integrated
curvature of `K_c + δ_p` is at most `B₀ + B₁ + B_∞ + C` for every `p ∈ A` and every `c ∈ [0, 1]`,
where `|H_q| ≤ B_q`. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((J.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hU3 : ∀ z ∈ U, ‖Complex.equivRealProdCLM.symm z‖ < 3)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ c ∈ Icc (0 : ℝ) 1, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)‖ₑ ≤ ENNReal.ofReal ((∑ q, B q) + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA hD hQ hs ht
  refine ⟨C, hC, fun p hp c hc u hu ↦ ?_⟩
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun q _ ↦ (abs_nonneg _).trans (hB q 0 (u 0))) hC]
  exact (ω.lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le hH hHs hB hc.1 hc.2
    hD.isClosed hU hDU hcore hU3 (hs p hp) (ht p hp) u).trans
      (add_le_add le_rfl (hbound p hp u hu))

end TauCeti.SmoothTwoForm
