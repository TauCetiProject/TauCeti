/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Core perturbations of pairs of pants with continuation necks

The pair-of-pants perturbation with continuation necks
`K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L` on `S = ℂ ∖ {0, 1}` interpolates,
on each end `q`, from the inner Hamiltonian `G_q` to the outer Hamiltonian `H_q` across a neck at
the signed longitudinal coordinate `L_q`. Like the pair-of-pants datum, it vanishes on the core of
`S`, where the signed longitudinal coordinate of every end is at most `1`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_zero_of_forall_le`). Making the moduli
spaces of this family regular perturbs it by Hamiltonian one-forms `δ = δ_s ds + δ_t dt` supported
in a compact set `Y` of the core. This file shows that such a perturbation keeps what the energy
estimates of the family use.

In the namespace `TauCeti.Floer`:

* **The ends.** Beyond the height `2 + ∑ q, |L_q|` on each end `q`, the perturbed datum `K_L + δ` is
  still `H_q(t) dt` (`pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm`), and it is
  `C^n` on `S × M` when the Hamiltonians and `δ` are
  (`contMDiffAt_pairOfPantsContinuationPerturbation_add`, and
  `contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_add` for its components).

In the namespace `TauCeti.SmoothTwoForm`:

* **The curvature.** The domain supports of `K_L` and `δ` are disjoint, so the curvature of the sum
  is the sum of the curvatures, with no Poisson-bracket term. With `|G_q|, |H_q| ≤ B_q` and
  `|H_q - G_q| ≤ D_q`, the integral of `|R_{K_L + δ}(u)|` along any map `u` is at most
  `∑ q, (B_q + D_q)` plus the integral of `|R_δ(u)|`, for all neck positions
  (`lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`).
  So if the integral of `|R_δ(u)|` is at most `C`, the integral of `R_{K_L + δ}(u)` over any set
  has absolute value at most `∑ q, (B_q + D_q) + C`
  (`abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`).
  For a jointly `C¹` family of perturbations `δ_p` supported in a common compact set, with `p` in a
  compact parameter set and `u` mapping that set into a compact window of the target, one such `C`
  serves every member of the family and every map
  (`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact`), so the bound is
  uniform over the family as well as over the neck positions
  (`IsNondegenerate.exists_forall_abs_setIntegral_hamiltonianCurvature_pantsContinuation_add_le`,
  on a compact manifold).
* **Integrability.** For a nondegenerate two-form on a finite-dimensional manifold and a `C¹`
  perturbation with compact support, the curvature of `K_L + δ` is integrable over `S` along every
  map continuous on `S`
  (`IsNondegenerate.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add`).

These are the inputs of the action bound and the energy cutoff of the perturbed family at cap
classes (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation.CompactCore`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, for
  localized Hamiltonian perturbations and their curvature.
-/

public section

open Function MeasureTheory Set
open scoped Manifold
open TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

variable {M : Type*} {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/-- **A core perturbation leaves the ends of the continuation family untouched.** If
`δ = δ_s ds + δ_t dt` vanishes off a set `Y` on which the signed longitudinal coordinate of the end
`q` is at most `1`, then beyond the height `2 + ∑ r, |L_r|` on the end `q`, past every neck, the
perturbed datum `K_L + δ` is still `H_q(t) dt`. -/
theorem pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm {δs δt : ℝ × ℝ → M → ℝ}
    {Y : Set (ℝ × ℝ)} {q : Puncture} (hcore : ∀ z ∈ Y, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0) {w : ℂ}
    (hw : 2 + ∑ r, |L r| ≤ q.endSign * (q.endCoord w).re) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x + perturbationOfComponents δs δt w x =
      H q (q.endCoord w).im x • q.endAngularForm w := by
  have hwY : Complex.equivRealProdCLM w ∉ Y := fun hwY ↦ by
    have := hcore _ hwY
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at this
    linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ abs_nonneg (L r)]
  rw [perturbationOfComponents_eq (L := 0) (congrFun (hs _ hwY) x) (congrFun (ht _ hwY) x),
    add_zero, pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_le hw]

/-- **A core-perturbed continuation datum is smooth.** For inner and outer Hamiltonians of period
one which are `C^n` on `ℝ × M` and a perturbation `δ = δ_s ds + δ_t dt` whose components are `C^n`
on `(ℝ × ℝ) × M`, the datum `K_L + δ`, as a one-form on `ℂ`, is `C^n` on `S × M`. -/
theorem contMDiffAt_pairOfPantsContinuationPerturbation_add {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [TopologicalSpace M]
    [ChartedSpace F M] {n : ℕ∞} (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (L : Puncture → ℝ)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt))
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ pairOfPantsContinuationPerturbation G H L p.1 p.2 +
        perturbationOfComponents δs δt p.1 p.2) ((w : ℂ), x) :=
  (contMDiffAt_pairOfPantsContinuationPerturbation_prod hG hH hGs hHs L w x).add
    (contMDiff_perturbationOfComponents hδs hδt).contMDiffAt

/-- In the real coordinates of `S`, the components of a core-perturbed continuation datum `K_L + δ`
are `C^n` jointly in the domain point and the target point, when the inner and outer Hamiltonians
and the components of `δ` are. -/
theorem contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
    [TopologicalSpace M] [ChartedSpace F M] {n : ℕ∞} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (L : Puncture → ℝ)
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry δt)) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (uncurry fun z x ↦ (pairOfPantsContinuationPerturbation G H L
        (Complex.equivRealProdCLM.symm z) x +
          perturbationOfComponents δs δt (Complex.equivRealProdCLM.symm z) x) v) (z, x) :=
  ((contMDiffAt_pairOfPantsContinuationPerturbation_add hG hH hGs hHs L hδs hδt
    ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x).comp (z, x)
      ((Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt).clm_apply contMDiffAt_const

/-- The components of the continuation datum vanish on a set `U` on which the signed
longitudinal coordinate of every end is at most `1`. -/
private theorem pairOfPantsContinuationPerturbation_components_eq_zero (L : Puncture → ℝ)
    {U : Set (ℝ × ℝ)} (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1) (v : ℂ)
    (z : ℝ × ℝ) (hz : z ∈ U) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v) =
      0 := by
  funext x
  simp [pairOfPantsContinuationPerturbation_eq_zero_of_forall_le
    (fun q ↦ (fst_positiveEndCoord q z).symm.trans_le (hcore z hz q)) x]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} [TopologicalSpace M] [ChartedSpace F M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {B D : Puncture → ℝ}
  {δs δt : ℝ × ℝ → M → ℝ} {Y U : Set (ℝ × ℝ)}

/-- **Adding a core perturbation adds its curvature allowance to that of the continuation
family.** Let the open set `U` lie in the core of `S`, where the signed longitudinal coordinate of
every end is at most `1`, and contain the closed support `Y` of both components of `δ`. With
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ D_q`, along every map `u` and for all neck positions, the
integral of `|R_{K_L + δ}(u)|` is at most `∑ q, (B_q + D_q)` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (hY : IsClosed Y)
    (hU : IsOpen U) (hYU : Y ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) z (u z)‖ₑ ≤
      ∑ q, (ENNReal.ofReal (B q) + ENNReal.ofReal (D q)) +
        ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hY hU hYU
    (pairOfPantsContinuationPerturbation_components_eq_zero L hcore 1)
    (pairOfPantsContinuationPerturbation_components_eq_zero L hcore Complex.I) hs ht u]
  exact add_le_add
    (ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_le hG hH hGs hHs
      hGB hHB hD L u) le_rfl

/-- **The integrated curvature of a core-perturbed continuation datum.** Under the hypotheses of
`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`, if
the integral of `|R_δ(u)|` is at most `C ≥ 0`, then the integral of `R_{K_L + δ}(u)` over any set
has absolute value at most `∑ q, (B_q + D_q) + C`, for all neck positions. -/
theorem abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hD : ∀ q t x, |H q t x - G q t x| ≤ D q) (L : Puncture → ℝ) (hY : IsClosed Y)
    (hU : IsOpen U) (hYU : Y ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0) (u : ℝ × ℝ → M) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ ≤ ENNReal.ofReal C) (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) z (u z)| ≤ ∑ q, (B q + D q) + C := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hGB q 0 (u 0))
  have hD₀ (q : Puncture) : 0 ≤ D q := (abs_nonneg _).trans (hD q 0 (u 0))
  have hsum : ∑ q, (ENNReal.ofReal (B q) + ENNReal.ofReal (D q)) + ENNReal.ofReal C =
      ENNReal.ofReal (∑ q, (B q + D q) + C) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun q _ ↦ add_nonneg (hB₀ q) (hD₀ q)) hC₀,
      ENNReal.ofReal_sum_of_nonneg fun q _ ↦ add_nonneg (hB₀ q) (hD₀ q)]
    exact congrArg (· + _) (Finset.sum_congr rfl fun q _ ↦ 
      (ENNReal.ofReal_add (hB₀ q) (hD₀ q)).symm)
  rw [← ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (Finset.sum_nonneg fun q _ ↦ add_nonneg (hB₀ q) (hD₀ q)) hC₀),
    ← Real.eNorm_eq_ofReal_abs, ← hsum]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    ((ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le hG hH hGs
      hHs hGB hHB hD L hY hU hYU hcore hs ht u).trans (add_le_add le_rfl hC)))

/-- **The integrated curvature of compact families of core-perturbed continuation data.** On a
compact manifold with a nondegenerate two-form, let `G_q` and `H_q` be period-one `C¹` Hamiltonians
and let `δ_p = δ_{p,s} ds + δ_{p,t} dt` be perturbations which are `C¹` jointly in `p` and the
points of the domain and the target. Let `A` be a compact set of parameters, and suppose that for
`p ∈ A` the perturbation `δ_p` vanishes off one compact set `Y` of the core. Then one constant
bounds the integrals over `S` of the curvature of `K_L + δ_p` along all maps, for all neck
positions `L` and all `p ∈ A`. As in
`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`, the
open set `U` lies in the core and contains `Y`. -/
theorem IsNondegenerate.exists_forall_abs_setIntegral_hamiltonianCurvature_pantsContinuation_add_le
    [FiniteDimensional ℝ E] [CompactSpace M] (hω : ω.IsNondegenerate) {E' F' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace F'] {I' : ModelWithCorners ℝ E' F'}
    [TopologicalSpace N] [ChartedSpace F' N] [IsManifold I' 1 N] {δs δt : N → ℝ × ℝ → M → ℝ}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hδs : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
    (hδt : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2)) {A : Set N} (hA : IsCompact A)
    (hY : IsCompact Y) (hU : IsOpen U) (hYU : Y ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ Y, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ Y, δt p z = 0) :
    ∃ C : ℝ, ∀ (L : Puncture → ℝ), ∀ p ∈ A, ∀ u : ℝ × ℝ → M,
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ (pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x +
          perturbationOfComponents (δs p) (δt p) (Complex.equivRealProdCLM.symm z) x) 1)
        (fun z x ↦ (pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x +
          perturbationOfComponents (δs p) (δt p) (Complex.equivRealProdCLM.symm z) x) Complex.I)
        z (u z)| ≤ C := by
  choose BG hBG using fun q ↦ (hG q).exists_bound_of_continuous_uncurry one_ne_zero
    (hGs q).continuous
  choose BH hBH using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero
    (hHs q).continuous
  obtain ⟨C, hC₀, hC⟩ := hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA
    hY isCompact_univ hs ht
  refine ⟨∑ q, (max (BG q) (BH q) + (BH q + BG q)) + C, fun L p hp u ↦ ?_⟩
  simpa using ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le
    hG hH hGs hHs (fun q t x ↦ (hBG q t x).trans (le_max_left _ _))
    (fun q t x ↦ (hBH q t x).trans (le_max_right _ _))
    (fun q t x ↦ (abs_sub _ _).trans (add_le_add (hBH q t x) (hBG q t x))) L hY.isClosed hU hYU
    hcore (hs p hp) (ht p hp) u hC₀ (hC p hp u fun _ _ ↦ mem_univ _) thricePuncturedSphereReal

/-- **The curvature of a core-perturbed continuation datum is integrable.** For a nondegenerate
two-form on a finite-dimensional manifold, the curvature of the pair-of-pants perturbation with
continuation necks plus a `C¹` perturbation supported in a compact set `Y` of the core is integrable
over `S` along every map continuous on `S`, for all neck positions. As in
`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add_le`, the
open set `U` lies in the core and contains `Y`. -/
theorem IsNondegenerate.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation_add
    [FiniteDimensional ℝ E] (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) (hY : IsCompact Y)
    (hU : IsOpen U) (hYU : Y ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ Y, δs z = 0) (ht : ∀ z ∉ Y, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x 1 +
            δs z x)
        (fun z x ↦
          pairOfPantsContinuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt z x) z (u z)) thricePuncturedSphereReal := by
  -- `Y` lies in `S`, and the continuation datum vanishes near `Y`, so the curvature splits.
  have hYS : Y ⊆ thricePuncturedSphereReal :=
    (hYU.trans (subset_preimage_truncation_of_isOpen hU hcore)).trans
      (preimage_truncation_subset_thricePuncturedSphereReal 1)
  simp only [ω.hamiltonianCurvature_add_of_eq_zero_on hY.isClosed hU hYU
    (pairOfPantsContinuationPerturbation_components_eq_zero L hcore 1)
    (pairOfPantsContinuationPerturbation_components_eq_zero L hcore Complex.I) hs ht]
  exact (ω.integrableOn_hamiltonianCurvature_pairOfPantsContinuationPerturbation hG hH hGs hHs L
    hu).add (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hY hs ht
      (hu.mono hYS)).integrableOn

end TauCeti.SmoothTwoForm
