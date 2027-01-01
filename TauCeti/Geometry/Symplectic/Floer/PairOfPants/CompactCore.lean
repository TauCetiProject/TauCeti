/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Truncation

/-!
# Curvature control for independent perturbations on the compact core

The canonical pair-of-pants datum is zero on its core and equals the prescribed Hamiltonians
on its cylindrical tails. Adding an independently chosen Hamiltonian one-form supported in the
interior of the core preserves those tails. Its curvature adds to the canonical curvature
without mixed Poisson-bracket terms, since the two one-forms have disjoint domain supports.

For a jointly `C¹` family of such core perturbations, the integrated curvature is bounded
uniformly on compact parameter and target windows. The bound is the existing sum of the three
end-Hamiltonian bounds plus one finite core allowance. It holds over the entire punctured
surface, independently of truncation, and along arbitrary maps whose core images lie in the
target window. This permits localized coefficient variations while retaining an energy
allowance uniform over a compact family.

The bound is stated for a finite-dimensional manifold target with a nondegenerate two-form, such
as a closed symplectic manifold, where the curvature of the core family is continuous because the
Hamiltonian vector fields of a jointly `C¹` family are jointly continuous. The statement for a
symplectic vector space target is its specialization to the constant form
`SymplecticForm.constSmooth`.

## Main results

* `Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`: a perturbation supported in the core
  leaves the datum `H_q(t) dt` beyond the height `2` on an end `q` whose longitudinal coordinate is
  at most `1` on the support.
* `Floer.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm`: adding `h ds`, for a
  function `h` that vanishes off a compact subset of `S × X`, to any datum that is `H_q(t) dt` far
  out on the ends leaves it so, beyond a height that does not depend on `h`.
* `Floer.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn`: the
  same for a smooth family of data `K_p` and the perturbations `χ(p) h ds`, for smooth `h` supported
  in a compact set, which also keep the family smooth.
* `Floer.exists_eq_pairOfPantsPerturbation_add`: the perturbed datum `K + δ` as a one-form on `ℂ`,
  equal to `H_q(t) dt` beyond the height `2` on such an end.
* `Floer.exists_forall_eq_pairOfPantsPerturbation_add`: the same for a family of core
  perturbations vanishing off a common set, beyond any height `T ≥ 2`.
* `Floer.exists_forall_eq_pairOfPantsPerturbation_add_of_forall_puncture`: the same for a
  parameter family vanishing off a common set for the parameters of a window, on all three ends.
* `Floer.contMDiffAt_pairOfPantsPerturbation_add`: the perturbed datum `K + δ` is `C^n` on `S × M`
  when the Hamiltonians and the perturbation are.
* `SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le`: for a
  single perturbation supported in the core, on any manifold target, the curvature allowance of
  the sum is at most `B₀ + B₁ + B_∞` plus the curvature allowance of the core perturbation.
* `SmoothTwoForm.IsNondegenerate.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add`:
  for a manifold target, the curvature of the sum is integrable over `S` along every map
  continuous on `S`.
* `exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le`, in the namespace
  `SmoothTwoForm.IsNondegenerate` for a manifold target and in `SymplecticForm` for a vector-space
  target: the uniform bound for a compact family of core perturbations.
* `exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le`, in the same two
  namespaces: the resulting uniform bound on the integral of the curvature.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  for localized Hamiltonian variations and curvature in the inhomogeneous equation.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8, for perturbation
  data fixed on cylindrical ends.
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped Manifold Distributions
open TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- **A core perturbation leaves the ends untouched.** If `δ = δ_s ds + δ_t dt` vanishes off a set
`D` on which the signed longitudinal coordinate of the end `q` is at most `1`, then beyond the
height `2` on the end `q` the perturbed datum `K + δ` is still `H_q(t) dt`. -/
theorem pairOfPantsPerturbation_add_eq_smul_endAngularForm {M : Type*}
    {H : Puncture → ℝ → M → ℝ} {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {q : Puncture}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {w : ℂ}
    (hw : 2 ≤ q.endSign * (q.endCoord w).re) (x : M) :
    pairOfPantsPerturbation H w x + perturbationOfComponents δs δt w x =
      H q (q.endCoord w).im x • q.endAngularForm w := by
  have hwD : Complex.equivRealProdCLM w ∉ D := fun hwD ↦ by
    have := hcore _ hwD
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at this
    linarith
  rw [perturbationOfComponents_eq (L := 0) (congrFun (hs _ hwD) x) (congrFun (ht _ hwD) x),
    add_zero, pairOfPantsPerturbation_eq_smul_endAngularForm hw]

/-- **Perturbing over a compact part of the pair of pants keeps the ends.** Let `K` be `H_q(t) dt`
beyond the height `T₀` on every end `q` of the pair of pants `S = ℂ ∖ {0, 1}`, and let `C` be a
compact subset of `S × X`. Then there is a height `T₁ ≥ T₀` such that for every function `h` which
vanishes off `C`, the perturbation `K + h ds` is `H_q(t) dt` beyond `T₁` on every end `q`. -/
theorem exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm {X : Type*}
    [TopologicalSpace X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {C : Set ((ℝ × ℝ) × X)} (hC : IsCompact C) (hCS : C ⊆ thricePuncturedSphereReal ×ˢ univ) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ h : (ℝ × ℝ) × X → ℝ, (∀ p ∉ C, h p = 0) →
      ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x =
          H q (q.endCoord w).im x • q.endAngularForm w := by
  obtain ⟨T, hT⟩ := exists_subset_preimage_truncation (hC.image continuous_fst)
    (by rintro _ ⟨p, hp, rfl⟩; exact (hCS hp).1)
  refine ⟨T₀ ⊔ (T + 1), le_sup_left, fun h hh q w x hw ↦ ?_⟩
  have h0 : h (Complex.equivRealProdCLM w, x) = 0 := hh _ fun hmem ↦ by
    have hle := (mem_truncation.1 (hT (mem_image_of_mem Prod.fst hmem))).2.2 q
    rw [ContinuousLinearEquiv.symm_apply_apply] at hle
    linarith [le_sup_right.trans hw]
  rw [hKH q w x (le_sup_left.trans hw), perturbationOfComponents_eq (L := 0) (by simpa using h0)
    (by simp), add_zero]

/-- **Compactly supported perturbations of a family of data keep its ends.** For `p ∈ O` let `K_p`
be a perturbation on the pair of pants which is `H_q(t) dt` beyond the height `T₀` on every end `q`,
smooth in all variables on `O × S × V`, let `C ⊆ S × V` be compact and let `χ` be a smooth function
on `O`. Then there is a height `T₁ ≥ T₀` such that for every smooth function `h` supported in `C`
the perturbations `K_p + χ(p) h ds` are again smooth on `O × S × V`, and `H_q(t) dt` beyond `T₁`. -/
theorem exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set P} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) {C : Compacts ((ℝ × ℝ) × V)}
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (K' : P → ℂ → V → ℂ →L[ℝ] ℝ),
      (∀ p w x, K' p w x =
        K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) →
      (∀ p ∈ O, ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' p w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x 1))
        ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x Complex.I))
        ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) := by
  -- The height depends only on `T₀` and `C`: it is the one for the perturbation `0`.
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm
    (X := V) (K := 0) (H := 0) (T₀ := T₀) (by simp) C.isCompact hCS
  refine ⟨T₁, hT, fun h K' hK' ↦ ⟨fun p hp q w x hw ↦ ?_, ?_, ?_⟩⟩
  · have h0 := hT₁ (fun y ↦ χ p * h y) (fun y hy ↦ by simp [h.zero_on_compl hy]) q w x hw
    simp only [Pi.zero_apply, zero_add, zero_smul] at h0
    rw [hK', h0, add_zero, hKH p hp q w x (hT.trans hw)]
  · refine (hKs.add ((hχ.comp contDiff_fst.fst.contDiffOn
      (fun r (hr : r ∈ (O ×ˢ thricePuncturedSphereReal) ×ˢ (univ : Set V)) ↦ hr.1.1)).mul
      (h.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn)).congr fun r _ ↦ ?_
    simp [uncurry, hK']
  · exact hKt.congr fun r _ ↦ by simp [uncurry, hK']

/-- **A core-perturbed datum as a one-form.** If `δ = δ_s ds + δ_t dt` vanishes off a set `D` on
which the signed longitudinal coordinate of the end `q` is at most `1`, then `K + δ` is a one-form
on `ℂ` whose `ds` and `dt` components are `K_s + δ_s` and `K_t + δ_t` in the real coordinates of
`S`, and which beyond the height `2` on the end `q` is `H_q(t) dt`. -/
theorem exists_eq_pairOfPantsPerturbation_add {M : Type*} {H : Puncture → ℝ → M → ℝ}
    {δs δt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {q : Puncture}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) :
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      ((fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x) ∧
      ((fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) ∧
      ∀ w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K w x = H q (q.endCoord w).im x • q.endAngularForm w :=
  ⟨fun w x ↦ pairOfPantsPerturbation H w x + perturbationOfComponents δs δt w x,
    by funext z x; simp, by funext z x; simp,
    fun _ x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm hcore hs ht hw x⟩

/-- **A family of core-perturbed data as one-forms.** If the core perturbations
`δᵢ = δ_{s,i} ds + δ_{t,i} dt` all vanish off the same set `D` on which the signed longitudinal
coordinate of the end `q` is at most `1`, then the data `K + δᵢ` are one-forms on `ℂ` whose `ds`
and `dt` components are `K_s + δ_{s,i}` and `K_t + δ_{t,i}` in the real coordinates of `S`, and
which beyond any height `T ≥ 2` on the end `q` are `H_q(t) dt`. -/
theorem exists_forall_eq_pairOfPantsPerturbation_add {ι M : Type*} {H : Puncture → ℝ → M → ℝ}
    {δs δt : ι → ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)} {q : Puncture} {T : ℝ} (hT : 2 ≤ T)
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ i, ∀ z ∉ D, δs i z = 0) (ht : ∀ i, ∀ z ∉ D, δt i z = 0) :
    ∃ K : ι → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ i, (fun z x ↦ K i (Complex.equivRealProdCLM.symm z) x 1) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs i z x) ∧
      (∀ i, (fun z x ↦ K i (Complex.equivRealProdCLM.symm z) x Complex.I) =
        fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt i z x) ∧
      ∀ i w x, T ≤ q.endSign * (q.endCoord w).re →
        K i w x = H q (q.endCoord w).im x • q.endAngularForm w := by
  choose K hK1 hKI hKH using fun i ↦ exists_eq_pairOfPantsPerturbation_add hcore (hs i) (ht i)
  exact ⟨K, hK1, hKI, fun i w x hw ↦ hKH i w x (hT.trans hw)⟩

/-- **A parameter family of core-perturbed data as one-forms, on every end.** If the core
perturbations `δ_p = δ_{s,p} ds + δ_{t,p} dt` with `p ∈ A` all vanish off the same set `D` on which
the signed longitudinal coordinate of every end is at most `1`, then the data `K + δ_p` are
one-forms on `ℂ`, for every parameter `p`, whose `ds` and `dt` components are `K_s + δ_{s,p}` and
`K_t + δ_{t,p}` in the real coordinates of `S`, and which for `p ∈ A` are `H_q(t) dt` beyond the
height `2` of every end `q`. -/
theorem exists_forall_eq_pairOfPantsPerturbation_add_of_forall_puncture {P M : Type*}
    {H : Puncture → ℝ → M → ℝ} {δs δt : P → ℝ × ℝ → M → ℝ} {A : Set P} {D : Set (ℝ × ℝ)}
    (hcore : ∀ z ∈ D, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ K : P → ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ p z x, K p (Complex.equivRealProdCLM.symm z) x 1 =
        pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x) ∧
      (∀ p z x, K p (Complex.equivRealProdCLM.symm z) x Complex.I =
        pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I + δt p z x) ∧
      ∀ p ∈ A, ∀ q w x, 2 ≤ q.endSign * (q.endCoord w).re →
        K p w x = H q (q.endCoord w).im x • q.endAngularForm w :=
  ⟨fun p w x ↦ pairOfPantsPerturbation H w x + perturbationOfComponents (δs p) (δt p) w x,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun p hp q _ x hw ↦ pairOfPantsPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z hz q) (hs p hp) (ht p hp) hw x⟩

/-- **A core-perturbed datum is smooth.** For Hamiltonians of period one which are `C^n` on
`ℝ × M` and a perturbation `δ = δ_s ds + δ_t dt` whose components are `C^n` on `(ℝ × ℝ) × M`, the
datum `K + δ`, as a one-form on `ℂ`, is `C^n` on `S × M`. -/
theorem contMDiffAt_pairOfPantsPerturbation_add {E G M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] {n : ℕ∞} {H : Puncture → ℝ → M → ℝ} (hH : ∀ q, Function.Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry (H q)))
    {δs δt : ℝ × ℝ → M → ℝ} (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (Function.uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (Function.uncurry δt))
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ pairOfPantsPerturbation H p.1 p.2 +
        perturbationOfComponents δs δt p.1 p.2) ((w : ℂ), x) :=
  (contMDiffAt_pairOfPantsPerturbation hH hHs w x).add
    (contMDiff_perturbationOfComponents hδs hδt).contMDiffAt

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ}

/-- Adding a perturbation supported in the core adds its curvature allowance to that of the
pair of pants. The open set `U` lies in the zero region of the canonical datum and contains the
closed support `D` of both components of the perturbation `δ`. Then along every map `u`, the
integral of `|R_(K + δ)(u)|` is at most `B₀ + B₁ + B_∞` plus the integral of `|R_δ(u)|`. -/
theorem lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le
    (ω : SmoothTwoForm I M) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : ℝ × ℝ → M → ℝ} {D U : Set (ℝ × ℝ)}
    (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) z (u z)‖ₑ ≤
      ENNReal.ofReal (∑ q, B q) + ∫⁻ z, ‖ω.hamiltonianCurvature δs δt z (u z)‖ₑ := by
  have hzero (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ U) :
      (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v) = 0 := by
    funext x
    simp [pairOfPantsPerturbation_eq_zero_of_forall_le
      (fun q ↦ (fst_positiveEndCoord q z).symm.trans_le (hcore z hz q)) x]
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  rw [ω.lintegral_enorm_hamiltonianCurvature_add_of_eq_zero_on hD hU hDU (hzero 1)
    (hzero Complex.I) hs ht u, ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hB₀ q]
  exact add_le_add_left
    (ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_le hH hHs hB u) _

variable [FiniteDimensional ℝ E]
  {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- The curvature of the pair-of-pants perturbation plus a `C¹` perturbation supported in a compact
set `D` of the core is integrable over `S` along every map continuous on `S`, for a
finite-dimensional manifold target with a nondegenerate two-form. As in
`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le`, the open set
`U` lies in the zero region of the canonical datum and contains `D`. -/
theorem IsNondegenerate.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) z (u z)) thricePuncturedSphereReal := by
  -- `D` lies in `S`, and the canonical datum vanishes near `D`, so the curvature splits.
  have hDS : D ⊆ thricePuncturedSphereReal :=
    (hDU.trans (subset_preimage_truncation_of_isOpen hU hcore)).trans
      (preimage_truncation_subset_thricePuncturedSphereReal 1)
  have hzero (v : ℂ) (z : ℝ × ℝ) (hz : z ∈ U) :
      (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x v) = 0 := by
    funext x
    simp [pairOfPantsPerturbation_eq_zero_of_forall_le
      (fun q ↦ (fst_positiveEndCoord q z).symm.trans_le (hcore z hz q)) x]
  simp only [ω.hamiltonianCurvature_add_of_eq_zero_on hD.isClosed hU hDU (hzero 1)
    (hzero Complex.I) hs ht]
  exact (integrableOn_hamiltonianCurvature_pairOfPantsPerturbation ω hH hHs hu).add
    (hω.integrable_hamiltonianCurvature_of_isCompact hδs hδt hD hs ht (hu.mono hDS)).integrableOn

/-- Independent `C¹` core variations preserve a uniform integrated curvature bound for the
pair of pants with a finite-dimensional manifold target carrying a nondegenerate two-form. The
open set `U` lies in the zero region of the canonical datum and contains the common compact
support `D` of both variation components. Only the images of `D`, not of the whole punctured
surface, must lie in the compact target window `Q`. -/
theorem IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le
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
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)‖ₑ ≤ ENNReal.ofReal ((∑ q, B q) + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact hδs hδt hA hD hQ hs ht
  refine ⟨C, hC, fun p hp u hu ↦ ?_⟩
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun q _ ↦ (abs_nonneg _).trans (hB q 0 (u 0))) hC]
  exact (ω.lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH hHs hB
    hD.isClosed hU hDU hcore (hs p hp) (ht p hp) u).trans (add_le_add le_rfl (hbound p hp u hu))

/-- **The integrated curvature of core perturbations is bounded, uniformly over a compact family.**
Under the hypotheses of
`IsNondegenerate.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le` there
is a constant `C ≥ 0` such that, for every `p ∈ A` and every map `u` which sends `D` into `Q`, the
integral over `S` of the curvature of the perturbed datum along `u` is at most `B₀ + B₁ + B_∞ + C`
in absolute value. -/
theorem IsNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le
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
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M, (∀ z ∈ D, u z ∈ Q) →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)| ≤ (∑ q, B q) + C := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH hHs hB hδs hδt
      hA hD hQ hU hDU hcore hs ht
  refine ⟨C, hC, fun p hp u hu ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun q _ ↦
    (abs_nonneg _).trans (hB q 0 (u 0))) hC), ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    ((setLIntegral_le_lintegral _ _).trans (hbound p hp u hu))

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Independent `C¹` core variations preserve a uniform integrated curvature bound for the
pair of pants. The open set `U` lies in the zero region of the canonical datum and contains the
common compact support `D` of both variation components. Only the images of `D`, not of the
whole punctured surface, must lie in the compact target window `Q`. -/
theorem exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {δs δt : P → ℝ × ℝ → V → ℝ}
    (hδs : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} {Q : Set V}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → V, (∀ z ∈ D, u z ∈ Q) →
      ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)‖ₑ ≤ ENNReal.ofReal ((∑ q, B q) + C) := by
  simpa only [hamiltonianCurvature_constSmooth] using (isNondegenerate_constSmooth ω)
    |>.exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hB
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hδs.contMDiff))
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hδt.contMDiff)) hA hD hQ hU hDU hcore hs ht

/-- **The integrated curvature of core perturbations is bounded, uniformly over a compact family,
for a symplectic vector space target.** Under the hypotheses of
`exists_lintegral_enorm_hamiltonianCurvature_pairOfPantsPerturbation_add_le` there is a constant
`C ≥ 0` such that, for every `p ∈ A` and every map `u` which sends `D` into `Q`, the integral over
`S` of the curvature of the perturbed datum along `u` is at most `B₀ + B₁ + B_∞ + C` in absolute
value. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {δs δt : P → ℝ × ℝ → V → ℝ}
    (hδs : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContDiff ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} {Q : Set V}
    (hA : IsCompact A) (hD : IsCompact D) (hQ : IsCompact Q) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → V, (∀ z ∈ D, u z ∈ Q) →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt p z x) z (u z)| ≤ (∑ q, B q) + C := by
  simpa only [hamiltonianCurvature_constSmooth] using (isNondegenerate_constSmooth ω)
    |>.exists_abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_add_le hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hB
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hδs.contMDiff))
      (contMDiff_prod_prod_modelWithCornersSelf_iff.2
        (contMDiff_prod_modelWithCornersSelf_iff.2 hδt.contMDiff)) hA hD hQ hU hDU hcore hs ht

end TauCeti.SymplecticForm
