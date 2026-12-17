/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore

/-!
# The energy of a pair of pants with core perturbations at its capped asymptotic orbits

Transversality for the pair-of-pants product perturbs the canonical datum
`K = TauCeti.Floer.pairOfPantsPerturbation H` on `S = ℂ ∖ {0, 1}` by Hamiltonian one-forms
`δ = δ_s ds + δ_t dt` supported in a compact set `D` of the core, on which `K` vanishes, and the
product counts the solutions of the perturbed equation. Its coefficients are supported by the
action bounds of these solutions, and the compactness of its moduli spaces below an action level
rests on their energy cutoff. This file writes the energy identity of the perturbed problem
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore`) through the asymptotic capped
actions of the asymptotic orbits (`TauCeti.Floer.asymptoticCappedAction`), as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` does for the unperturbed datum,
and deduces the action bound and the energy cutoff uniformly over a compact family of
perturbations.

Let `u` be a map of `S` into a finite-dimensional manifold `M` with a nondegenerate two-form `ω`,
such as a closed symplectic manifold, whose loops along the circles of the end `q` converge to
loops `x_q`. Let `D₀` and `D₁` be discs of the input loops of `u` at height `0` sharing their seam,
and cap the output by the disc `TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued from them along
`u`. Write `A_q` for the asymptotic capped action of `x_q`, capped by `D₀`, `D₁` or the glued disc
followed by `u` along the end `q`.

* **The energy identity.** If the energy density, for `K + δ`, and the area density of `u` are
  integrable over `S`, then
  `∫_S E = A_∞ - A_0 - A_1 + ∫_S R_{K + δ}(u)`
  (`integral_floerEnergyDensity_pairOfPantsPerturbation_add_eq_asymptoticCappedAction`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).
  The area is expressed through the caps by
  `TauCeti.Floer.setIntegral_sub_sum_eq_asymptoticCappedAction`, and the rest is the energy
  identity of the perturbed problem,
  `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation_add`.
* **Uniform bounds.** Let `δ_p` be a jointly `C¹` family of core perturbations supported in `D`,
  for parameters `p` in a compact set, and fix a compact target window `Q`. There is a constant
  `C ≥ 0` such that every solution `u` of the Floer equation for `K + δ_p`, for almost complex
  structures tamed by `ω`, which sends `D` into `Q`, satisfies, with `|H_q| ≤ B_q`,
  - the action bound `-(B₀ + B₁ + B_∞ + C) ≤ A_∞ - A_0 - A_1`
    (`exists_neg_sum_add_le_asymptoticCappedAction_of_pairOfPantsPerturbation_add`, in the
    namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): the action of the output, capped by the
    cap glued from the caps of the inputs along `u`, is at least the sum of the capped actions of
    the inputs minus `B₀ + B₁ + B_∞ + C`;
  - the energy cutoff `∫_Ω E ≤ A_∞ - A_0 - A_1 + B₀ + B₁ + B_∞ + C` for every `Ω ⊆ S`
    (`exists_setIntegral_le_asymptoticCappedAction_add_of_pairOfPantsPerturbation_add`, in the
    same namespace).

  The constant `C` bounds the curvature of the perturbations along maps sending `D` into `Q`, and
  depends on neither `p`, `u` nor the caps. These are the bounds behind the lower support bound of
  the coefficients of the perturbed product and the energy cutoff of its moduli spaces, uniform
  over the family.

The caps of the asymptotic orbits here are half-infinite: the cap classes of the orbits that they
determine are not constructed in this file.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Filter
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory Function Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ}

namespace IsNondegenerate

/-- **The energy identity on the pair of pants with a core perturbation, at the capped asymptotic
orbits.** Let `K` be the pair-of-pants perturbation of bounded period-one `C¹` Hamiltonians `H_q`
on a finite-dimensional manifold with a nondegenerate two-form, and let `δ = δ_s ds + δ_t dt` be a
jointly `C¹` perturbation supported in a compact set `D` of the core: `D` lies in an open set `U`
on which the signed longitudinal coordinate of every end is at most `1`. Let `u` be a map which is
`C¹` on `S`, whose loops `t ↦ u(φ_q(±R + i t))` along the circles of the end `q` converge
pointwise to loops `x_q` as `R → ∞`, and whose Floer energy density for `K + δ` and symplectic
area density are integrable over `S`. Let `D₀` and `D₁` be `C¹` maps of the plane which end at
`s = 1` at the loops of `u` along the input ends `0` and `1` at height `0` and share their seam.
Then the energy of `u` is the asymptotic capped action of the output `x_∞`, capped by the disc
glued from `D₀` and `D₁` along `u` followed by `u` along the output end, minus those of the inputs
`x₀`, `x₁`, capped by `D₀` and `D₁` followed by `u` along their ends, plus the integrated curvature
of `K + δ`. -/
theorem integral_floerEnergyDensity_pairOfPantsPerturbation_add_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
      (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
        δt z x) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
          δt z x) u z =
      asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
        asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) -
        asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) +
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs z x)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt z x) z (u z) := by
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  -- The end loops in the form taken by the energy identities for core perturbations.
  have hx' (q : Puncture) (t : ℝ) : Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)) := by
    simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using hx q t
  -- The energy is the area minus the Hamiltonian terms at the asymptotic orbits plus the
  -- curvature, and the area is that of the caps carried out along the ends.
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_add hH hHs hB hδs hδt hD hU hDU hcore
    hs ht hu hx' hE hA]
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag]
  rw [setIntegral_sub_sum_eq_asymptoticCappedAction (ω.isSmoothForm.of_le (by simp)) H hu hA' hD₀
    hD₁ h₀₁ h₁₀ h₀ h₁ x]

variable {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {J : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold J 1 N]

/-- **The energy cutoff at the capped asymptotic orbits for core perturbations, uniform over a
compact family.** Let `K` be the pair-of-pants perturbation of bounded period-one `C¹` Hamiltonians
`H_q`, `|H_q| ≤ B_q`, on a finite-dimensional manifold with a nondegenerate two-form, and let `δ_p`
be a jointly `C¹` family of perturbations supported in a common compact set `D` of the core, for
parameters `p` in a compact set `A`. Fix a compact target window `Q`. Then there is a constant
`C ≥ 0` with the following property. Let `p ∈ A`, and let `u` be `C¹` on `S`, with `u(D) ⊆ Q` and
integrable area density, solving `(du - X_{K + δ_p})^{0,1} = 0` on `S` for almost complex structures
tamed by the two-form, whose loops along the circles of the end `q` converge pointwise to loops
`x_q`. Let `D₀` and `D₁` be `C¹` maps of the plane which end at `s = 1` at the loops of `u` along
the input ends `0` and `1` at height `0` and share their seam. Then the energy of `u` over any
`Ω ⊆ S` is at most the asymptotic capped action of the output, capped by the disc glued from `D₀`
and `D₁` along `u`, minus those of the inputs, capped by `D₀` and `D₁`, plus `B₀ + B₁ + B_∞ + C`.
-/
theorem exists_setIntegral_le_asymptoticCappedAction_add_of_pairOfPantsPerturbation_add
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal → (∀ z ∈ D, u z ∈ Q) →
      ∀ x : Puncture → ℝ → M,
      (∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t))) →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal →
      ∀ Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)),
      (∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (Jz z)) →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jz z)
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 +
              δs p z x)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
              δt p z x) u z).toLinearMap) →
      ∀ D₀ D₁ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t))) →
      (∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) →
      ∀ Ω ⊆ thricePuncturedSphereReal, ∫ z in Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 + δs p z x)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
            δt p z x) u z ≤
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
            (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
          asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) -
          asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) +
          ((∑ q, B q) + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH hHs hB hδs hδt hA hD
      hQ hU hDU hcore hs ht
  refine ⟨C, hC, fun p hp u hu huQ x hx harea Jz hJ hfloer D₀ D₁ hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ Ω hΩ ↦ ?_⟩
  -- The end loops in the form taken by the energy identities for core perturbations.
  have hx' (q : Puncture) (t : ℝ) : Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)) := by
    simpa only [endChart_apply, Complex.equivRealProdCLM_symm_apply] using hx q t
  have h := (hbound p hp u hu huQ x hx' harea Jz hJ hfloer).2 Ω hΩ
  -- The area minus the Hamiltonian terms at the asymptotic orbits is that of the caps carried out
  -- along the ends.
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] at harea h
  rwa [setIntegral_sub_sum_eq_asymptoticCappedAction (ω.isSmoothForm.of_le (by simp)) H hu harea
    hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ x] at h

/-- **The action bound at the capped asymptotic orbits for core perturbations, uniform over a
compact family.** Under the hypotheses of
`IsNondegenerate.exists_setIntegral_le_asymptoticCappedAction_add_of_pairOfPantsPerturbation_add`
there is a constant `C ≥ 0` such that, for every `p ∈ A`, every solution `u` of the Floer equation
`(du - X_{K + δ_p})^{0,1} = 0` on `S` as there, and all caps `D₀`, `D₁` of its input loops at
height `0` sharing their seam, the asymptotic capped action of the output, capped by the disc
glued from `D₀` and `D₁` along `u`, minus those of the inputs is at least `-(B₀ + B₁ + B_∞ + C)`:
the capped action of the output is at least that of the inputs minus `B₀ + B₁ + B_∞ + C`. -/
theorem exists_neg_sum_add_le_asymptoticCappedAction_of_pairOfPantsPerturbation_add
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal → (∀ z ∈ D, u z ∈ Q) →
      ∀ x : Puncture → ℝ → M,
      (∀ q t, Tendsto (fun R : ℝ ↦ u (endChart q (q.endSign * R, t))) atTop (𝓝 (x q t))) →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal →
      ∀ Jz : ∀ z, AlmostComplexStructure (TangentSpace I (u z)),
      (∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (Jz z)) →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jz z)
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1 +
              δs p z x)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I +
              δt p z x) u z).toLinearMap) →
      ∀ D₀ D₁ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t))) →
      (∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) →
      -((∑ q, B q) + C) ≤
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
            (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
          asymptoticCappedAction ω.val (H Puncture.zero) u Puncture.zero D₀ (x Puncture.zero) -
          asymptoticCappedAction ω.val (H Puncture.one) u Puncture.one D₁ (x Puncture.one) := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_setIntegral_le_asymptoticCappedAction_add_of_pairOfPantsPerturbation_add hH hHs hB
      hδs hδt hA hD hQ hU hDU hcore hs ht
  refine ⟨C, hC, fun p hp u hu huQ x hx harea Jz hJ hfloer D₀ D₁ hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ ↦ ?_⟩
  -- The energy over the empty set vanishes.
  have h := hbound p hp u hu huQ x hx harea Jz hJ hfloer D₀ D₁ hD₀ hD₁ h₀₁ h₁₀ h₀ h₁ ∅
    (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at h
  linarith

end IsNondegenerate

end TauCeti.SmoothTwoForm
