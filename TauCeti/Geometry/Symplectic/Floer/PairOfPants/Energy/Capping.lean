/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Asymptotic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold

/-!
# The energy of the capping family at its capped asymptotic orbits

The unit of the pair-of-pants product is the count of negative PSS planes, and its unit property is
proved with the *capping families*: the negative plane with Hamiltonian `H_q` is plumbed into the
input end `q ≠ ∞` of the pair of pants `S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of
length `L`, giving the perturbation
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation`. Its solutions are cylinders
from the remaining input to the output. The family `L ↦ K_L` joins the product with the
unit, at the long-neck end, to cylinders counted like a continuation map. The support of the counts
of this family, and the compactness of its moduli spaces below an action level, rest on an action
bound and an energy cutoff uniform in `L`. This file writes the energy identity of `K_L` through the
asymptotic capped actions of the asymptotic orbits (`TauCeti.Floer.asymptoticCappedAction`), as
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` does for the pair-of-pants datum,
and deduces these bounds.

For `L > 2` the capped datum is cylindrical on all three ends of `S`
(`TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`): beyond the height `L` it
is `H_r(t) dt` on the ends `r ≠ q` and it vanishes on the capped end `q`, the image of the pole disc
of the plane. So it is the datum of the end Hamiltonians `update H q 0`, and the capped end
contributes no Hamiltonian term: no convergence of the loops of `u` along it is needed. Let `u` be
a map of `S` into a finite-dimensional manifold `M` with a nondegenerate two-form `ω`, such as a
closed symplectic manifold, whose loops along the circles of the ends `r ≠ q` converge to loops
`x_r`. Let `D₀` and `D₁` be discs of the input loops of `u` at height `0` sharing their seam, and
cap the output by the disc `TauCeti.Floer.pairOfPantsGluedDisc D₀ D₁ u` glued from them along `u`.
Write `A_r` for the asymptotic capped action of `x_r` for the Hamiltonian `update H q 0 r`, capped
by `D₀`, `D₁` or the glued disc followed by `u` along the end `r`. The term `A_q` of the capped end
is the area of `D_q` plus that of `u` beyond the height `0` of the end `q`: the area of the sphere
glued from `D_q` and the disc that `u` bounds near the capped puncture, when `u` extends across
it.

* **The energy identity.** For `L > 4`, if the energy density and the area density of `u` are
  integrable over `S`, then `∫_S E = A_0 + A_1 - A_∞ - ∫_S R_{K_L}(u)`
  (`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_asymptoticCappedAction`, in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`).
* **The action bound.** For a solution `u` of the Floer equation for `K_L` with almost complex
  structures tamed by `ω`, and `|H_r| ≤ B_r`,
  `-(B_q + B₀ + B₁ + B_∞) ≤ A_0 + A_1 - A_∞`
  (`neg_add_sum_le_asymptoticCappedAction_of_isComplexLinearMap_plumbedPerturbation_single_inf`,
  in the same namespace).
* **The energy cutoff.** For such a solution the energy over every `Ω ⊆ S` is at most
  `A_0 + A_1 - A_∞ + B_q + B₀ + B₁ + B_∞`
  (`setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_asymptoticCappedAction_add`,
  in the same namespace).

The constant `B_q + B₀ + B₁ + B_∞` bounds the integrated curvature of `K_L` along every map over
every region
(`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le`,
from the bound `TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`
for plumbed data), so both bounds hold for every neck length `L > 4` with the same constant. Along
a map continuous on `S` the curvature is integrable over `S`
(`TauCeti.SmoothTwoForm.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf`). For
almost complex structures tamed by `ω` on a compact manifold, the energy density of a `C¹` Floer
solution of `K_L` whose symplectic area density is integrable over `S` and whose loops along the
three ends converge is integrable over `S`
(`integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).

The caps of the asymptotic orbits here are half-infinite: the cap classes of the orbits that they
determine are not constructed in this file.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Filter
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm

open Floer MeasureTheory Function Real
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {q : Puncture} {L : ℝ}

/-- **The curvature of the capping family is integrable.** Plumb the negative plane with
Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with period-one `C¹` Hamiltonians
`H` on a manifold with a two-form `ω`, along a neck of length `L > 4`. Along every map continuous on
`S = ℂ ∖ {0, 1}`, the curvature of the capped datum is integrable over `S`: it is integrable over
the plumbed four-punctured sphere `ℂ ∖ {0, 1, ψ(1)}`, which is `S` up to the point `ψ(1)`. -/
theorem integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf (ω : SmoothTwoForm I M)
    (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    {u : ℝ × ℝ → M} (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)) thricePuncturedSphereReal := by
  have h := ω.integrableOn_hamiltonianCurvature_plumbedPerturbation hq
    ((hH q).piSingle_apply inf) hH ((hHs q).uncurry_piSingle_apply inf) hHs (by simp) hL
    (hu.mono fun z hz ↦ hz.1)
  -- The point `ψ(1)` is null in the plane.
  have hψ : volume {Complex.equivRealProdCLM (q.plumbingMap L 1)} = 0 := by
    rw [Measure.volume_eq_prod]
    exact (Set.finite_singleton _).measure_zero _
  refine h.congr_set_ae (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hψ] with z hzψ
  refine ⟨fun hz ↦ ⟨hz, fun hzeq ↦ hzψ ?_⟩, fun hz ↦ hz.1⟩
  rw [mem_singleton_iff, ← hzeq, ContinuousLinearEquiv.apply_symm_apply]

/-- **The integrated curvature of the capping family over any region.** Plumb the negative plane
with Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with period-one `C¹`
Hamiltonians `H` on a manifold with a two-form `ω`, along a neck of length `L > 4`. If
`|H_r| ≤ B_r`, then for every map `u` into the manifold and every set `s` of the plane the integral
of the curvature of the capped datum along `u` over `s` is at most `B_q + B₀ + B₁ + B_∞` in absolute
value, which does not depend on `L`. -/
theorem abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) (u : ℝ × ℝ → M) (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ B q + ∑ r, B r := by
  have hBa (r : Puncture) (t : ℝ) (x : M) :
      |(Pi.single inf (H q) : Puncture → ℝ → M → ℝ) r t x| ≤
        (Pi.single inf (B q) : Puncture → ℝ) r := by
    rcases eq_or_ne r inf with rfl | hr
    · simpa using hB q t x
    · simp [Pi.single_eq_of_ne hr]
  have h := ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le hq
    ((hH q).piSingle_apply inf) hH ((hHs q).uncurry_piSingle_apply inf) hHs (by simp) hL hBa hB u s
  rwa [Finset.sum_pi_single'] at h

namespace IsNondegenerate

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- Along the ends of `S`, the Hamiltonian terms `∫₀¹ (update H q 0)_r(t, u(φ_r(±R + i t))) dt` of
the capped datum converge to those at the loops `x_r`: on the capped end `q` they vanish, and on
the other ends the loops converge. -/
private theorem tendsto_intervalIntegral_update_zero
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ r, r ≠ q → ∀ t,
      Tendsto (fun R : ℝ ↦ u (endChart r (r.endSign * R, t))) atTop (𝓝 (x r t)))
    (r : Puncture) :
    Tendsto (fun σ ↦ ∫ t in (0 : ℝ)..1, update H q 0 r t (u (endChart r (r.endSign * σ, t))))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, update H q 0 r t (x r t))) := by
  rcases eq_or_ne r q with rfl | hr
  · simp only [update_self, Pi.zero_apply, intervalIntegral.integral_zero]
    exact tendsto_const_nhds
  · simp only [update_of_ne hr]
    exact tendsto_intervalIntegral_endChart (hHs r).continuous (hB r) hu (hx r hr)

variable [FiniteDimensional ℝ E]

/-- **The energy identity of the capping family at its capped asymptotic orbits.** Plumb the
negative plane with Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with bounded
period-one `C¹` Hamiltonians `H`, on a finite-dimensional manifold with a nondegenerate two-form,
along a neck of length `L > 4`. Let `u` be a map which is `C¹` on `S`, whose loops
`t ↦ u(φ_r(±R + i t))` along the circles of the ends `r ≠ q` converge pointwise to loops `x_r` as
`R → ∞`, and whose Floer energy density for the capped datum and symplectic area density are
integrable over `S`. Let `D₀` and `D₁` be `C¹` maps of the plane which end at `s = 1` at the loops
of `u` along the input ends `0` and `1` at height `0` and share their seam. Then the energy of `u`
is the asymptotic capped actions of the inputs, for the end Hamiltonians `update H q 0`, capped by
`D₀` and `D₁` followed by `u` along their ends, minus that of the output `x_∞`, capped by the disc
glued from `D₀` and `D₁` along `u` followed by `u` along the output end, minus the integrated
curvature. The Hamiltonian of the capped end is `0`, so its loop `x_q` does not enter. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ r, r ≠ q → ∀ t,
      Tendsto (fun R : ℝ ↦ u (endChart r (r.endSign * R, t))) atTop (𝓝 (x r t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      asymptoticCappedAction ω.val (update H q 0 Puncture.zero) u Puncture.zero D₀
          (x Puncture.zero) +
        asymptoticCappedAction ω.val (update H q 0 Puncture.one) u Puncture.one D₁
          (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- The capped datum is `C¹` on `S × M` and equal to `(update H q 0)_r(t) dt` beyond the height
  -- `L` of each end, and the output Hamiltonian is `H_∞`.
  have h := hω.integral_floerEnergyDensity_eq_asymptoticCappedAction_of_eq_smul_endAngularForm
    (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
    (tendsto_intervalIntegral_update_zero hHs hB hu.continuousOn hx) hE hA
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
  rwa [update_of_ne hq.symm] at h

/-- **The action bound of the capping family at its capped asymptotic orbits.** Under the
hypotheses of
`integral_floerEnergyDensity_plumbedPerturbation_single_inf_eq_asymptoticCappedAction`,
without integrability of the energy density, let `u` solve the Floer equation
`(du - X_{K_L})^{0,1} = 0` on `S` for almost complex structures `J z` on the tangent spaces
`T_{u(z)} M` tamed by the two-form. Since the energy is nonnegative and the integrated curvature is
at most `B_q + B₀ + B₁ + B_∞` in absolute value, the asymptotic capped actions of the inputs, for
the end Hamiltonians `update H q 0`, minus that of the output, capped by the disc glued from the
input caps along `u`, is at least `-(B_q + B₀ + B₁ + B_∞)`, whatever the neck length `L > 4`. -/
theorem neg_add_sum_le_asymptoticCappedAction_of_isComplexLinearMap_plumbedPerturbation_single_inf
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ r, r ≠ q → ∀ t,
      Tendsto (fun R : ℝ ↦ u (endChart r (r.endSign * R, t))) atTop (𝓝 (x r t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    -(B q + ∑ r, B r) ≤
      asymptoticCappedAction ω.val (update H q 0 Puncture.zero) u Puncture.zero D₀
          (x Puncture.zero) +
        asymptoticCappedAction ω.val (update H q 0 Puncture.one) u Puncture.one D₁
          (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) := by
  have h := hω.neg_le_asymptoticCappedAction_of_isComplexLinearMap_of_eq_smul_endAngularForm
    (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
    (tendsto_intervalIntegral_update_zero hHs hB hu.continuousOn hx) hA
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs
      hB hL u _)).1 hJ hfloer
  rwa [update_of_ne hq.symm] at h

/-- **The energy cutoff of the capping family at its capped asymptotic orbits.** Under the
hypotheses of
`neg_add_sum_le_asymptoticCappedAction_of_isComplexLinearMap_plumbedPerturbation_single_inf`,
the energy of the Floer solution `u` over every region `Ω ⊆ S` is at most the asymptotic capped
actions of the inputs, for the end Hamiltonians `update H q 0`, minus that of the output, capped by
the disc glued from the input caps along `u`, plus `B_q + B₀ + B₁ + B_∞`, whatever the neck length
`L > 4`. So an upper bound on the capped actions bounds the energy uniformly over the family. -/
theorem
    setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {D₀ D₁ : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (endChart Puncture.zero (0, t)))
    (h₁ : ∀ t, D₁ (1, t) = u (endChart Puncture.one (0, t))) {x : Puncture → ℝ → M}
    (hx : ∀ r, r ≠ q → ∀ t,
      Tendsto (fun R : ℝ ↦ u (endChart r (r.endSign * R, t))) atTop (𝓝 (x r t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      asymptoticCappedAction ω.val (update H q 0 Puncture.zero) u Puncture.zero D₀
          (x Puncture.zero) +
        asymptoticCappedAction ω.val (update H q 0 Puncture.one) u Puncture.one D₁
          (x Puncture.one) -
        asymptoticCappedAction ω.val (H Puncture.inf) u Puncture.inf
          (pairOfPantsGluedDisc D₀ D₁ u) (x Puncture.inf) + (B q + ∑ r, B r) := by
  have h :=
    hω.setIntegral_floerEnergyDensity_le_asymptoticCappedAction_add_of_eq_smul_endAngularForm
      (H := update H q 0) (T₀ := L)
      (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
      (fun r w x hw ↦ plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
      (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) hu hD₀ hD₁ h₀₁ h₁₀ h₀ h₁
      (tendsto_intervalIntegral_update_zero hHs hB hu.continuousOn hx) hA
      (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
        hu.continuousOn)
      (abs_le.1 (ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_single_inf_le hq hH hHs
        hB hL u _)).1 hJ hfloer hΩ
  rwa [update_of_ne hq.symm] at h

/-- **The energy density of the capping family is integrable.** Plumb the negative plane with
Hamiltonian `H_q` into the input end `q ≠ ∞` of the pair of pants with period-one `C¹` Hamiltonians
`H`, on a compact manifold with a nondegenerate two-form `ω`, along a neck of length `L > 4`. Let
`u` be a `C¹` solution of the Floer equation `(du - X_{K_L})^{0,1} = 0` on `S`, for almost complex
structures tamed by `ω`, whose symplectic area density is integrable over `S` and whose loops along
the three ends converge. Then its energy density is integrable over `S`
(`integrableOn_floerEnergyDensity_of_isComplexLinearMap`): the capped datum is `C¹` on `S × M` and
`(update H q 0)_r(t) dt` beyond the height `L` of each end `r`. -/
theorem integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto
    [CompactSpace M] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
  hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦
      plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) hu
    (by simp_rw [eval₂_mfderiv_stdComplexLine ω]; exact hA)
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    (tendsto_intervalIntegral_endChart_puncture_rec hu.continuousOn
      (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
        (fun r ↦ (hHs r).continuous) q) hγ₀ hγ₁ hγ) hJ hfloer

end IsNondegenerate

end TauCeti.SmoothTwoForm
