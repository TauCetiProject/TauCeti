/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Closed
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of PSS planes in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` be the perturbation `TauCeti.Floer.PSSPlane.perturbation` of a PSS plane `p` with end
sign `ε`, given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`, together with structures
`J(z, x)` tamed by `ω`, `C²` in the charts of `M` and independent of the radial coordinate far out
on the end. Smooth solutions `uₖ : ℂ → M` of `(du - X_K)^{0,1} = 0` whose capped end actions `aₖ`
satisfy `ε aₖ ≤ A` have a subsequence converging in `C¹` off a finite set `Z` of bubbling points
to a PSS plane `v` of finite energy, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost
there, with `∫_{ℂ \ Z} ρ(v) + ∑ m z ≤ A + B` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`…_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Regularity`).

This file proves that, when every frozen structure `J(z, ·)` is a smooth almost complex structure,
a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass `m z`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J(z, ·)` frozen at `z`: a finite tree of
`J(z, ·)`-holomorphic spheres of finite area, found by rescaling the solutions at `z` level by
level, with a mass gap. In the same namespace this is
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_pssPlanePerturbation`. The masses are
those of the energy theorem, so the energy lost at a bubbling point is the mass of the tree attached
there. This is the sphere-tree part of the compactness of the moduli spaces of PSS planes that
define the PSS maps; the bubble at each bubbling point alone is
`…_sphereIntegral_mem_Icc_subseq_off_finset_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Bubble`.

The trees at the finitely many bubbling points are built one point at a time, on a closed disc
about the point that meets `Z` only there, and found along a single subsequence
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`, in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`). Its hypotheses over compact windows of the
plane, uniform tameness and bounded Hamiltonian vector fields, hold on the closed manifold `M` (in
the same namespace,
`exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Closed`), and the energy densities of the
solutions are integrable over the whole plane by the energy bound `A + B` of a PSS plane with
bounded end action (in the same namespace,
`integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Basic`). This step holds for any finite set of
points carrying masses, as at the bubbling points of any limit of PSS planes, and is stated so
(`exists_strictMono_forall_mem_exists_isBubbleTree_pssPlanePerturbation`, in the same namespace):
the broken limit of PSS planes, with its chain of levels along the end, uses it for the bubbling
points of its limit plane (in the same namespace,
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pssPlanePerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.BrokenLimit`).

Trees at the bubbling points of the Floer cylinders breaking off the end are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates), the proof of Theorem 5.3.1 (the bubble tree) and Chapter 12 (the PSS
  isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-- **Bubble trees at prescribed bubbling points of PSS planes in a closed manifold.** Let `ω` be
a nondegenerate two-form on a closed manifold `M`, let `K` be the perturbation of a PSS plane `p`
with end sign `ε` given by a period-one `C³` Hamiltonian `H` with `|H| ≤ B`, and let `J(z, x)` be
structures on the tangent spaces of `M`, tamed by `ω` and `C²` read in the chart at every point of
`M`, with every frozen structure `J(z, ·)` a smooth almost complex structure. Let `e : M → F` be an
injective `C¹` map into a normed space, such as the Whitney embedding.

Let `uₖ` be smooth solutions of `(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops,
each capped by the disc of the plane that it bounds, have capped actions converging to `aₖ` with
`ε aₖ ≤ A`, and let a finite set `Z` of the plane carry masses `m z > 0`: for small `r > 0`, the
energies of `uₖ` over `B_r(z)` converge to `m z + ∫_{B_r(z) \ {z}} f` for a function `f`
integrable off `Z`, as at the bubbling points of Gromov–Floer compactness, where `f` is the energy
density of the limit. Then along one subsequence `φ` every `z ∈ Z` carries a bubble tree of mass
`m z` along `u ∘ φ`, for the smooth structure `J₀ = J(z, ·)` frozen at `z`, with a mass gap
`η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`).
-/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {a : ℕ → ℝ}
    {A : ℝ} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
        z).toLinearMap)
    (ha : ∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
        (𝓝 (a k)))
    (hA : ∀ k, p.endSign * a k ≤ A) {Z : Finset (ℝ × ℝ)} {m f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (↑Z)ᶜ)
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hHs₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  -- By the energy bound `A + B` of a PSS plane, the energy density of each solution is integrable
  -- over the plane.
  have hint (k : ℕ) := (hω.integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le p hH
    hHs₁ hB hJt ((hu k).of_le (by norm_cast)) (hfl k) (ha k) (hA k)).1.integrableOn (s := univ)
  -- Over every compact window of the plane, the structures are uniformly tame and the Hamiltonian
  -- vector fields bounded, since `M` is compact.
  have hcst (D : Set (ℝ × ℝ)) (hD : IsCompact D) :=
    exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le_pssPlanePerturbation hω p hH hHs₁ hD
      (fun α ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ D) subset_rfl))
      (fun z _ ↦ hJt z) he
  exact exists_strictMono_forall_mem_exists_isBubbleTree hω
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj isOpen_univ hJ
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pssPlanePerturbation p hH hHs 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pssPlanePerturbation p hH hHs Complex.I)
    (fun z _ ↦ hJt z)
    (fun D hD _ ↦ (hcst D hD).imp fun _ h ↦ ⟨h.1, h.2.elim fun _ hL ↦ hL.1⟩)
    (fun D hD _ ↦ (hcst D hD).elim fun _ h ↦ h.2.elim fun L hL ↦ ⟨L, hL.2⟩)
    (fun n ↦ (hu n).contMDiffOn) (fun n y _ ↦ hfl n y) hint (subset_univ _) (fun z _ ↦ hJ₀ z)
    (by rwa [← compl_eq_univ_sdiff]) hm hm₀

/-- **Gromov–Floer compactness of PSS planes in a closed manifold, with a bubble tree at every
bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K` be the
perturbation of a PSS plane `p` with end sign `ε` given by a period-one `C³` Hamiltonian `H` with
`|H| ≤ B`, and let `J(z, x)` be structures on the tangent spaces of `M`, tamed by `ω` and `C²` read
in the chart at every point of `M`, which far out on the end are structures `J_∞(t, x)` in the end
coordinates, `J(φ(s, t), x) = J_∞(t, x)` for `s ≥ T₀` where `φ` is the end lift of the positive
plane, and with every frozen structure `J(z, ·)` a smooth almost complex structure. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding. There is a
threshold `δ > 0` with the following property.

Let `uₖ` be smooth solutions of `(du - X_K)^{0,1} = 0` on the plane for `J(z, u)`, whose end loops
along the circles `‖w‖ = exp (2πR)`, each capped by the disc `uₖ ∘ endDisc R` of the plane that it
bounds, have capped actions converging to `aₖ` as `R → ∞`, with `ε aₖ ≤ A`. Then there are a
subsequence `φ`, a finite set `Z` of the plane, a map `v` and masses `m` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_K)^{0,1} = 0` off `Z` for `J(z, v)`, with integrable
  energy density;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{ℂ \ Z} ρ(v) + ∑ m z ≤ A + B`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∈ (↑Z : Set (ℝ × ℝ))ᶜ, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ (↑Z : Set (ℝ × ℝ))ᶜ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v) (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in (↑Z)ᶜ, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
            ∑ z ∈ Z, m z ≤ A + B ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z) :=
  -- The name of the compactness theorem with masses fills a whole line.
  have hacc :=
exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_pssPlanePerturbation
      hω p hH hHs hB hJ hJt hJe he he_inj; by
  obtain ⟨δ, hδ, hacc⟩ := hacc
  refine ⟨δ, hδ, fun u a A hu hfl ha hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm, hmA⟩ :=
    hacc hu hfl ha hA
  -- One further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pssPlanePerturbation
    hω p hH hHs hB hJ hJt hJ₀ he he_inj (u := u ∘ φ) (fun k ↦ hu (φ k)) (fun k ↦ hfl (φ k))
    (fun k ↦ ha (φ k)) (fun k ↦ hA (φ k)) hint_v hm fun z hz ↦ hδ.trans_le (hδm z hz)
  exact ⟨φ ∘ χ, Z, v, m, hφ.comp hχ,
    fun z hz ε hε ↦ hχ.tendsto_atTop.eventually (hconc z hz ε hε), hv,
    hconv.comp_tendsto hχ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hχ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hχ.tendsto_atTop, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, hmA, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
