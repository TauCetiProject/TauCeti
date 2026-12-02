/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Global
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The limit of the capped comparison family in a closed manifold is a Floer solution

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`. In a
closed manifold `M`, a sequence of solutions `uₖ` for parameters `Rₖ` in a compact window
`C ⊆ [0, ∞)`, of bounded symplectic area, has a subsequence whose parameters converge to some
`R₀ ∈ C` and which converges on the whole plane chart `ℝ × ℝ ≅ ℂ` off a finite set `Z` of bubbling
points, with energy densities eventually bounded near every point off `Z` (in the namespace
`TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Global`). This file proves that
for smooth solutions the limit `v` is itself a member of the family off `Z`, for the limit
parameter: `v` is `C¹` off `Z`, it solves `(dv - X_{K_{R₀}})^{0,1} = 0` there for `J_{R₀}`, and
the solutions converge to it in `C¹`, in the sense that the derivatives of the coordinate
expressions in every chart of `M` converge locally uniformly. In the same namespace, this is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ`. The poles
`0` and `1` are treated like any other point of the plane chart.

Each `uₖ` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of the complement of `Z`
(`IsCompact.exists_forall_le_of_eventually_nhds`). The data of the family are `C²` in the charts
of `M` jointly in the parameter, the point of the plane chart and the chart coordinate: the
structures `J_R` because they are `C²` jointly in `(R, z, x)`
(`TauCeti.SmoothTwoForm.Compatible.contMDiff_cappedComparisonAlmostComplex`), and the Hamiltonian
vector fields of the components of `K_R` because these are `C³` jointly in `(R, z, x)`
(`TauCeti.Floer.contMDiff_cappedComparisonPerturbation`). So the elliptic `C¹` convergence theorem
over converging parameters applies near every point off `Z`, in its form for smooth solutions with
eventually bounded energy densities, which also supplies the uniform bounds (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`), and the limit
solves the equation of the limit data `K_{R₀}`, `J_{R₀}`. Since the convergence off `Z` was obtained
on the whole plane chart at once, no new bubbling point appears in this step.

No energy is lost off the bubbling points. By the energy identity of the family, each `uₖ` has
Floer energy at most `A + 2 (B₀ + B₁ + B_∞)` over the plane chart (in the namespace
`TauCeti.SmoothTwoForm`,
`IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`).
Since the energy densities converge locally uniformly off `Z` and energy at least `δ` concentrates
at each point of `Z`, a further subsequence assigns to every point `z ∈ Z` a mass `m z ≥ δ`, the
limit of the energies over small discs about `z` minus the energy of `v` over the punctured disc,
and the energy of `v` off `Z` plus the masses is at most the same bound (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`). So the
limit is a member of the family for `R₀` of finite energy on the plane chart punctured at `Z`, the
finite-energy hypothesis under which its punctures and its ends are analysed. In the namespace
`TauCeti.SmoothTwoForm.Compatible`, this is
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`.

The pole `∞` is not a point of the plane chart, and its treatment needs the removal of the
singularity of `uₖ` at `∞` for manifold targets. The long-neck end `R → ∞` is not treated here
either. The bubbles at the points of `Z` are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Bubble`.

## Main results

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ`
  (`TauCeti.SmoothTwoForm.Compatible`): solutions of the capped comparison family in a closed
  manifold converge in `C¹` off finitely many bubbling points of the plane chart to a solution for
  the limit parameter.
* `exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`
  (`TauCeti.SmoothTwoForm.Compatible`): along a further subsequence the limit has finite energy,
  and its energy together with the masses at the bubbling points is at most the energy bound of
  the solutions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- **The structures of the capped comparison family are `C²` in every chart.** For end structures
`J q t` of period one in `t` and jointly `C²` on `ℝ × M`, the structures `J_R(z, ·)` of the family,
read in the real coordinates `(R, z) ∈ ℝ × (ℝ × ℝ)` and in the chart of `M` at `α`, are `C²` on the
whole parameter space times the chart target. -/
theorem contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) (α : M) :
    ContDiffOn ℝ 2 (almostComplexInChartAt I α fun q : ℝ × (ℝ × ℝ) ↦
      (h₀.cappedComparisonAlmostComplex J hJ q.1
        (equivRealProdCLM.symm q.2)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
    (J := fun q : ℝ × (ℝ × ℝ) ↦
      h₀.cappedComparisonAlmostComplex J hJ q.1 (equivRealProdCLM.symm q.2))
    (fun _ _ _ ↦ (h₀.contMDiff_cappedComparisonAlmostComplex J hJ hJp hJs
      (contDiff_fst.contMDiff.comp contMDiff_fst)
      ((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst)
      contMDiff_snd).contMDiffAt) α

/-- **Solutions of the capped comparison family in a closed manifold converge in `C¹` off finitely
many bubbling points of the plane chart, to a solution for the limit parameter.** Let `σ` be a
two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let the
end structures `J q t` be tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and let
`H_q` be period-one `C³` Hamiltonians with `|H_q| ≤ B_q`. Take the data `K_R` and the structures
`J_R` of the capped comparison family. Let `e : M → F` be an injective `C¹` map into a normed
space, such as the Whitney embedding, fix a compact window `C ⊆ [0, ∞)` of parameters, and let the
structures `J_R`, `R ∈ C`, be uniformly tame with respect to `e`, `c ‖d e v‖² ≤ σ(v, J_R v)` with
`c > 0`. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the
plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable energy
density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then there are a subsequence `φ`,
a limit `R₀ ∈ C` of the parameters `R_{φ n}`, a finite set `Z` with
`#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v` such that, along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* the energy densities are uniformly bounded on every compact set disjoint from `Z`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points off `Z` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `(dv - X_{K_{R₀}})^{0,1} = 0` off `Z` for `J_{R₀}(z, v)`.

The poles `0` and `1` are treated like any other point; the pole `∞` is not a point of the plane
chart. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ D, IsCompact D → D ⊆ (↑Z)ᶜ → ∃ A', ∀ n, ∀ y ∈ D, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap := by
  have hω := h₀.isNondegenerate
  -- The structures of the family are `C²` jointly in `(R, z, x)`, so `C²` in every chart of `M`.
  have hJ' := contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp hJs
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ h₀ J hJ hJp hJs
      hH hHs hB he he_inj hC hC₀ hc hJc
  refine ⟨δ, hδ, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hRC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hint hcurv harea
  -- Off the bubbling points, the limit is a `C¹` solution for the limit parameter, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      Z.finite_toSet.isClosed.isOpen_compl isCompact_univ isOpen_univ (subset_univ _)
      (fun α _ ↦ hJ' α) (hX 1) (hX Complex.I) he.continuous.continuousOn he_inj.injOn
      (fun R _ z _ y ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ y)
      (p := fun n ↦ R (φ n)) (fun n ↦ hRC (φ n)) hR₀ hRφ (fun n ↦ (hu (φ n)).contMDiffOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- **No energy is lost off the bubbling points in the capped comparison family.** Under the
hypotheses of `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ`
there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the plane
chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation
`(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable energy
density and curvature term, and symplectic area `∫ uₖ^* σ ≤ A`. Then there are a subsequence `φ`,
a limit `R₀ ∈ C` of the parameters `R_{φ n}`, a finite set `Z`, a map `v` and masses `m` such that,
along `φ`,

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e` and pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{R₀}})^{0,1} = 0` off `Z` for `J_{R₀}(z, v)`;
* the energy density of `v` is integrable off `Z`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for every small `ε > 0` the energy of `u_{φ n}`
  over the disc `B_ε(z)` converges to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` off `Z` and the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`, the bound
  on the energies of the `uₖ` given by the energy identity of the family.

In particular the limit `v` is a member of the family for `R₀` of finite energy, at most
`A + 2 (B₀ + B₁ + B_∞) - #Z * δ`, on the plane chart punctured at the bubbling points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ w x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R w x v)) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable (σ.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k))) →
      (∀ k, Integrable fun z ↦ σ.hamiltonianCurvature
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        z (u k z)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in (↑Z)ᶜ, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q := by
  have hω := h₀.isNondegenerate
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ h₀ J hJ
      hJp hJs hH hHs hB he he_inj hC hC₀ hc hJc
  refine ⟨δ, hδ, fun R u A hRC hu hfl hint hcurv harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hRC hu hfl hint hcurv harea
  -- By the energy identity of the family, each solution has energy at most
  -- `A + 2 (B₀ + B₁ + B_∞)` over the plane chart.
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num))
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl k)
    (hint k) (hcurv k) (harea k) univ
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  have hS : (↑Z : Set (ℝ × ℝ))ᶜ = univ \ ↑Z := compl_eq_univ_sdiff _
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      isCompact_univ (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
      he.continuous.continuousOn he_inj.injOn isOpen_univ (subset_univ _) hRφ
      (fun _ _ ↦ univ_mem)
      (fun _ _ _ y ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ y)
      (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) (fun n ↦ (hint (φ n)).integrableOn)
      (fun n ↦ hE (φ n)) (by simpa only [inter_univ] using hconc) (hS ▸ hv) (mapsTo_univ _ _)
      (hS ▸ hconv) fun α _ ↦ hS ▸ hdconv α
  rw [← hS] at hint_v hmE
  simp only [inter_univ] at hconcψ
  exact ⟨φ ∘ ψ, hφ.comp hψ, R₀, hR₀, hRφ.comp hψ.tendsto_atTop, Z, v, m, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.Compatible
