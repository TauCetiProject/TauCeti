/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity.Tree
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Regularity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes. The result is a sphere
with three poles `0`, `1` and `∞`, carrying the one-parameter family of Hamiltonian data
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and of almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`, for `R ≥ 0`. In a
closed manifold `M`, smooth solutions `uₖ` for parameters `Rₖ` in a compact window `C ⊆ [0, ∞)`, of
bounded symplectic area, have a subsequence whose parameters converge to some `R₀ ∈ C`, converging
in `C¹` on the plane chart `ℝ × ℝ ≅ ℂ` off a finite set `Z` of bubbling points to a solution `v`
for the limit parameter, and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there (in the
namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`).
The pole `∞` is treated in the chart `y ↦ y⁻¹`, where the data are standard: there the solutions
are holomorphic for the base structure `J₀`, and their expressions `wₖ(y) = uₖ(y⁻¹)` converge off
finitely many bubbling points with masses (in the namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_cappedComparison_update_inv`).

This file attaches a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) to every bubbling point of
the three-pole sphere, along one further subsequence: a finite tree of pseudoholomorphic spheres of
finite area, found by rescaling the solutions at the point level by level, with a mass gap, whose
mass is the energy lost there. The nonconstant spheres of these trees are the quantum corrections
that the comparison with the quantum product has to keep.

* **On the plane chart**
  (`exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_univ`, in the namespace
  `TauCeti.SmoothTwoForm.Compatible`). The tree at `z ∈ Z` is a tree of spheres holomorphic for the
  structure `J_{R₀}(z, ·)` frozen at the limit parameter and the bubbling point. The poles `0` and
  `1` are ordinary points of the plane chart. The parameters `R_{φ n}` vary along the sequence, so
  the trees come from the bubble trees of a family of data with converging parameters
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree_parametric`),
  applied on the window `[R₀ - 1, R₀ + 1] × (ℝ × ℝ)`. The data are defined on the whole space of
  pairs `(R, z)`, uniformly tame over its compact subsets (in the namespace
  `TauCeti.SmoothTwoForm.Compatible`,
  `exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact`), with bounded
  Hamiltonian vector fields there (in the same namespace,
  `exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le`).
* **At the pole `∞`**
  (`exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_update_inv`, in the same
  namespace). The trees at the bubbling points of the chart at `∞`, including `∞` itself, are trees
  of `J₀`-holomorphic spheres, from the bubble trees near the point at infinity of maps that are
  `J₀`-holomorphic near `∞`
  (`IsNondegenerate.exists_pos_forall_exists_isBubbleTree_off_finset_update_inv`, in the namespace
  `TauCeti.SmoothTwoForm`).

* **On the whole sphere**
  (`exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_sphere`, in the same
  namespace). The two charts are treated along one subsequence: the chart at `∞` on its whole disc
  first, then the plane chart along a further subsequence, which keeps the trees at `∞`
  (`TauCeti.SmoothTwoForm.IsBubbleTree.comp_strictMono`). The limit `v` on the plane chart and the
  limit `v'` in the chart at `∞` are then one map of the sphere: `v'(y) = v(y⁻¹)` at every point
  `y ≠ 0` of the disc at which neither chart has a bubbling point, since both are the limit in `M`
  of the same values `u_{φ n}(y⁻¹)`.

The correspondence between the bubbling points of the two charts away from the pole `∞`, the
energy bound over the whole sphere (each chart has its own bound, and the two charts overlap), the
long-neck end `R → ∞` of the family and the attachment of the trees to the limit are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates), Section 8.1 (bubbles of inhomogeneous equations for the frozen structure) and the
  proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.Compatible

open _root_.Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Gromov–Floer compactness for the capped comparison family, with a bubble tree at every
bubbling point of the plane chart.** Let `σ` be a two-form on a closed manifold `M` compatible with
a smooth almost complex structure `J₀`, let the end structures `J q t` be tamed by `σ`, of period
one in `t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³` Hamiltonians with
`|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped comparison family. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding, and fix a
compact window `C ⊆ [0, ∞)` of parameters. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M`
solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures `J_{Rₖ}(z, u)`, with
`Rₖ ∈ C`, integrable symplectic area density and area `∫ uₖ^* σ ≤ A`. Then there are a subsequence
`φ`, a limit `R₀ ∈ C` of the parameters `R_{φ n}`, a finite set `Z`, a map `v` and masses `m` such
that, along `φ`, the conclusions of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`
hold:

* every disc about a point of `Z` eventually carries energy at least `δ`;
* `v` is `C¹` off `Z`, and the solutions converge to `v` off `Z`, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in every chart of `M`;
* `v` solves the Floer equation `(dv - X_{K_{R₀}})^{0,1} = 0` off `Z` for `J_{R₀}(z, v)`, with
  integrable energy density there;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, the limit of the energies of small discs about `z`
  minus the energy of `v` on the punctured disc, and the energy of `v` off `Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;

and moreover every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth
structure `J_{R₀}(z, ·)` frozen at the limit parameter and at `z` and the data `K_{R_{φ n}}` of the
solutions, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling
`y ↦ u_{φ n}(0 + 1 • y)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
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
          v y) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
        ∀ z ∈ Z, ∃ η > 0, IsBubbleTree σ
          (fun n y x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm y) x 1)
          (fun n y x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm y) x
            Complex.I)
          (h₀.cappedComparisonAlmostComplex J hJ R₀ (equivRealProdCLM.symm z)) e η (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hω := h₀.isNondegenerate
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ
      h₀ J hJ hJp hJs hH hHs hB he he_inj hC hC₀
  refine ⟨δ, hδ, fun R u A hRC hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, m, hconc, hv, hconv, hpt, hdconv, hvfl, hint_v, hδm, hm,
    hmE⟩ := hacc hRC hu hfl hA harea
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α
  -- The data are read on the compact window `[R₀ - 1, R₀ + 1]` of parameters, a neighbourhood of
  -- the limit parameter, times the plane chart.
  have hK {D : Set (ℝ × ℝ)} (hD : IsCompact D) : IsCompact (closedBall R₀ 1 ×ˢ D) :=
    (isCompact_closedBall _ _).prod hD
  -- One further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric
    (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
      (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
    (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj isOpen_univ (closedBall_mem_nhds R₀ one_pos)
    isOpen_univ (subset_univ _)
    (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp hJs) (hX 1)
    (hX Complex.I)
    (fun _ _ _ _ x ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ x)
    (fun _ hD _ ↦ (exists_pos_forall_mul_norm_mvfderiv_sq_le_cappedComparison_of_isCompact h₀ J
      hJ hJp hJs (hK hD) he).imp fun _ ⟨hc, h⟩ ↦ ⟨hc, fun p hp z hz ↦ h (p, z) ⟨hp, hz⟩⟩)
    (fun _ hD _ ↦ (exists_forall_norm_mvfderiv_hamiltonianVectorField_cappedComparison_le hω hH hHs
      (hK hD) he).imp fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
    hRφ (fun n ↦ (hu (φ n)).contMDiffOn) (fun n y _ ↦ hfl (φ n) y)
    (fun n ↦ (hint (φ n)).integrableOn) (subset_univ _)
    (fun z _ ↦ ⟨_, fun x v ↦ SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v⟩)
    (by rwa [← compl_eq_univ_sdiff]) hm (fun z hz ↦ hδ.trans_le (hδm z hz)) (θ := fun _ ↦ 1)
    fun _ _ ↦ one_pos
  have hχt := hχ.tendsto_atTop
  refine ⟨φ ∘ χ, hφ.comp hχ, R₀, hR₀, hRφ.comp hχt, Z, v, m,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE, fun z hz ↦ ?_⟩
  obtain ⟨J₀', hJ₀', η, hη, -, hT⟩ := htree z hz
  -- The structure frozen at `z` is the structure of the family at `(R₀, z)`.
  obtain rfl : h₀.cappedComparisonAlmostComplex J hJ R₀ (equivRealProdCLM.symm z) = J₀' :=
    SmoothAlmostComplexStructure.ext fun x v ↦
      (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v).symm.trans (hJ₀' x v)
  exact ⟨η, hη, hT⟩

/-- **Bubble trees at the pole `∞` of the capped comparison family in a closed manifold.** Let `σ`
be a two-form on a closed manifold `M` compatible with a smooth almost complex structure `J₀`, let
the end structures `J q t` be tamed by `σ`, and let `H_q` be period-one `C¹` Hamiltonians with
`|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped comparison family. Let
`e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding, and fix a
compact window `C ⊆ [0, ∞)` of parameters. There are a radius `ρ > 0` and a threshold `δ > 0` with
the following property. Let `uₖ` be `C¹` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole
sphere into `M` solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the structures
`J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable symplectic area density and area `∫ uₖ^* σ ≤ A`. Then each
`uₖ` has a limit `qₖ` at the pole `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`,
filled with `qₖ` at `0`, is smooth and `J₀`-holomorphic on the disc `‖y‖ < ρ`. For every open set
`Ω` of that disc there are a subsequence `φ`, a finite set `Z ⊆ Ω`, a map `v` and masses `m` such
that, along `φ`,

* every disc about a point of `Z` eventually carries area of `wₖ` at least `δ`;
* `v` is `C¹` and `J₀`-holomorphic on `Ω \ Z`, with integrable area density there, and the `wₖ`
  converge to `v` on `Ω \ Z`, locally uniformly after applying `e`, pointwise in `M`, and in `C¹`
  in every chart of `M`;
* every point `z ∈ Z` carries a mass `m z ≥ δ`, and the area of `v` over `Ω \ Z` and the masses
  together are at most `A + 2 (B₀ + B₁ + B_∞)`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `w ∘ φ`, for `J₀`, with a mass gap
  `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the zero perturbation and the trivial
  rescaling `y ↦ w_{φ n}(0 + 1 • y)`).

The pole `∞` is the point `0` of the chart: if it lies in `Ω`, it is a point of `C¹` convergence
or a bubbling point carrying a bubble tree. -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_update_inv
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0,
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
        ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
          ↑Z ⊆ Ω ∧
          (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ Ω,
            (SmoothBundleForm.eval₂ σ (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) (Ω \ ↑Z) ∧
          (∀ z ∈ Z, δ ≤ m z) ∧
          (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              (SmoothBundleForm.eval₂ σ (w (φ n) y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ σ (v y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)))) ∧
          (∫ y in Ω \ ↑Z, (SmoothBundleForm.eval₂ σ (v y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
          ∀ z ∈ Z, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η (w ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hω := h₀.isNondegenerate
  obtain ⟨T, hT, hstd⟩ :=
    hω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, hinf⟩ := hω.exists_pos_forall_exists_isBubbleTree_off_finset_update_inv J₀
    (fun x ↦ (h₀.compatibleAt x).tames) he he_inj T
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ, fun Ω R u A hΩ hΩρ hRC hu hfl hA harea ↦ ?_⟩
  -- Outside the disc of radius `T` every solution is `J₀`-holomorphic, with area at most
  -- `A + 2 (B₀ + B₁ + B_∞)`.
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hA k) (harea k)
  exact hinf hΩ hΩρ (fun k ↦ (hu k).contMDiffOn) (fun k ↦ (h k).1) (fun k ↦ (hA k).integrableOn)
    fun k ↦ (h k).2

/-- **Gromov–Floer compactness for the capped comparison family on the whole three-pole sphere,
with a bubble tree at every bubbling point.** Let `σ` be a two-form on a closed manifold `M`
compatible with a smooth almost complex structure `J₀`, let the end structures `J q t` be tamed by
`σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and let `H_q` be period-one `C³` Hamiltonians
with `|H_q| ≤ B_q`. Take the data `K_R` and the structures `J_R` of the capped comparison family.
Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney embedding, and
fix a compact window `C ⊆ [0, ∞)` of parameters. There are a radius `ρ > 0` and a threshold
`δ > 0` with the following property. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the
three-pole sphere into `M` solving the Floer equation `(du - X_{K_{Rₖ}})^{0,1} = 0` for the
structures `J_{Rₖ}(z, u)`, with `Rₖ ∈ C`, integrable symplectic area density and area
`∫ uₖ^* σ ≤ A`. Write `D` for the disc `‖y‖ < ρ` of the chart `y ↦ y⁻¹` at the pole `∞`. Then each
`uₖ` has a limit `qₖ` at `∞`, and its expression `wₖ(y) = uₖ(y⁻¹)` in the chart at `∞`, filled with
`qₖ` at `0`, is smooth and `J₀`-holomorphic on `D`. Moreover there are a single subsequence `φ`, a
limit `R₀ ∈ C` of the parameters `R_{φ n}`, and

* on the plane chart, a finite set `Z`, a map `v` and masses `m` with all the conclusions of
  `exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_univ` along `φ`: concentration
  of energy at least `δ` at the points of `Z`, convergence to the solution `v` for the limit
  parameter off `Z` (locally uniformly through `e`, pointwise in `M`, and in `C¹` in every chart of
  `M`), the masses `m z ≥ δ` as the energy lost at `z`, the energy bound
  `A + 2 (B₀ + B₁ + B_∞)`, and a bubble tree of mass `m z` at every `z ∈ Z` for the structure
  `J_{R₀}(z, ·)` frozen at the limit parameter and at `z`;
* in the chart at `∞`, a finite set `Z' ⊆ D`, a map `v'` and masses `m'` with all the conclusions
  of `exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_update_inv` on `D` along
  `φ`: concentration of area at least `δ` at the points of `Z'`, convergence of the `w_{φ n}` to the
  `J₀`-holomorphic map `v'` off `Z'`, the masses `m' z ≥ δ`, the area bound
  `A + 2 (B₀ + B₁ + B_∞)`, and a bubble tree of `J₀`-holomorphic spheres of mass `m' z` at every
  `z ∈ Z'`, the pole `∞` included when it is a bubbling point;
* the two limits are one map of the sphere: at every point `y ≠ 0` of `D \ Z'` whose image
  `y⁻¹` in the plane chart is not in `Z`, `v'(y) = v(y⁻¹)`. -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_sphere
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        (∀ k, ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (w k y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) (w k) y).toLinearMap) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        -- The limit on the plane chart.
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
          v y) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∃ η > 0, IsBubbleTree σ
          (fun n y x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm y) x 1)
          (fun n y x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm y) x
            Complex.I)
          (h₀.cappedComparisonAlmostComplex J hJ R₀ (equivRealProdCLM.symm z)) e η (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        -- The limit in the chart at `∞`.
        ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M) (m' : ℝ × ℝ → ℝ),
          ↑Z' ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ ∧
          (∀ z ∈ Z', ∀ r > 0, ∀ᶠ n in atTop, δ ≤
            ∫ y in ball z r ∩ equivRealProdCLM.symm ⁻¹' ball 0 ρ,
            (SmoothBundleForm.eval₂ σ (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z') ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v') atTop
            (equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z') ∧
          (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z',
            Tendsto (fun n ↦ w (φ n) y) atTop (𝓝 (v' y))) ∧
          (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w (φ n)))
            (fderiv ℝ (extChartAt I α ∘ v')) atTop
            ((equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z',
            IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (J₀.almostComplexStructureAt (v' y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y).toLinearMap) ∧
          IntegrableOn (fun y ↦ (SmoothBundleForm.eval₂ σ (v' y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineImag) : ℝ))
            (equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z') ∧
          (∀ z ∈ Z', δ ≤ m' z) ∧
          (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
              (SmoothBundleForm.eval₂ σ (w (φ n) y)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
                (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) atTop
            (𝓝 (m' z + ∫ y in ball z ε \ {z}, (SmoothBundleForm.eval₂ σ (v' y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineImag) : ℝ)))) ∧
          (∫ y in equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z', (SmoothBundleForm.eval₂ σ (v' y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v' y stdComplexLineImag) : ℝ)) + ∑ z ∈ Z', m' z ≤
              A + 2 * ∑ q, B q ∧
          (∀ z ∈ Z', ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η (w ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m' z)) ∧
          -- The two limits agree where both charts see a point of convergence.
          ∀ y ∈ equivRealProdCLM.symm ⁻¹' ball 0 ρ \ ↑Z', y ≠ 0 →
            realChart (fun ζ ↦ ζ⁻¹) y ∉ Z → v' y = v (realChart (fun ζ ↦ ζ⁻¹) y) := by
  obtain ⟨ρ, hρ, δ', hδ', hinf⟩ :=
    exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_update_inv h₀ J hJ hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB he he_inj hC hC₀
  obtain ⟨δ, hδ, hpl⟩ :=
    exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_univ h₀ J hJ hJp hJs hH hHs
      hB he he_inj hC hC₀
  refine ⟨ρ, hρ, min δ δ', lt_min hδ hδ', fun R u A hRC hu hfl hA harea ↦ ?_⟩
  -- The chart at `∞` first, on its whole disc; then the plane chart along that subsequence.
  obtain ⟨q, w, hq, hw, hws, hwhol, ψ, Z', v', m', hψ, hZ', hconc', hv', hconv', hpt', hdconv',
    hvhol', hint', hδm', hm', hmE', htree'⟩ :=
    hinf (isOpen_ball.preimage equivRealProdCLM.symm.continuous) subset_rfl hRC
      (fun k ↦ (hu k).of_le (by exact_mod_cast le_top)) hfl hA harea
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, m, hconc, hv, hconv, hpt, hdconv, hvfl, hint, hδm, hm, hmE,
    htree⟩ := hpl (fun n ↦ hRC (ψ n)) (fun n ↦ hu (ψ n)) (fun n ↦ hfl (ψ n)) (fun n ↦ hA (ψ n))
      (fun n ↦ harea (ψ n))
  have hφt := hφ.tendsto_atTop
  refine ⟨q, w, hq, hw, hws, hwhol, ψ ∘ φ, hψ.comp hφ, R₀, hR₀, hRφ, Z, v, m,
    fun z hz ε hε ↦ (hconc z hz ε hε).mono fun _ h ↦ (min_le_left _ _).trans h, hv, hconv, hpt,
    hdconv, hvfl, hint, fun z hz ↦ (min_le_left _ _).trans (hδm z hz), hm, hmE, htree,
    Z', v', m', hZ',
    fun z hz r hr ↦ hφt.eventually ((hconc' z hz r hr).mono fun _ h ↦ (min_le_right _ _).trans h),
    hv', hconv'.comp_tendsto hφt, fun y hy ↦ (hpt' y hy).comp hφt,
    fun α ↦ (hdconv' α).comp_tendsto hφt, hvhol', hint',
    fun z hz ↦ (min_le_right _ _).trans (hδm' z hz), fun z hz ↦ (hm' z hz).mono fun _ h ↦
      h.comp hφt, hmE', fun z hz ↦ ?_, fun y hy hy0 hyZ ↦ ?_⟩
  · obtain ⟨η, hη, hT⟩ := htree' z hz
    exact ⟨η, hη, hT.comp_strictMono hφ⟩
  · -- Off the pole, `w_k(y) = u_k(y⁻¹)`, so both limits are the limit of `u_{φ n}(y⁻¹)` in `M`,
    -- which `e` separates.
    have hwu (n : ℕ) : w (ψ (φ n)) y = u (ψ (φ n)) (realChart (fun ζ ↦ ζ⁻¹) y) := by
      rw [hw, update_of_ne hy0]
    have hc := he.continuous
    refine he_inj (tendsto_nhds_unique ((hc.tendsto _).comp ((hpt' y hy).comp hφt)) ?_)
    simpa only [comp_def, hwu] using (hc.tendsto _).comp (hpt _ hyZ)

end TauCeti.SmoothTwoForm.Compatible
