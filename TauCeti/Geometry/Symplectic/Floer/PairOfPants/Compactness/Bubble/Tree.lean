/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Regularity
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# A bubble tree at every bubbling point of Floer pairs of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
and let `K` and `J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` (read in real
coordinates), `C²` in the charts of `M` and cylindrical on the three ends: `H_q(t) dt` and
`J_q(t)` beyond a height `T₀` of each end `q`, as for the data defining the pair-of-pants product.
Smooth Floer pairs of pants `uₖ` of Floer energy at most `E` have a subsequence converging in `C¹`
off a finite set `Z` of bubbling points to a Floer pair of pants `v` of finite energy on `S \ Z`,
and every `z ∈ Z` carries a mass `m z ≥ δ`, the energy lost there, with
`∫_{S \ Z} ρ(v) + ∑ m z ≤ E`
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, as the constant family of data).

This file proves that, when every frozen structure `J(z, ·)` is a smooth almost complex structure,
a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass `m z`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J(z, ·)` frozen at `z`: a finite tree of
`J(z, ·)`-holomorphic spheres of finite area, found by rescaling the solutions at `z` level by
level, with a mass gap. In the same namespace this is
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical`. The masses are those of
the energy theorem, so the energy lost at a bubbling point is the mass of the tree attached there.

More generally, the same holds for families `K_p`, `J_p` of such data over parameters `p` in a
compact window `C` of a finite-dimensional real normed space, cylindrical in the fixed end charts
with end data independent of `p`: a further subsequence of the energy theorem for families, whose
parameters converge to some `p₀ ∈ C`, carries at every bubbling point `z` a bubble tree of mass
`m z` for the structure `J_{p₀}(z, ·)` frozen at the limit parameter
(`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical_family`). The rescalings
at `z` read the data at parameters near `p₀`, possibly outside `C`, so the structures are assumed
tame, and the Hamiltonian vector fields bounded, on an open set `W ⊇ C × S` of pairs `(p, z)`.
The trees at all the bubbling points are found along a single subsequence from the data on
`W ∩ (P × S)`
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset`, in the
same namespace, in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`). The theorem for fixed
data is the case of the constant family over the window `{0}`.

The same construction applies on an open subset `Ω` of `S`, for the pair-of-pants perturbation of
fixed Hamiltonians and structures tame over `Ω` with constants on every compact subset of `Ω`:
given the masses at a finite set of bubbling points in `Ω`, a subsequence carries a bubble tree of
the mass at each of them
(`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`). This is the form used
on the pieces of families that break into pairs of pants, such as plumbed four-punctured spheres.

Bubble trees at the bubbling points of the Floer cylinders breaking off the ends, and the
attachment of the trees to the limit, are not treated here.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Bubble trees of Floer pairs of pants on an open set.** Let `wₙ` be smooth Floer pairs of pants
of period-one `C³` Hamiltonians `H` on an open subset `Ω` of the pair of pants `S`, for structures
`J` that are `C²` on `Ω` and tamed by `ω`, uniformly tame with respect to `e` and with bounded
Hamiltonian vector fields over every compact subset of `Ω`, with integrable energy densities on
`Ω`. If the energies of `wₙ` over small discs about the points of a finite set `Z ⊆ Ω` converge
to positive masses `m z` plus the integrals of an integrable function `f`, and every frozen
structure `J(z, ·)`, `z ∈ Z`, is smooth, then a subsequence carries a bubble tree of mass `m z` at
every `z ∈ Z`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩS : Ω ⊆ thricePuncturedSphereReal)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (Ω ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ D, IsCompact D → D ⊆ Ω → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ Ω → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {w : ℕ → ℝ × ℝ → M} (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) Ω)
    (hfl : ∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n)) Ω)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) J₀ e η
        (w ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨φ, hφ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree hω he he_inj hΩ hJ
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1
      α).mono (prod_mono hΩS subset_rfl))
    (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs
      Complex.I α).mono (prod_mono hΩS subset_rfl))
    hJt hJc hB hw hfl hint hZ hJ₀ hf hm hm₀ (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  exact ⟨φ, hφ, fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

/-- **Gromov–Floer compactness for families of Floer pairs of pants cylindrical in the fixed end
charts, with a bubble tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a
closed manifold `M`, and let `K_p`, `J_p(z, x)` be families of Floer data on the pair of pants
`S = ℂ ∖ {0, 1}`, read in real coordinates, over parameters `p` in a finite-dimensional real
normed space `P`, such that, read in the chart at every point of `M`, the structures and the
Hamiltonian vector fields are `C²` jointly in `(p, z, y)` on `W × (chart target)` for an open
`W ⊇ C × S`, where `C ⊆ P` is a compact window of parameters. Let the structures `J_p(z, ·)` be
tamed by `ω` for `(p, z) ∈ W` with `z ∈ S`, uniformly tame with respect to `e` and with bounded
Hamiltonian vector fields over every compact subset of `W` lying over `S`, and let every frozen
structure `J_p(z, ·)`, `p ∈ C`, `z ∈ S`, be a smooth almost complex structure. Let, for `p ∈ C`,
the perturbation be `H_q(t) dt` in the end chart `φ_q` beyond the height `T₀` of every end `q`,
and the structure `J_q(t)` there, for period-one `C³` Hamiltonians `H_q`, and let `e : M → F` be
an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property.

Let `uₖ` be smooth solutions of `(du - X_{K_{pₖ}})^{0,1} = 0` on `S` for `J_{pₖ}(z, u)`, with
`pₖ ∈ C`, with integrable energy density and Floer energy at most `E` over `S`. Then there are a
subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z ⊆ S` with
`#Z * δ ≤ E`, a map `v` and masses `m` such that, along `φ`, the conclusions of the energy theorem
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical`
hold, and moreover every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the
energies of the data at the parameters `p_{φ n}` and the smooth structure `J_{p₀}(z, ·)` frozen at
the limit parameter and at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`,
for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`).

The rescalings at `z` read the data at parameters near `p₀`, possibly outside `C`, which is why
taming, uniform tameness and the bounds on the Hamiltonian vector fields are assumed on `W` over
`S` rather than over `C × S` only. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical_family
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ c > 0,
      ∀ q ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → (∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) → ∃ B,
      ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ thricePuncturedSphereReal \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L,
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun n z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ)
            (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The energy theorem, whose taming hypotheses and bounds are needed only over `C × S`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_cylindrical
      hω hW hC hCW hJ hXs hXt (fun p hp z hz ↦ hJt (p, z) (hCW ⟨hp, hz⟩) hz)
      (fun D hD hDS ↦ (hJc _ (hC.prod hD) ((prod_mono subset_rfl hDS).trans hCW)
        fun q hq ↦ hDS hq.2).imp fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      (fun D hD hDS ↦ (hB _ (hC.prod hD) ((prod_mono subset_rfl hDS).trans hCW)
        fun q hq ↦ hDS hq.2).imp fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
      hKH hH hHs hJe he he_inj
  refine ⟨δ, hδ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZ, hcard, hconc, hbd, hv, hconv, hpt, hdconv, hvfl,
    hint_v, hδm, hm, hmE⟩ := hacc hpC hu hfl hint hE
  -- One further subsequence `χ` carries a bubble tree at every bubbling point, from the data on
  -- the open set `W ∩ (P × S) ⊇ {p₀} × S`.
  have hp₀S : {p₀} ×ˢ S ⊆ W := (prod_mono (singleton_subset_iff.2 hp₀) subset_rfl).trans hCW
  obtain ⟨χ, hχ, htree⟩ :=
    hω.exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_subset
      (Ks := fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I)
      (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj (hW.inter (isOpen_univ.prod hS)) hS
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hXs α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hXt α).mono (prod_mono inter_subset_left subset_rfl))
      (fun p z hpz hz ↦ hJt (p, z) hpz.1 hz)
      (fun C D hC hD hCD hDS ↦ (hJc _ (hC.prod hD) (hCD.trans inter_subset_left)
        fun q hq ↦ hDS hq.2).imp fun _ h ↦ ⟨h.1, fun p hp z hz ↦ h.2 (p, z) ⟨hp, hz⟩⟩)
      (fun C D hC hD hCD hDS ↦ (hB _ (hC.prod hD) (hCD.trans inter_subset_left)
        fun q hq ↦ hDS hq.2).imp fun _ h p hp z hz ↦ h (p, z) ⟨hp, hz⟩)
      hpφ (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n)) hZ
      (fun q hq ↦ ⟨hp₀S ⟨hq.1, hZ hq.2⟩, trivial, hZ hq.2⟩) (fun z hz ↦ hJ₀ p₀ hp₀ z (hZ hz))
      hint_v hm (fun z hz ↦ hδ.trans_le (hδm z hz)) (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  have hχt := hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, p₀, hp₀, hpφ.comp hχt, Z, v, m, hZ, hcard,
    fun z hz ε hε ↦ hχt.eventually (hconc z hz ε hε),
    fun L hL hLS ↦ (hbd L hL hLS).imp fun _ h n ↦ h (χ n), hv, hconv.comp_tendsto hχt,
    fun y hy ↦ (hpt y hy).comp hχt, fun α ↦ (hdconv α).comp_tendsto hχt, hvfl, hint_v, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχt, hmE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

/-- **Gromov–Floer compactness for Floer pairs of pants in a closed manifold, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K`,
`J(z, x)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, read in real coordinates, such
that, read in the chart at every point of `M`, the structures and the Hamiltonian vector fields
are `C²` on `S × (chart target)`; the structures `J(z, ·)` are tamed by `ω`, uniformly tame with
respect to `e` and with bounded Hamiltonian vector fields over every compact subset of `S`, and
every frozen structure `J(z, ·)` is a smooth almost complex structure; beyond the height `T₀` of
every end `q` the perturbation is `H_q(t) dt` in the end chart `φ_q` and the structure is
`J_q(t)`, for period-one `C³` Hamiltonians `H_q`; and `e : M → F` is an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property.

Let `uₖ` be smooth solutions of `(du - X_K)^{0,1} = 0` on `S` for `J(z, u)`, with integrable energy
density and Floer energy at most `E` over `S`. Then there are a subsequence `φ`, a finite set
`Z ⊆ S` with `#Z * δ ≤ E`, a map `v` and masses `m` such that

* `v` is `C¹` on `S \ Z`, the solutions converge to it on `S \ Z` locally uniformly after applying
  `e`, and it solves the Floer equation there, with integrable energy density;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{S \ Z} ρ(v) + ∑ m z ≤ E`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ K (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    {T₀ : ℝ} (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ q s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄,
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z,
          ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z ≤ E ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ K (equivRealProdCLM.symm z) x Complex.I) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  set S := thricePuncturedSphereReal
  have hS : IsOpen S := isOpen_thricePuncturedSphereReal
  -- The theorem for families, for the data as a constant family over the parameter `0 ∈ ℝ`; a
  -- compact set of pairs over `S` lies over its compact projection to `S`.
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical_family
      hω (K := fun (_ : ℝ) ↦ K) (J := fun (_ : ℝ) ↦ J) (W := univ ×ˢ S) (C := {0})
      (isOpen_univ.prod hS) isCompact_singleton (prod_mono (subset_univ _) subset_rfl)
      (fun α ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt α)
        fun q hq ↦ ⟨hq.1.2, hq.2⟩)
      (fun q _ hq ↦ hJt q.2 hq)
      (fun D hD _ hDS ↦ (hJc _ (hD.image continuous_snd) (image_subset_iff.2 hDS)).imp
        fun _ h ↦ ⟨h.1, fun q hq ↦ h.2 q.2 (mem_image_of_mem _ hq)⟩)
      (fun D hD _ hDS ↦ (hB _ (hD.image continuous_snd) (image_subset_iff.2 hDS)).imp
        fun _ h q hq ↦ h q.2 (mem_image_of_mem _ hq))
      (fun _ _ ↦ hJ₀) (fun _ _ ↦ hKH) hH hHs (fun _ _ ↦ hJe) he he_inj
  refine ⟨δ, hδ, fun u E hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, -, Z, v, m, hZ, hcard, -, -, hv, hconv, -, -, hvfl, hint_v, hδm, hm, hmE,
    htree⟩ := hacc (p := fun _ ↦ 0) (fun _ ↦ rfl) hu hfl hint hE
  exact ⟨φ, hφ, Z, v, m, hZ, hcard, hv, hconv, hvfl, hint_v, hδm, hm, hmE, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
