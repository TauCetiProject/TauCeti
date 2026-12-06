/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Finite
import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Global

/-!
# The pieces of plumbed four-punctured spheres in a closed manifold: limits and end orbits

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, with the plumbed perturbation
`TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the two pairs of pants:
this is the broken-product end of the one-parameter family of four-punctured spheres behind the
associativity of the pair-of-pants product. In a closed manifold `M`, for structures cylindrical on
the three ends of both pieces, solutions `uₖ` of Floer energy at most `E₀` have a subsequence
converging in `C⁰` on the whole receiving pair of pants off a finite set `Z` of bubbling points,
and read through the plumbing maps on the whole inserted pair of pants off a finite set `Z'`, with
the energy densities eventually bounded near every other point (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`).
This file shows that the two limits `v` and `v'` are Floer pairs of pants of finite energy off these
finite sets, and that each breaks off a periodic orbit at each of its three ends.

* **`C¹` limits.** On the interiors `Uₖ` of the truncations `S_{(Lₖ - 2)/2}`, which exhaust `S`,
  the solutions solve the Floer equation of the receiving pair of pants, and the solutions read
  through `ψ_{Lₖ}` that of the inserted one
  (`contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation`,
  `contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap`). Every point
  of `S \ Z` has a closed disc about it, eventually inside the `Uₖ`, on which the energy densities
  are eventually bounded, so the elliptic `C¹` convergence theorem for solutions on varying domains
  (`contMDiffOn_and_isComplexLinearMap_of_eventually_subset`) applies along the same subsequence:
  `v` is `C¹` on `S \ Z` and solves there the Floer equation of the pair-of-pants perturbation of
  `Hb`, and likewise for `v'`, `Z'` and `Ha`, with convergence in `C¹`. No energy is created: the
  energies of `v` on `S \ Z` and of `v'` on `S \ Z'` are together at most `E₀`
  (`integrableOn_floerEnergyDensity_and_setIntegral_add_setIntegral_le_plumbedPerturbation`).
  This is
  `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces`.
* **The orbits at the ends.** The pair-of-pants datum is `H_r(t) dt` beyond the height `2` on each
  end `r` (`TauCeti.Floer.pairOfPantsPerturbation_eq_smul_endAngularForm`), where the structures
  are the end structures. A `C¹` finite-energy Floer solution of such data off finitely many points
  breaks off a periodic orbit at each end
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset`): `v` breaks off an
  orbit of `Hb r` and `v'` an orbit of `Ha r` at each end `r`, along a sequence of heights. This
  is
  `exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_plumbedPerturbation_pieces`.
* **Convergence along the whole ends.** For `C⁴` Hamiltonians, structures `C³` in the charts of `M`
  and nondegenerate orbits, the end loops of `v` and `v'` converge, as `s → ∞`, to a single orbit
  along each whole end
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`). This is
  `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`.

These are the asymptotic orbits of the two pair-of-pants levels of the limit configuration. At the
end `q` of the receiving pair of pants `v` breaks off an orbit of `Hb q`, and at the end `∞` of the
inserted one `v'` breaks off an orbit of `Ha ∞ = Hb q`, the Hamiltonian of the neck. Nothing here
links these two orbits through the Floer cylinders that break off along the neck; those cylinders
and the bubbles at the points of `Z` and `Z'` are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for the limits on the two pieces at the
broken-product end of the associativity family:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces`:
  `C¹` convergence off finitely many bubbling points to Floer pairs of pants of finite energy.
* `exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_plumbedPerturbation_pieces`:
  both limits break off an orbit at each end.
* `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`: for
  nondegenerate orbits, both limits converge to a single orbit along each whole end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **A limit on one piece is a `C¹` Floer pair of pants.** Let `wₙ` be smooth solutions of the
Floer equation of the pair-of-pants perturbation of period-one `C³` Hamiltonians `H` for structures
`J`, `C²` in the charts of `M` and tamed by `ω` over `S`, on open sets `Uₙ ⊆ S` which eventually
contain every compact subset of `S`. If off a finite set `Z` the energy densities are eventually
bounded near every point, and the `wₙ` converge on `S \ Z` to a map `v`, locally uniformly through
an injective `C¹` map `e : M → F` and pointwise, then `v` is `C¹` on `S \ Z` and solves there the
same Floer equation, and the convergence holds in `C¹` in the chart at every point of `M`. -/
private theorem contMDiffOn_and_isComplexLinearMap_off_finset_pairOfPants
    (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {U : ℕ → Set (ℝ × ℝ)}
    (hUS : ∀ n, U n ⊆ thricePuncturedSphereReal)
    (hUC : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ n in atTop, C ⊆ U n)
    {w : ℕ → ℝ × ℝ → M} (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (U n))
    (hfl : ∀ n, ∀ z ∈ U n, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w n z))
      (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (w n) z).toLinearMap)
    {Z : Finset (ℝ × ℝ)}
    (hbd : ∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ z ∈ N,
      ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (w n) z ≤ A)
    {v : ℝ × ℝ → M} (hv : ContinuousOn v (thricePuncturedSphereReal \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hpt : ∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ w n y) atTop (𝓝 (v y))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ w n))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      ∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap := by
  have hT (α : M) : MapsTo (fun p : (ℝ × (ℝ × ℝ)) × E ↦ (p.1.2, p.2))
      ((univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨hp.1.2, hp.2⟩
  have hX (c : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs c α
  -- A closed disc about each point of `S \ Z` lies in `S`, hence eventually in the domains.
  have hΩ (y : ℝ × ℝ) (hy : y ∈ thricePuncturedSphereReal \ ↑Z) :
      ∃ N ∈ 𝓝 y, ∀ᶠ n in atTop, N ⊆ U n := by
    obtain ⟨ρ, hρ, hρS⟩ :=
      nhds_basis_closedBall.mem_iff.1 (isOpen_thricePuncturedSphereReal.mem_nhds hy.1)
    exact ⟨closedBall y ρ, closedBall_mem_nhds y hρ, hUC _ (isCompact_closedBall y ρ) hρS⟩
  -- The case of the constant family over the parameter space `ℝ`.
  obtain ⟨hvC1, hdconv, hvfl⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_subset (P := ℝ) (J := fun _ ↦ J)
      (Ks := fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (Kt := fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
      (isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed) isCompact_univ
      (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
      (fun α _ ↦ contDiffOn_almostComplexInChartAt_uncurry_const (hJ α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX 1 α) (hT α))
      (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hX Complex.I α) (hT α))
      he.continuous.continuousOn he_inj.injOn (p := fun _ ↦ 0) tendsto_const_nhds hΩ
      (fun n z hz ↦ ⟨mem_univ _, hUS n hz⟩) (fun z hz ↦ ⟨mem_univ _, hz.1⟩)
      (fun n z hz ↦ hJt z (hUS n hz)) (fun z hz ↦ hJt z hz.1) hw (fun _ ↦ mapsTo_univ _ _) hfl
      hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨hvC1, fun α ↦ hdconv α (mem_univ α), hvfl⟩

omit [I.Boundaryless] in
/-- **A limit on one piece breaks off an orbit at each end.** Let `v` be a `C¹` solution on
`S \ Z`, `Z` finite, of the Floer equation of the pair-of-pants perturbation of period-one `C³`
Hamiltonians `H` for structures `J`, of finite energy there. Suppose that `J` is uniformly tame on
compact subsets of `S` with respect to a `C¹` injective map `e : M → F` with injective differential
into a finite-dimensional normed space, and that beyond the height `2` of each end `r`, read in its
positive end chart, `J` is an end structure `J_r(±t)`. Then at each end `r` there are a
`1`-periodic orbit `y` of `H r` and heights `s_n → ∞` such that the loops `t ↦ v(φ_r(±s_n, t))`
converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
private theorem forall_exists_mem_periodicSolutions_endChart_pairOfPants [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ} (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hvC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hvfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) (r : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * s n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * s n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `H r (t) dt`.
  have hJe (s t : ℝ) (x : M) (hs : 2 ≤ s) :
      J (endChart r (r.endSign * s, t)) x = (Jq r t).almostComplexStructureAt x :=
    congrFun (apply_endChart_eq_of_positiveEndChart
      (Jq := fun t ↦ (Jq r t).almostComplexStructureAt) (hJend r) hs t) x
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  obtain ⟨y, hy, -, hys⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset r (T₀ := 2)
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH r)
      ((hHs r).of_le (by norm_num)) he isCompact_univ he_inj.injOn (fun x _ ↦ hde x) hvC1
      (fun _ _ ↦ mem_univ _) hJe hc (fun t x _ w ↦ hJqc t x w) hvfl hvint.lintegral_lt_top.ne
  exact ⟨y, hy, hys⟩

/-- **A limit on one piece converges to an orbit along each whole end.** Under the hypotheses of
`forall_exists_mem_periodicSolutions_endChart_pairOfPants`, with `C⁴` Hamiltonians `H`, structures
`J` that are `C³` in the chart at every point of `M` over `S`, and every `1`-periodic orbit of
every `H r` nondegenerate, the loops `t ↦ v(φ_r(±s, t))` converge, as `s → ∞`, to a single
`1`-periodic orbit of `H r` at each end `r`, pointwise in `M` and uniformly after applying `e`. -/
private theorem forall_exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPants
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {H : Puncture → ℝ → M → ℝ}
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H r)))
    (hnd : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hvC1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hvfl : ∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) (r : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y t)) := by
  have hSZ (α : M) : (thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- The components of the pair-of-pants datum are `C⁴` on `S × M`, so their Hamiltonian vector
  -- fields are `C³` in the charts of `M`.
  have hX (w : ℂ) (α : M) : ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3)
      (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w) α).mono (hSZ α)
  have hJe (s t : ℝ) (x : M) (hs : 2 ≤ s) :
      J (endChart r (r.endSign * s, t)) x = (Jq r t).almostComplexStructureAt x :=
    congrFun (apply_endChart_eq_of_positiveEndChart
      (Jq := fun t ↦ (Jq r t).almostComplexStructureAt) (hJend r) hs t) x
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset r
    (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH r)
    ((hHs r).of_le (by norm_num)) hJe
    (contDiffOn_almostComplexInChartAt_of_endChart (n := 2) (fun α ↦ (hJ α).of_le (by norm_num))
      hJe)
    he he_inj hde hc (fun t x w ↦ hJqc t x w) (hnd r) (fun α ↦ (hJ α).mono (hSZ α)) (hX 1)
    (hX Complex.I) hvC1 hvfl hvint.lintegral_lt_top.ne

/-- **On the pieces of plumbed four-punctured spheres, the limits are `C¹` Floer pairs of pants of
finite energy off finitely many bubbling points.** Let `ω` be a nondegenerate two-form on a closed
manifold `M`, let `Ha`, `Hb` be period-one `C³` Hamiltonians on `M` with `Hb q = Ha ∞`, `q ≠ ∞`,
and let `J`, `J'` be structures on the tangent spaces of `M` over the receiving and the inserted
pair of pants `S`, `C²` read in the chart at every point of `M` and tamed by `ω`, which beyond the
height `2` of each end `r`, read in its positive end chart `φ'_r`, are end structures `J_r(±t)` and
`J'_r(±t)`: smooth almost complex structures on `M` tamed by `ω`, of period one in `t` and jointly
`C²` on `ℝ × M`. Let `e : M → F` be an injective `C¹` map into a normed space, such as the Whitney
embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions
of the Floer equation of the plumbed perturbation on the four-punctured spheres
`Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, with `Lₖ > 4` and `Lₖ → ∞`, for structures `Jₖ` which agree with
`J` on the truncation `S_{(Lₖ - 2)/2}` and with `J' ∘ ψ_{Lₖ}⁻¹` on its image under the plumbing
map `ψ_{Lₖ}`, and with Floer energy at most `E₀`. Then there are a subsequence `σ`, finite sets
`Z, Z' ⊆ S` with `#Z * δ ≤ E₀` and `#Z' * δ ≤ E₀`, and maps `v`, `v'` such that along `σ`

* the solutions concentrate energy at least `δ` at every point of `Z`, and the solutions read
  through the plumbing maps at every point of `Z'`, as in
  `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`,
  and the energy densities of the two pairs of pants are eventually bounded near every point of
  `S \ Z` and of `S \ Z'` respectively;
* `v` is `C¹` on `S \ Z`, the solutions converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹` in the chart at every `α ∈ M`, and `v` solves on `S \ Z` the
  Floer equation of the pair-of-pants perturbation of `Hb` for `J`;
* `v'` is `C¹` on `S \ Z'`, the solutions read through the plumbing maps converge to `v'` there in
  the same senses, and `v'` solves on `S \ Z'` the Floer equation of the pair-of-pants perturbation
  of `Ha` for `J'`;
* the energy densities of `v` for the receiving pair of pants and of `v'` for the inserted one are
  integrable over `S \ Z` and `S \ Z'`, and the two energies there are together at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (σ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (σ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) w ≤ A') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((thricePuncturedSphereReal \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J' y (v' y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∫ y in thricePuncturedSphereReal \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y ≤ E₀ := by
  obtain ⟨δ, hδ, hfin⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces
      hq hHa hHb hHas hHbs hab hJ hJ' hJt hJ't hJq hJq' hJqp hJqp' hJqs hJqs' hJend hJend' he
      he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  -- A subsequence converging in `C⁰` on both pieces off finite sets `Z` and `Z'`.
  obtain ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hv, hlim, hpt,
    hv', hlim', hpt'⟩ :=
    hfin hL4 hL (fun k ↦ (hu k).of_le (by norm_cast)) hfl hJΩ hJΩ' hE
  -- Along it, the interiors `Uₙ` of the truncations exhaust `S`, and there the solutions solve
  -- the Floer equations of the two pairs of pants.
  have hLσ : Tendsto (fun n ↦ L (σ n)) atTop atTop := hL.comp hσ.tendsto_atTop
  obtain ⟨hU, hUT, hUS, hUC, hLR⟩ := exhaustion_interior_truncation hLσ
  have hb (n : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 (σ n)) (hLR n) (by norm_cast) (hu (σ n)) (hfl (σ n)) (hE (σ n)) (hU n) (hUT n)
  have ha (n : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 (σ n)) (hLR n) (by norm_cast) (hu (σ n)) (hfl (σ n)) (hE (σ n)) (hU n)
      (hUT n)
  -- The limits are `C¹` Floer pairs of pants off `Z` and `Z'`.
  obtain ⟨hvC1, hdconv, hvfl⟩ := contMDiffOn_and_isComplexLinearMap_off_finset_pairOfPants hω hHb
    hHbs hJ hJt he he_inj hUS hUC (fun n ↦ (hb n).1)
    (fun n z hz ↦ hJΩ (σ n) z (hUT n hz) ▸ (hb n).2.1 z hz) hbd hv hlim hpt
  obtain ⟨hv'C1, hdconv', hv'fl⟩ := contMDiffOn_and_isComplexLinearMap_off_finset_pairOfPants hω
    hHa hHas hJ' hJ't he he_inj hUS hUC (fun n ↦ (ha n).1)
    (fun n w hw ↦ hJΩ' (σ n) w (hUT n hw) ▸ (ha n).2.1 w hw) hbd' hv' hlim' hpt'
  -- No energy is created by the two pieces together.
  have hSZ := isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed
  have hSZ' := isOpen_thricePuncturedSphereReal.sdiff Z'.finite_toSet.isClosed
  obtain ⟨hvint, hv'int, hvE⟩ :=
    hω.integrableOn_floerEnergyDensity_and_setIntegral_add_setIntegral_le_plumbedPerturbation hq
      hHa hHb hHas hHbs hab hJt hJ't (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj
      (L := fun n ↦ L (σ n)) (u := fun n ↦ u (σ n)) (Jk := fun n ↦ Jk (σ n)) (fun n ↦ hL4 _) hLσ
      (fun n ↦ (hu _).of_le (by norm_cast)) (fun n ↦ hfl _) (fun n ↦ hJΩ _) (fun n ↦ hJΩ' _)
      (fun n ↦ hE _) hSZ sdiff_subset hSZ' sdiff_subset hvC1 hlim hdconv hv'C1 hlim' hdconv'
  exact ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hvC1, hlim, hpt,
    hdconv, hvfl, hv'C1, hlim', hpt', hdconv', hv'fl, hvint, hv'int, hvE⟩

/-- **On the pieces of plumbed four-punctured spheres, the limits break off a periodic orbit at
each end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces`, let
`e` moreover have injective differential and take values in a finite-dimensional normed space, and
let `J` and `J'` be uniformly tame with respect to `e` over each compact subset of `S`. There is a
threshold `δ > 0` such that every sequence of solutions as there has a subsequence with all the
conclusions of that theorem, whose limits also break off `1`-periodic orbits at their ends: at each
end `r` there are an orbit of `Hb r` and heights `s_n → ∞` such that the loops `t ↦ v(φ_r(±s_n, t))`
of the limit `v` on the receiving pair of pants converge to it, and likewise an orbit of `Ha r` for
the limit `v'` on the inserted one, pointwise in `M` and uniformly after applying `e`. At the end
`q` of the receiving piece and at the end `∞` of the inserted one these are orbits of the
Hamiltonian `Hb q = Ha ∞` of the neck. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_plumbedPerturbation_pieces
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v)) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (σ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (σ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) w ≤ A') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((thricePuncturedSphereReal \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J' y (v' y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∫ y in thricePuncturedSphereReal \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y ≤ E₀ ∧
        (∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
          ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * s n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * s n, t))) atTop (𝓝 (y t))) ∧
        ∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
          ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v' (endChart r (r.endSign * s n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v' (endChart r (r.endSign * s n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces hq
      hHa hHb hHas hHbs hab hJ hJ' hJt hJ't hJq hJq' hJqp hJqp' hJqs hJqs' hJend hJend' he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  obtain ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hvC1, hlim, hpt,
    hdconv, hvfl, hv'C1, hlim', hpt', hdconv', hv'fl, hvint, hv'int, hvE⟩ :=
    h hL4 hL hu hfl hJΩ hJΩ' hE
  exact ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hvC1, hlim, hpt,
    hdconv, hvfl, hv'C1, hlim', hpt', hdconv', hv'fl, hvint, hv'int, hvE,
    forall_exists_mem_periodicSolutions_endChart_pairOfPants hω hHb hHbs hJend he he_inj hde hJc
      hvC1 hvfl hvint,
    forall_exists_mem_periodicSolutions_endChart_pairOfPants hω hHa hHas hJend' he he_inj hde hJ'c
      hv'C1 hv'fl hv'int⟩

/-- **On the pieces of plumbed four-punctured spheres, the limits converge to an orbit along each
whole end.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_plumbedPerturbation_pieces`,
with Hamiltonians `Ha r` and `Hb r` of class `C⁴`, structures `J` and `J'` that are `C³` read in
the chart at every point of `M` over `S`, and every `1`-periodic orbit of every `Ha r` and `Hb r`
nondegenerate, there is a threshold `δ > 0` such that every sequence of solutions as there has a
subsequence with all the conclusions of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces`, whose
limits also converge along each whole end to a single orbit: at each end `r` the loops
`t ↦ v(φ_r(±s, t))` of the limit `v` on the receiving pair of pants converge, as `s → ∞`, to a
`1`-periodic orbit of `Hb r`, and the loops of the limit `v'` on the inserted one to a `1`-periodic
orbit of `Ha r`, pointwise in `M` and uniformly after applying `e`.

So both pair-of-pants levels of the limit configuration at the broken-product end have
well-defined asymptotic orbits at their three ends, independent of any sequence of heights. -/
theorem exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    (hnda : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 0 1) (y 0))
    (hndb : ∀ r, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 0 1) (y 0))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' z x v)) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (σ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (σ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) w ≤ A') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (σ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J y (v y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop (𝓝 (v' y))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((thricePuncturedSphereReal \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) (J' y (v' y)) (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I) v')
          (thricePuncturedSphereReal \ ↑Z') ∧
        (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∫ y in thricePuncturedSphereReal \ ↑Z', ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            v' y ≤ E₀ ∧
        (∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hb r t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart r (r.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart r (r.endSign * s, t))) atTop (𝓝 (y t))) ∧
        ∀ r, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha r t)) 1,
          TendstoUniformly (fun s t ↦ e (v' (endChart r (r.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v' (endChart r (r.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_plumbedPerturbation_pieces hq
      hHa hHb (fun r ↦ (hHas r).of_le (by norm_num)) (fun r ↦ (hHbs r).of_le (by norm_num)) hab
      (fun α ↦ (hJ α).of_le (by norm_num)) (fun α ↦ (hJ' α).of_le (by norm_num)) hJt hJ't hJq
      hJq' hJqp hJqp' hJqs hJqs' hJend hJend' he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  obtain ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hvC1, hlim, hpt,
    hdconv, hvfl, hv'C1, hlim', hpt', hdconv', hv'fl, hvint, hv'int, hvE⟩ :=
    h hL4 hL hu hfl hJΩ hJΩ' hE
  exact ⟨σ, Z, Z', v, v', hσ, hZS, hcard, hZ'S, hcard', hconc, hconc', hbd, hbd', hvC1, hlim, hpt,
    hdconv, hvfl, hv'C1, hlim', hpt', hdconv', hv'fl, hvint, hv'int, hvE,
    forall_exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPants hω hHb hHbs
      hndb hJ hJend he he_inj hde hJc hvC1 hvfl hvint,
    forall_exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_pairOfPants hω hHa hHas
      hnda hJ' hJend' he he_inj hde hJ'c hv'C1 hv'fl hv'int⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
