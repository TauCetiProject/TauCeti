/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Global
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# The pair of pants at the long-neck end of the capped comparison family: energy and end orbits

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`
and the structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`.
As `R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into the
pair of pants with the data `TauCeti.Floer.pairOfPantsPerturbation H` and
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`, and three PSS planes. In a
closed manifold `M`, two compactness statements for the pair-of-pants piece are known:

* a subsequence converges in `C⁰` on `S` off a *finite* set `Z` of bubbling points, with
  `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` for a threshold `δ > 0` depending only on the data
  (the theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants`
  in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Global`);
* for smooth solutions, a subsequence converges in `C¹` off a set of bubbling points that is only
  known to meet each compact subset of `S` in finitely many points, to a Floer pair of pants whose
  energy is at most the bound `A + 2 (B₀ + B₁ + B_∞)`
  (`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_cappedComparison_longNeck`, in the
  same file).

This file puts the two together along one subsequence, and deduces that the limit breaks off a
periodic orbit of `H_q` at each end `q`.

* **One subsequence.** Apply the finite theorem, then the `C¹` theorem to the subsequence it gives.
  The second set `Z'` of bubbling points lies in the finite set `Z` of the first: near a point of
  `S \ Z` the energy densities of the pair-of-pants data are eventually bounded, and they are those
  of the comparison family once the necks have passed a truncation containing a neighbourhood of
  the point
  (`TauCeti.SmoothTwoForm.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation`);
  energy that concentrates at a point of measure zero forces the densities to blow up there, so
  none concentrates where they are bounded
  (`TauCeti.not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn`). So the
  limit is a `C¹` Floer pair of pants off the finite set `Z`, of energy on `S \ Z` at most
  `A + 2 (B₀ + B₁ + B_∞)`. This is
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants`.
* **The orbits at the ends.** The pair-of-pants data are `H_q(t) dt` beyond the height `2` on each
  end, where the pair-of-pants structure is the end structure `J_q(t)`. A `C¹` finite-energy Floer
  solution of these data off finitely many points breaks off a periodic orbit at each end (the
  theorem
`Compatible.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants`
  in the namespace `TauCeti.SmoothTwoForm`, from
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`): there are an orbit `y_q` of
  `H_q` and heights `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))` converge to `y_q`.
  For the limit at the long-neck end this is
`exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_cappedComparison_pairOfPants`.
* **Convergence along the whole ends.** For `C⁴` Hamiltonians, `C³` end structures and
  nondegenerate orbits, the `C¹` limit is `C³` off `Z` by elliptic regularity, and the end loops
  converge, as `s → ∞`, to a single orbit along each whole end
  (`Compatible.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants`
  in the namespace `TauCeti.SmoothTwoForm`, from
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed`). For the limit at the long-neck end
  this is
  `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants`.
  For `C³` end structures the pair-of-pants structure is `C³` in the charts of `M`
  (`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`).

These are the asymptotic orbits of the pair-of-pants level of the limit configuration. Nothing here
links them to the orbits at which the Floer cylinders that break off along the necks begin; those
cylinders, the PSS planes and the bubbles at the points of `Z` are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants`: a finite-energy
  Floer pair of pants off finitely many points breaks off an orbit at each end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants`: for
  nondegenerate orbits, it converges to a single orbit along each whole end.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for the limit on the pair of pants at the
long-neck end of the capped comparison family:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants`:
  `C¹` convergence off finitely many bubbling points to a Floer pair of pants of finite energy.
* `exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_cappedComparison_pairOfPants`:
  the limit breaks off an orbit at each end.
* `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants`:
  for nondegenerate orbits, the limit converges to a single orbit along each whole end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}

omit [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The pair-of-pants structure, extended off `S`, is the end structure `J q t` beyond the height
`2` on the end `q`, and these end structures are uniformly tame with respect to `e` when the
pair-of-pants structure is uniformly tame over every compact subset of `S`. -/
private theorem exists_eq_pairOfPantsAlmostComplex_and_endChart (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (q : Puncture) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ s t x, 2 ≤ s → J' (endChart q (q.endSign * s, t)) x =
        (J q t).almostComplexStructureAt x) ∧
      ∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        h₀.isNondegenerate.symplecticFormAt x v ((J q t).almostComplexStructureAt x v) := by
  obtain ⟨J', hJ', -, -⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ hJp hJs
  have hJe (s t : ℝ) (x : M) (hs : 2 ≤ s) :
      J' (endChart q (q.endSign * s, t)) x = (J q t).almostComplexStructureAt x := by
    have hmem : endChart q (q.endSign * s, t) ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal (by simp; linarith)
    rw [hJ' _ hmem, h₀.pairOfPantsAlmostComplex_cylindricalEndLift J hJ _ (hJp q)
      (z := equivRealProdCLM.symm (q.endSign * s, t)) (equivRealProdCLM_symm_endChart q _)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hs)]
    simp [Complex.equivRealProdCLM_symm_apply]
  -- The end structures are uniformly tame, since the circles of the end are compact in `S`.
  exact ⟨J', hJ', hJe, h₀.isNondegenerate.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart
    (J := J') (fun D hD hDS ↦ (hJc D hD hDS).imp fun c ⟨hc, h⟩ ↦
      ⟨hc, fun z hz x w ↦ by rw [hJ' z (hDS hz)]; exact h z hz x w⟩) hJe⟩

/-- **A finite-energy Floer pair of pants breaks off a periodic orbit at each end.** Let `σ` be a
two-form on a compact manifold `M` compatible with a smooth almost complex structure `J₀`, let
the end structures `J q t` be tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and
let `H_q` be period-one `C¹` Hamiltonians. Let `e : M → F` be an injective `C¹` map into a
finite-dimensional normed space with injective differential, and over each compact subset of
`S = ℂ ∖ {0, 1}` let the pair-of-pants structure of `J` be uniformly tame with respect to `e`. Let
`Z` be a finite set and `v` a `C¹` map on `S \ Z` solving there the Floer equation of the
pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation H` for the pair-of-pants
structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`, with integrable
energy density. Then for every end `q` there are a `1`-periodic orbit `y` of the Hamiltonian vector
field of `H_q` and heights `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`,
pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
      (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hE : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) (q : Puncture) :
    ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * s n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * s n, t))) atTop (𝓝 (y t)) := by
  -- The pair-of-pants structure, extended off `S`, is the end structure beyond the height `2`.
  obtain ⟨J', hJ', hJe, c, hc, hJq⟩ :=
    exists_eq_pairOfPantsAlmostComplex_and_endChart h₀ J hJ hJp hJs hJc q
  -- Beyond the height `2` the datum is `H_q(t) dt`, so the limit breaks off an orbit there.
  obtain ⟨y, hy, -, h⟩ :=
    h₀.isNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q) (hHs q)
      he isCompact_univ he_inj.injOn (fun x _ ↦ hde x) hv (fun _ _ ↦ mem_univ _) hJe hc
      (fun t x _ w ↦ hJq t x w) (fun y hy ↦ by rw [hJ' y hy.1]; exact hfloer y hy)
      hE.lintegral_lt_top.ne
  exact ⟨y, hy, h⟩

/-- **A finite-energy Floer pair of pants converges along each whole end.** Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants`, on a closed
boundaryless manifold `M`, with end structures `J q t` jointly `C³` on `ℝ × M`, Hamiltonians `H_q`
of class `C⁴`, and an end `q` at which every `1`-periodic orbit of `H_q` is
nondegenerate, the loops `t ↦ v(φ_q(±s, t))` converge, as `s → ∞`, to a single `1`-periodic orbit
`y` of the Hamiltonian vector field of `H_q`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants
    [I.Boundaryless] (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (q : Puncture)
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
      (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        v y).toLinearMap)
    (hE : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  have hω := h₀.isNondegenerate
  -- The pair-of-pants structure, extended off `S`, is the end structure beyond the height `2`, and
  -- it is `C³` in the charts of `M` on `S`.
  obtain ⟨J', hJ', hJe, c, hc, hJq⟩ := exists_eq_pairOfPantsAlmostComplex_and_endChart h₀ J hJ hJp
    (fun q ↦ (hJs q).of_le (by norm_num)) hJc q
  have hJ'3 (α : M) : ContDiffOn ℝ 3 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ hJp hJs hJ' α
  have hSZ (α : M) : (thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target ⊆
      thricePuncturedSphereReal ×ˢ (extChartAt I α).target := prod_mono sdiff_subset subset_rfl
  -- The components of the pair-of-pants perturbation are `C⁴` on `S × M`, so their Hamiltonian
  -- vector fields are `C³` in the charts of `M`.
  have hX (w : ℂ) (α : M) : ContDiffOn ℝ 3 (σ.hamiltonianVectorFieldInChartAt α
      fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 3)
      (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w) α).mono (hSZ α)
  -- Beyond the height `2` the datum is `H_q(t) dt`, so the limit converges along the end.
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset q
    (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q)
    ((hHs q).of_le (by norm_num)) hJe
    (contDiffOn_almostComplexInChartAt_of_endChart (n := 2)
      (fun α ↦ (hJ'3 α).of_le (by norm_num)) hJe)
    he he_inj hde hc (fun t x w ↦ hJq t x w) hnd (fun α ↦ (hJ'3 α).mono (hSZ α)) (hX 1)
    (hX Complex.I) hv (fun y hy ↦ by rw [hJ' y hy.1]; exact hfloer y hy) hE.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.Compatible

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M}
  {H : Puncture → ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {e : M → F}

omit [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **No energy of the comparison family concentrates where the pair-of-pants densities are
bounded.** Let `uₖ` be maps and `Rₖ → ∞` parameters. Near a point `z` of `S` at which the energy
densities of the pair-of-pants data along the `uₖ` are eventually bounded, no energy of the
comparison family concentrates: for no `δ > 0` does every disc about `z` eventually carry
comparison-family energy at least `δ`. -/
private theorem not_forall_eventually_le_setIntegral_ball_cappedComparison {R : ℕ → ℝ}
    {u : ℕ → ℝ × ℝ → M} (hR : Tendsto R atTop atTop) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) {A' : ℝ}
    (hbd : ∀ᶠ k in atTop, ∀ w ∈ N, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) w ≤ A')
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ ε > 0, ∀ᶠ k in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k) y := by
  -- A truncation `S_T` contains a neighbourhood of `z`, on which the two densities agree once
  -- `2 ≤ R` and `T ≤ R + 1`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (C := {equivRealProdCLM.symm z})
    isCompact_singleton (singleton_subset_iff.2 hz)
  intro hconc
  refine not_forall_eventually_le_setIntegral_ball_of_eventually_eqOn (μ := volume) (Ω := univ)
    (e := fun k ↦ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I) (u k))
    hδ (by rw [Measure.volume_eq_prod]; exact measure_singleton z)
    ⟨1, one_pos, measure_ball_lt_top.ne⟩
    (inter_mem hN ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl)))
    (((hR.eventually_ge_atTop 2).and (hR.eventually_ge_atTop T)).mono fun k hk y hy ↦
      ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation hk.1
        (by linarith [hk.2]) (interior_subset hy.2) _)
    (hbd.mono fun k hk y hy ↦ hk y hy.1) (by simpa only [inter_univ] using hconc)

variable [I.Boundaryless] [CompactSpace M]

/-- **At the long-neck end of the capped comparison family, the limit on the whole pair of pants is
a `C¹` Floer pair of pants of finite energy off finitely many bubbling points.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be
period-one `ω`-tame end structures which are `C²` on `ℝ × M`, and let `H_q` be period-one `C³`
Hamiltonians with `|H_q| ≤ B_q`. Let `e : M → F` be an injective `C¹` map into a normed space, such
as the Whitney embedding, and over each compact subset of `S` let the pair-of-pants structure be
uniformly tame with respect to `e` and the pushforwards through `e` of the Hamiltonian vector fields
of the two components of the pair-of-pants perturbation be bounded. There is a threshold `δ > 0`
with the following property. Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the
three-pole sphere into `M` solving the Floer equation of the comparison family `K_{Rₖ}`, `J_{Rₖ}`,
with integrable symplectic area density and area `∫ uₖ^* ω ≤ A`, at parameters `Rₖ → ∞`. Then there
are a subsequence `φ`, a finite set `Z ⊆ S` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)` and a map `v`
such that along `φ`

* every disc about a point of `Z` eventually carries comparison-family energy at least `δ`;
* the energy densities of the pair-of-pants perturbation along the solutions are eventually bounded
  near every point of `S \ Z`;
* `v` is `C¹` on `S \ Z`, and the solutions converge to `v` there, locally uniformly after applying
  `e`, pointwise in `M`, and in `C¹`: in the chart at every `α ∈ M`, the derivatives of the
  coordinate expressions converge locally uniformly where `v` lies in the source of the chart;
* `v` solves on `S \ Z` the Floer equation of the pair-of-pants perturbation
  `TauCeti.Floer.pairOfPantsPerturbation H` for the pair-of-pants structure
  `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`;
* the energy density of `v` for these data is integrable on `S \ Z`, with energy there at most
  `A + 2 (B₀ + B₁ + B_∞)`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + 2 * ∑ q, B q := by
  obtain ⟨δ, hδ, hfin⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_pairOfPants
      hω h₀ hJ hJp hJs hH hHs hB he he_inj
  refine ⟨δ, hδ, fun R u A hR hu hfl hA harea ↦ ?_⟩
  -- Discard the finitely many solutions with `Rₖ < 2`, as the `C¹` theorem requires.
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 2)
  set R' : ℕ → ℝ := fun k ↦ R (k + N₁)
  set u' : ℕ → ℝ × ℝ → M := fun k ↦ u (k + N₁)
  have hR' : Tendsto R' atTop atTop := hR.comp (tendsto_add_atTop_nat N₁)
  -- A subsequence converging off a finite set `Z` of bubbling points.
  obtain ⟨φ, Z, -, hφ, hZS, hcard, hconc, hbd, -, -, -⟩ :=
    hfin hR' (fun k ↦ (hu _).of_le (by norm_cast)) (fun k ↦ hfl _) (fun k ↦ hA _)
      (fun k ↦ harea _)
  -- A further subsequence converging in `C¹` off a locally finite set `Z'`, with the energy bound.
  have hRφ : Tendsto (fun k ↦ R' (φ k)) atTop atTop := hR'.comp hφ.tendsto_atTop
  obtain ⟨ψ, Z', v, hψ, hZ'S, -, hconc', -, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_cappedComparison_longNeck hω h₀ hJ
      hJp hJs hH hHs hB (fun x ↦ he.mdifferentiableAt one_ne_zero) he_inj hJc hL
      (R := fun k ↦ R' (φ k)) (u := fun k ↦ u' (φ k))
      (fun k ↦ hN₁ _ (Nat.le_add_left _ _)) hRφ (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hA _)
      (fun k ↦ harea _)
  -- The bubbling points of the second subsequence are bubbling points of the first.
  have hZ'Z : Z' ⊆ ↑Z := fun z hz ↦ by
    by_contra hzZ
    obtain ⟨N, hN, A', hA'⟩ := hbd z ⟨hZ'S hz, hzZ⟩
    obtain ⟨δ', hδ', h⟩ := hconc' z hz
    exact not_forall_eventually_le_setIntegral_ball_cappedComparison
      (hRφ.comp hψ.tendsto_atTop) (hZ'S hz) hN (hψ.tendsto_atTop.eventually hA') hδ' h
  have hsub : thricePuncturedSphereReal \ ↑Z ⊆ thricePuncturedSphereReal \ Z' :=
    sdiff_subset_sdiff_right hZ'Z
  -- The limit has nonnegative energy density on `S \ Z'`, so its energy only drops on `S \ Z`.
  have hv0 : ∀ y ∈ thricePuncturedSphereReal \ Z', 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y :=
    fun y hy ↦ floerEnergyDensity_nonneg hω
      (hω.tames_iff.1 (h₀.tames_pairOfPantsAlmostComplex J hJ _) _) (hvfl y hy)
  have hS'm : MeasurableSet (thricePuncturedSphereReal \ Z') :=
    isOpen_thricePuncturedSphereReal.measurableSet.diff (Z.finite_toSet.subset hZ'Z).measurableSet
  refine ⟨fun n ↦ φ (ψ n) + N₁, Z, v, fun _ _ h ↦ Nat.add_lt_add_right (hφ (hψ h)) N₁, hZS, hcard,
    fun z hz ε hε ↦ hψ.tendsto_atTop.eventually (hconc z hz ε hε),
    fun y hy ↦ (hbd y hy).imp fun N ⟨hN, A', hA'⟩ ↦ ⟨hN, A', hψ.tendsto_atTop.eventually hA'⟩,
    hvC1.mono hsub, hlim.mono hsub, fun y hy ↦ hpt y (hsub hy),
    fun α ↦ (hdconv α).mono (inter_subset_inter_left _ hsub),
    fun y hy ↦ hvfl y (hsub hy), hvint.mono_set hsub,
    (setIntegral_mono_set hvint (ae_restrict_of_forall_mem hS'm hv0)
      hsub.eventuallySubset).trans hvE⟩

/-- **At the long-neck end of the capped comparison family, the limit on the whole pair of pants
breaks off a periodic orbit at each end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants`, and
for `e` with injective differential into a finite-dimensional normed space, there is a threshold
`δ > 0` such that every sequence of solutions as there has a subsequence with all the conclusions
of that theorem, whose limit `v` on `S \ Z` also breaks off a `1`-periodic orbit of `H_q` at each
end `q`: there are heights `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to the
orbit, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_endChart_off_finset_cappedComparison_pairOfPants
    [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + 2 * ∑ q, B q ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
            TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * s n, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * s n, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants
      hω h₀ hJ hJp hJs hH hHs hB he he_inj hJc hL
  refine ⟨δ, hδ, fun R u A hR hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h hR hu hfl hA harea
  exact ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE,
    h₀.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants J hJ hJp hJs hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he he_inj hde hJc hvC1 hvfl hvint⟩

/-- **At the long-neck end of the capped comparison family, the limit on the whole pair of pants
converges to an orbit along each whole end.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants`, with
end structures `J_q(t)` jointly `C³` on `ℝ × M`, Hamiltonians `H_q` of class `C⁴`, every
`1`-periodic orbit of every `H_q` nondegenerate, and `e` with injective differential into a
finite-dimensional normed space, there is a threshold `δ > 0` such that every sequence of solutions
as there has a subsequence with all the conclusions of that theorem, whose limit `v` on `S \ Z` also
converges along each whole end to a single orbit: for every end `q` there is a `1`-periodic orbit
`y` of the Hamiltonian vector field of `H_q` such that the loops `t ↦ v(φ_q(±s, t))` converge to
`y` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

So the pair-of-pants level of the limit configuration at the long-neck end has well-defined
asymptotic orbits at its three ends, independent of any sequence of heights. -/
theorem
    exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_cappedComparison_pairOfPants
    [FiniteDimensional ℝ F]
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ ↑Z, IsComplexLinearMap
          (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J hJ
            ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y ≤
            A + 2 * ∑ q, B q ∧
        ∀ q, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_pairOfPants
      hω h₀ hJ hJp (fun q ↦ (hJs q).of_le (by norm_num)) hH (fun q ↦ (hHs q).of_le (by norm_num))
      hB he he_inj hJc hL
  refine ⟨δ, hδ, fun R u A hR hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h hR hu hfl hA harea
  exact ⟨φ, Z, v, hφ, hZS, hcard, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE,
    fun q ↦ h₀.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants J
      hJ hJp hJs hH hHs q (hnd q) he he_inj hde hJc hvC1 hvfl hvint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
