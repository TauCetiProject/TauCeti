/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed

/-!
# Asymptotic orbits of finite-energy Floer pairs of pants for the pair-of-pants data

Let `σ` be a two-form on a compact manifold `M` compatible with a smooth almost complex structure
`J₀`, let `J q t` be period-one `σ`-tame end structures and `H_q` period-one Hamiltonians. The
pair-of-pants data on `S = ℂ ∖ {0, 1}` are the perturbation
`TauCeti.Floer.pairOfPantsPerturbation H` and the structure
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`; beyond the height `2` on each
end `q` they are `H_q(t) dt` and the end structure `J q t`. This file shows that a `C¹`
finite-energy Floer solution of these data off finitely many points has asymptotic orbits at its
ends, whatever family of Floer data it arises as a limit of.

* **Orbits along a sequence of heights.** At each end `q` there are an orbit `y_q` of `H_q` and
  heights `s_n → ∞` such that the end loops `t ↦ v(φ_q(±s_n, t))` converge to `y_q`, from
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset`.
* **Convergence along the whole ends.** For `C⁴` Hamiltonians, `C³` end structures and
  nondegenerate orbits of `H_q`, the end loops converge, as `s → ∞`, to a single orbit along the
  whole end `q`, from
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset` in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed`. For `C³` end structures the
  pair-of-pants structure is `C³` in the charts of `M`
  (`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`).

Both statements are first proved, one end `q` at a time, for the pair-of-pants perturbation and any
structures `J` on `S` which, read in the positive end chart of `q` beyond the height `2`, are end
structures `J_q(±t)` and are uniformly tame over compact subsets of `S`. Such structures arise as
limits of the structures of families of Floer data that agree with `J` on growing truncations of
`S`. The statements for the pair-of-pants structure are the special case of its extension off `S`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for structures cylindrical at an end:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation`: a
  finite-energy Floer pair of pants off finitely many points breaks off an orbit at the end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPantsPerturbation`:
  for nondegenerate orbits, it converges to a single orbit along the whole end.

In the namespace `TauCeti.SmoothTwoForm.Compatible`, for the pair-of-pants structure:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants`: a finite-energy
  Floer pair of pants off finitely many points breaks off an orbit at each end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants`: for
  nondegenerate orbits, it converges to a single orbit along each whole end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ} {ω : SmoothTwoForm I M} {e : M → F}

/-- **A finite-energy Floer pair of pants for structures cylindrical at an end breaks off a
periodic orbit there.** Let `v` be a `C¹` solution on `S \ Z`, `Z` finite, of the Floer equation of
the pair-of-pants perturbation of Hamiltonians `H` for structures `J`, of finite energy there.
Suppose that `J` is uniformly tame on compact subsets of `S` with respect to a `C¹` injective map
`e : M → F` with injective differential into a finite-dimensional normed space, and that at the end
`r` the Hamiltonian `H r` is `C¹` of period one and, beyond the height `2` and read in the positive
end chart, `J` is an end structure `J_r(±t)`. Then there are a `1`-periodic orbit `y` of `H r` and
heights `s_n → ∞` such that the loops `t ↦ v(φ_r(±s_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (r : Puncture) (hH : Periodic (H r) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq (r.endSign * ζ.2)).almostComplexStructureAt)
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
      (thricePuncturedSphereReal \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart r (r.endSign * s n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart r (r.endSign * s n, t))) atTop (𝓝 (y t)) := by
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `H r (t) dt`.
  have hJe (s t : ℝ) (x : M) (hs : 2 ≤ s) :=
    congrFun (apply_endChart_eq_of_positiveEndChart (Jq := fun t ↦ (Jq t).almostComplexStructureAt)
      hJend hs t) x
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  obtain ⟨y, hy, -, hys⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset r (T₀ := 2)
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH hHs he isCompact_univ
      he_inj.injOn (fun x _ ↦ hde x) hvC1 (fun _ _ ↦ mem_univ _) hJe hc (fun t x _ w ↦ hJqc t x w)
      hvfl hvint.lintegral_lt_top.ne
  exact ⟨y, hy, hys⟩

/-- **A finite-energy Floer pair of pants for structures cylindrical at an end converges along the
whole end.** Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation`, on a
closed boundaryless manifold `M`, with `C⁴` period-one Hamiltonians `H`, structures `J` that are
`C³` in the chart at every point of `M` over `S`, and every `1`-periodic orbit of `H r`
nondegenerate, the loops `t ↦ v(φ_r(±s, t))` converge, as `s → ∞`, to a single `1`-periodic orbit
of `H r`, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPantsPerturbation
    [I.Boundaryless] (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q))) (r : Puncture)
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H r t)) 0 1) (y 0))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq (r.endSign * ζ.2)).almostComplexStructureAt)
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
      (thricePuncturedSphereReal \ ↑Z)) :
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
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `H r (t) dt`.
  have hJe (s t : ℝ) (x : M) (hs : 2 ≤ s) :=
    congrFun (apply_endChart_eq_of_positiveEndChart (Jq := fun t ↦ (Jq t).almostComplexStructureAt)
      hJend hs t) x
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset r
    (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH r)
    ((hHs r).of_le (by norm_num)) hJe
    (contDiffOn_almostComplexInChartAt_of_endChart (n := 2) (fun α ↦ (hJ α).of_le (by norm_num))
      hJe)
    he he_inj hde hc (fun t x w ↦ hJqc t x w) hnd (fun α ↦ (hJ α).mono (hSZ α)) (hX 1)
    (hX Complex.I) hvC1 hvfl hvint.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}

omit [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The pair-of-pants structure, extended off `S`, is the end structure `J q (±t)` beyond the height
`2` in the positive end chart of each end `q`, and it is uniformly tame with respect to `e` over
every compact subset of `S` when the pair-of-pants structure is. -/
private theorem exists_eq_pairOfPantsAlmostComplex_and_positiveEndChart (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v)) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J hJ
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
        J' (positiveEndChart q ζ) = (J q (q.endSign * ζ.2)).almostComplexStructureAt) ∧
      ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v (J' z x v) := by
  obtain ⟨J', hJ', -, -⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ hJp hJs
  have hJe (q : Puncture) (s t : ℝ) (x : M) (hs : 2 ≤ s) :
      J' (endChart q (q.endSign * s, t)) x = (J q t).almostComplexStructureAt x := by
    have hmem : endChart q (q.endSign * s, t) ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal (by simp; linarith)
    rw [hJ' _ hmem, h₀.pairOfPantsAlmostComplex_cylindricalEndLift J hJ _ (hJp q)
      (z := equivRealProdCLM.symm (q.endSign * s, t)) (equivRealProdCLM_symm_endChart q _)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hs)]
    simp [Complex.equivRealProdCLM_symm_apply]
  refine ⟨J', hJ', fun q ζ hζ ↦ funext fun x ↦ ?_, fun C hC hCS ↦ (hJc C hC hCS).imp
    fun c ⟨hc, h⟩ ↦ ⟨hc, fun z hz x w ↦ by rw [hJ' z (hCS hz)]; exact h z hz x w⟩⟩
  have := hJe q ζ.1 (q.endSign * ζ.2) x hζ
  rwa [endChart_eq_positiveEndChart, endSign_mul_endSign_mul] at this

/-- **A finite-energy Floer pair of pants breaks off a periodic orbit at each end.** Let `σ` be a
two-form on a compact manifold `M` compatible with a smooth almost complex structure `J₀`, let
the end structures `J q t` be tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and
at an end `q` let `H_q` be a period-one `C¹` Hamiltonian. Let `e : M → F` be an injective `C¹` map
into a finite-dimensional normed space with injective differential, and over each compact subset of
`S = ℂ ∖ {0, 1}` let the pair-of-pants structure of `J` be uniformly tame with respect to `e`. Let
`Z` be a finite set and `v` a `C¹` map on `S \ Z` solving there the Floer equation of the
pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation H` for the pair-of-pants
structure `TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J hJ`, with integrable
energy density. Then there are a `1`-periodic orbit `y` of the Hamiltonian vector field of `H_q`
and heights `s_n → ∞` such that the loops `t ↦ v(φ_q(±s_n, t))` converge to `y`, pointwise in `M`
and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) (q : Puncture)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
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
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart q (q.endSign * s n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart q (q.endSign * s n, t))) atTop (𝓝 (y t)) := by
  -- The pair-of-pants structure, extended off `S`, is the end structure beyond the height `2`.
  obtain ⟨J', hJ', hJend, hJ'c⟩ :=
    exists_eq_pairOfPantsAlmostComplex_and_positiveEndChart h₀ J hJ hJp hJs hJc
  have hω := h₀.isNondegenerate
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation
    q hH hHs (hJend q) he he_inj hde hJ'c hv (fun y hy ↦ by rw [hJ' y hy.1]; exact hfloer y hy) hE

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
  -- The pair-of-pants structure, extended off `S`, is the end structure beyond the height `2`, and
  -- it is `C³` in the charts of `M` on `S`.
  obtain ⟨J', hJ', hJend, hJ'c⟩ := exists_eq_pairOfPantsAlmostComplex_and_positiveEndChart h₀ J hJ
    hJp (fun q ↦ (hJs q).of_le (by norm_num)) hJc
  have hω := h₀.isNondegenerate
  exact
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPantsPerturbation
      hH hHs q hnd
      (fun α ↦ h₀.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex hJ hJp hJs hJ' α)
      (hJend q) he he_inj hde hJ'c hv (fun y hy ↦ by rw [hJ' y hy.1]; exact hfloer y hy) hE

end TauCeti.SmoothTwoForm.Compatible
