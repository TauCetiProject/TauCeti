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

The same two statements hold for the pair-of-pants perturbation and any structures `J` on `S` which,
read in the positive end charts beyond the height `2`, are end structures `J_q(±t)` and are
uniformly tame over compact subsets of `S`. Such structures arise as limits of the structures of
families of Floer data that agree with `J` on growing truncations of `S`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPants`: a finite-energy
  Floer pair of pants off finitely many points breaks off an orbit at each end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPants`: for
  nondegenerate orbits, it converges to a single orbit along each whole end.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, for structures cylindrical on the ends:

* `exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation`: a
  finite-energy Floer pair of pants off finitely many points breaks off an orbit at each end.
* `exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPantsPerturbation`:
  for nondegenerate orbits, it converges to a single orbit along each whole end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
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
  obtain ⟨J', hJ', hJe, c, hc, hJq⟩ :=
    exists_eq_pairOfPantsAlmostComplex_and_endChart h₀ J hJ hJp hJs hJc q
  -- Beyond the height `2` the datum is `H_q(t) dt`, so the limit breaks off an orbit there.
  obtain ⟨y, hy, -, h⟩ :=
    h₀.isNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset q
      (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hH hHs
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

namespace TauCeti.Floer

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M]

/-- A family of structures which is the end structure `J_q(±t)` in the positive end chart beyond
`T₀` is `J_q(t)` along the end `q` beyond `T₀`, read in the end chart `φ_q(±s, t)`. -/
theorem apply_endChart_apply_eq_almostComplexStructureAt
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → SmoothAlmostComplexStructure I M} {q : Puncture} {T₀ : ℝ}
    (hJ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq (q.endSign * ζ.2)).almostComplexStructureAt)
    (s t : ℝ) (x : M) (hs : T₀ ≤ s) :
    J (endChart q (q.endSign * s, t)) x = (Jq t).almostComplexStructureAt x :=
  congrFun (apply_endChart_eq_of_positiveEndChart
    (Jq := fun t ↦ (Jq t).almostComplexStructureAt) hJ hs t) x

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Puncture → ℝ → M → ℝ} {ω : SmoothTwoForm I M} {e : M → F}

/-- **A finite-energy Floer pair of pants for structures cylindrical on the ends breaks off a
periodic orbit at each end.** Let `v` be a `C¹` solution on `S \ Z`, `Z` finite, of the Floer
equation of the pair-of-pants perturbation of period-one `C³` Hamiltonians `H` for structures `J`,
of finite energy there. Suppose that `J` is uniformly tame on compact subsets of `S` with respect
to a `C¹` injective map `e : M → F` with injective differential into a finite-dimensional normed
space, and that beyond the height `2` of each end `r`, read in its positive end chart, `J` is an
end structure `J_r(±t)`. Then at each end `r` there are a `1`-periodic orbit `y` of `H r` and
heights `s_n → ∞` such that the loops `t ↦ v(φ_r(±s_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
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
  have hJe := apply_endChart_apply_eq_almostComplexStructureAt (hJend r)
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  obtain ⟨y, hy, -, hys⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_finset r (T₀ := 2)
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH r)
      ((hHs r).of_le (by norm_num)) he isCompact_univ he_inj.injOn (fun x _ ↦ hde x) hvC1
      (fun _ _ ↦ mem_univ _) hJe hc (fun t x _ w ↦ hJqc t x w) hvfl hvint.lintegral_lt_top.ne
  exact ⟨y, hy, hys⟩

/-- **A finite-energy Floer pair of pants for structures cylindrical on the ends converges along
each whole end.** Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_pairOfPantsPerturbation`, on a
closed boundaryless manifold `M`, with `C⁴` Hamiltonians `H`, structures `J` that are `C³` in the
chart at every point of `M` over `S`, and every `1`-periodic orbit of every `H r` nondegenerate,
the loops `t ↦ v(φ_r(±s, t))` converge, as `s → ∞`, to a single `1`-periodic orbit of `H r` at
each end `r`, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_pairOfPantsPerturbation
    [I.Boundaryless] (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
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
  -- Beyond the height `2` on the end `r` the structure is the end structure, uniformly tame since
  -- the circles of the end are compact in `S`, and the datum is `H r (t) dt`.
  have hJe := apply_endChart_apply_eq_almostComplexStructureAt (hJend r)
  obtain ⟨c, hc, hJqc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_endChart hJc hJe
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset r
    (T₀ := 2) (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH r)
    ((hHs r).of_le (by norm_num)) hJe
    (contDiffOn_almostComplexInChartAt_of_endChart (n := 2) (fun α ↦ (hJ α).of_le (by norm_num))
      hJe)
    he he_inj hde hc (fun t x w ↦ hJqc t x w) (hnd r) (fun α ↦ (hJ α).mono (hSZ α)) (hX 1)
    (hX Complex.I) hvC1 hvfl hvint.lintegral_lt_top.ne

end TauCeti.SmoothTwoForm.IsNondegenerate
