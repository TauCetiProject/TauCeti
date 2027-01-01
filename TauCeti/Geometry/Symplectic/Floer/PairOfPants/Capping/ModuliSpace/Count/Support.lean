/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.CapClass.Finite
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The classes of the solutions of the capping family in a closed symplectic manifold

Let `(M, σ)` be a closed symplectic manifold and `H_r` Hamiltonians at the three ends of the pair of
pants, with nondegenerate one-periodic orbits. The capping family plumbs the negative plane with
Hamiltonian `H_1` into the input end `1`, along necks of length `L > 4`. This file proves that the
solutions of all its members together represent only finitely many classes
(`TauCeti.SmoothTwoForm.IsFloerPuncturedSphere.cappingClass`) of area less than a given `Λ`. This
makes the counts of rigid pairs `(L, u)` a series in the completed coefficient ring of Floer
homology.

The set `(4, ∞)` of neck lengths is not compact, and as `L → ∞` the solutions break along the neck.
The finiteness is nevertheless uniform in `L`: the integrated curvatures of the data are bounded by
a constant which does not depend on `L`, so a bound for the area of a class bounds the energy of the
solutions which represent it, and solutions of bounded energy have bounded integrals of all closed
two-forms, uniformly in `L`. No monotonicity is assumed.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le`: solutions of bounded energy
  represent finitely many classes.
* `finite_setOf_cappingClass_eq_and_area_lt`: finitely many classes below every area level.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the finiteness condition for the coefficients of
  Floer homology.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja Jb : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jr : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1}

omit [CompactSpace M] [T2Space M] in
/-- A solution of the capping family is smooth on the pair of pants, and a bound on its energy over
the capped plane bounds its energy over the pair of pants. -/
private theorem contMDiffOn_and_lintegral_le_of_capping (hω : σ.IsNondegenerate)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hω J Ja Jb Jr T₀) {L : ℝ} (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
      (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u)
    {E₀ : ℝ} (hE : ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
        (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (σ.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
          (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ := by
  refine ⟨(hu.contMDiffOn hω (fun z hz ↦ contMDiffAt_plumbedPerturbation_single_inf_one_apply hH
    hHs hL (hz ())) (hJ.contDiffOn hL)).mono thricePuncturedSphereReal_subset_movingEndsDomain_zero,
    ?_⟩
  -- The capped plane is the pair of pants up to a null set.
  rw [← setLIntegral_congr movingEndsDomain_zero_ae_eq_thricePuncturedSphereReal]
  exact hω.floerEnergyDensity_nonneg_and_nonneg_and_lintegral_le
    (isOpen_movingEndsDomain _).measurableSet
    (K := fun _ ↦ plumbedPerturbation (Pi.single inf (H one)) H one L) (J := fun _ ↦ J L)
    (u := fun _ ↦ u) (fun _ ↦ hJ.tames hL) (fun _ ↦ hu.isComplexLinearMap)
    (fun _ ↦ hu.integrableOn) (fun _ ↦ hE) |>.2.2 0

/-- **Solutions of the capping family of bounded energy represent finitely many classes.** Let `σ`
be a nondegenerate two-form on a closed manifold, not necessarily closed, and let the one-periodic
orbits of the Hamiltonians `H r` be nondegenerate. For contractible orbits `x` and `y` with cap
classes `κ` and `κ'` and every `E₀`, only finitely many classes in the period group are the class of
a solution of the capping family with these orbits and energy at most `E₀`, for all neck lengths
`L > 4` together. The homomorphisms `a` and `ch` that define the cap classes are arbitrary. -/
theorem finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le
    (hω : σ.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hω J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (E₀ : ℝ) :
    {A : SphericalPeriodGroup a ch | ∃ L, 4 < L ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
        (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u),
      hu.cappingClass κ κ' = A ∧
        ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one L
            (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀}.Finite := by
  let ι := {p : ℝ × (ℝ × ℝ → M) // 4 < p.1 ∧ ∃ _ : IsFloerPuncturedSphere σ
      (fun _ : Unit ↦ 0) (fun _ ↦ 1) (plumbedPerturbation (Pi.single inf (H one)) H one p.1)
      (J p.1) (fun _ ↦ x.val) y.val p.2,
    ∫ z in movingEndsDomain fun _ : Unit ↦ 0, σ.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one p.1
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H one)) H one p.1
        (equivRealProdCLM.symm z) x Complex.I) p.2 z ≤ E₀}
  have hL (j : ι) : 4 < j.val.1 := j.property.1
  have hu (j : ι) := j.property.2.choose
  have hE (j : ι) := contMDiffOn_and_lintegral_le_of_capping hω hH hHs hJ (hL j) (hu j)
    j.property.2.choose_spec
  have hlim (j : ι) := (hu j).hasLoopLimit_of_capping (T₀ := j.val.1) (T₁ := max T₀ 1) hω
    (fun z hz ↦ contMDiffAt_plumbedPerturbation_single_inf_one_apply hH hHs (hL j) (hz ()))
    (fun r hr w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne (by decide)
      (by linarith [hL j]) hr (by linarith [hL j]) x)
    hH hHs (hJ.contDiffOn (hL j)) (hJ.tames (hL j))
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_zero (hL j) hs t) x) (Jinf := fun t ↦ Jr inf (-t))
    fun s t x hs ↦ congrFun (hJ.apply_endChart_inf (hL j) hs t) x
  have hcap := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs zero)) x
  have hcap' := exists_isSmoothBasedCap_orbitLoop
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs inf)) y
  obtain ⟨D, hD⟩ := SphericalCapClass.mk_surjective (OrbitCapClass.toSphericalCapClass κ)
  -- The classes are determined by the glued cap classes: the solutions glue the cap `D` of `x` and
  -- the constant caps at their values at `1` to finitely many cap classes of `y`.
  have hfin := hω.finite_range_pantsGlue_plumbedPerturbation_single_inf_of_floer (q := one)
    (a := a) (ch := ch) (L := fun j : ι ↦ j.val.1) (u := fun j : ι ↦ j.val.2) (by decide) hH
    (fun r ↦ (hHs r).of_le (by simp)) (fun α ↦ (hJ.contDiffOn_plane α).continuousOn)
    hJ.tames_plane (fun α ↦ (hJ.contDiffOn_pants α).of_le (by simp))
    (fun _ hz ↦ hJ.tames_pants hz) hJ.eq_pants (fun _ hL w _ ↦ hJ.eq_plane hL w)
    (fun r s t x hs ↦ congrFun (hJ.apply_positiveEndChart r s t hs) x)
    (fun r p hp ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
      ((hHs r).of_le (by simp)) hp (hnd r p hp)) hL (fun j ↦ (hE j).1)
    (fun j z hz ↦ (hu j).isComplexLinearMap z
      (thricePuncturedSphereReal_subset_movingEndsDomain_zero hz)) (fun j ↦ (hE j).2)
    (fun j ↦ (hu j).tendsto_endChart_zero_orbitLoop)
    (fun j ↦ tendsto_comp_endChart_of_continuousAt (hu j).contMDiffAt_endCenter_one.continuousAt)
    (fun j ↦ (hu j).tendsto_output_orbitLoop (x := fun _ ↦ x))
    (fun j ↦ ⟨_, (hlim j).1⟩) (fun j ↦ ⟨_, (hlim j).2.1⟩) (fun j ↦ ⟨_, (hlim j).2.2⟩)
    (fun _ ↦ hcap) (fun _ ↦ ⟨_, isSmoothBasedCap_refl (I := I) _⟩) hcap'
    (fun φ ↦ |RawCap.area (φ.val : RoughForm I M ℝ 2) hcap D|) 0
    (fun _ ↦ D) (fun _ ↦ (isSmoothBasedCap_refl (I := I) _).homotopyClass) (fun _ _ ↦ le_rfl)
    fun φ _ ↦ by
      rw [IsSmoothBasedCap.homotopyClass_refl, RawCap.area_id (φ.val.isSmoothForm.of_le (by simp))
        ((mem_closedForms I _).mp φ.property), abs_zero, Pi.zero_apply]
  refine (hfin.image (· -ᵥ OrbitCapClass.toSphericalCapClass κ')).subset ?_
  rintro _ ⟨L, hL, u, hu', rfl, hE⟩
  refine ⟨_, ⟨⟨(L, u), hL, hu', hE⟩, rfl⟩, ?_⟩
  simp only [hu'.cappingClass_def κ κ', SphericalCapClass.pairOfPantsGlue_def, hD]

/-- **Finitely many classes of the capping family below every area level.** Let `σ` be a symplectic
form on a closed manifold and `a` its integral on spherical classes, and let the one-periodic orbits
of the Hamiltonians `H r` be nondegenerate. For contractible orbits `x` and `y` with cap classes `κ`
and `κ'` and every `Λ`, only finitely many classes of area less than `Λ` in the period group are the
class of a solution of the capping family with these orbits, for all neck lengths `L > 4` together.
The areas of the spherical classes may be dense in `ℝ`. -/
theorem finite_setOf_cappingClass_eq_and_area_lt (hσ : σ.IsSymplectic)
    (ha : ∀ p b, a (hurewiczIntHom M p 1 b) = sphereIntegralHom p hσ₁ hdσ b)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H r)))
    (hJ : IsCappingStructure hσ.isNondegenerate J Ja Jb Jr T₀)
    (hnd : ∀ r, ∀ p ∈ periodicSolutions (fun t ↦ σ.hamiltonianVectorField (H r t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H r t)) 0 1) (p 0))
    (κ : OrbitCapClass a ch x) (κ' : OrbitCapClass a ch y) (Λ : ℝ) :
    {A : SphericalPeriodGroup a ch | (∃ L, 4 < L ∧ ∃ (u : ℝ × ℝ → M)
      (hu : IsFloerPuncturedSphere σ (fun _ : Unit ↦ 0) (fun _ ↦ 1)
        (plumbedPerturbation (Pi.single inf (H one)) H one L) (J L) (fun _ ↦ x.val) y.val u),
      hu.cappingClass κ κ' = A) ∧ PeriodGroup.area _ _ A < Λ}.Finite := by
  choose B hB using fun r ↦ (hH r).exists_bound_of_continuous_uncurry one_ne_zero (hHs r).continuous
  -- By the energy identity a bound for the area is a bound for the energy.
  refine (finite_setOf_cappingClass_eq_and_setIntegral_floerEnergyDensity_le
    hσ.isNondegenerate hH hHs hJ hnd κ κ'
    (CappedOrbit.hamiltonianAction hσ ha (hHs zero) ⟨x, κ⟩ -
      CappedOrbit.hamiltonianAction hσ ha (hHs inf) ⟨y, κ'⟩ + Λ + (B one + ∑ r, B r))).subset ?_
  rintro _ ⟨⟨L, hL, u, hu, rfl⟩, hΛ⟩
  refine ⟨L, hL, u, hu, rfl, ?_⟩
  have h := hu.setIntegral_floerEnergyDensity_plumbedPerturbation_le (T₁ := max T₀ 1) hL hσ ha hH
    hHs (hJ.contDiffOn hL) (hJ.tames hL)
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_zero hL hs t) x) (Jinf := fun t ↦ Jr inf (-t))
    (fun s t x hs ↦ congrFun (hJ.apply_endChart_inf hL hs t) x) hB κ κ'
  linarith

end TauCeti.SmoothTwoForm
