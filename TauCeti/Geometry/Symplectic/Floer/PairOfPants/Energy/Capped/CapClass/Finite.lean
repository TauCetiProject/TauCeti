/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capped
import TauCeti.Geometry.Symplectic.Floer.Cap.ThreePoleSphere.Finite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped.FormIntegral

/-!
# Finitely many classes of the comparison family below every area level

The comparison between the pair-of-pants product and the quantum product counts, over all parameters
`R ≥ 0` at once, the solutions of the comparison family
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R` on the three-pole sphere. They are counted by
their class `TauCeti.Floer.threePoleSphereClass` in the spherical period group, relative to the
trivial caps at the three poles. This file proves the support property of these counts in a closed
manifold `M`.

* Solutions of bounded symplectic area, for arbitrary parameters `R ≥ 0`, represent only finitely
  many classes
  (`TauCeti.SmoothTwoForm.Compatible.finite_range_threePoleSphereClass_of_cappedComparison`).
* When `ω` is closed, only finitely many classes of area less than `L` are represented, for every
  `L` (`finite_setOf_threePoleSphereClass_area_lt_of_cappedComparison` in the same namespace). So a
  coefficient function that vanishes on the classes without a solution has finite support below
  every area level, as an element of a Novikov ring must.

The parameters form a noncompact set: as `R → ∞` the sphere stretches along three necks and breaks
into a pair of pants and three Piunikhin–Salamon–Schwarz planes. Finiteness over a compact window of
parameters would leave open that new classes appear as the necks grow. The integrals of the closed
two-forms on `M` over the solutions are however bounded independently of `R`
(`TauCeti.SmoothTwoForm.Compatible.exists_forall_integrable_and_norm_integral_le_cappedComparison`),
and only finitely many classes have such integrals
(`TauCeti.Floer.finite_range_threePoleSphereClass_of_forall_norm_integral_le`).

The period group is not assumed to be discrete: the areas of the spherical classes may be dense in
`ℝ`, and then a bound on the area and the Chern number of a class does not restrict it to a finite
set.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup CategoryTheory Bundle
open scoped Topology _root_.Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer TauCeti.ThricePuncturedSphere TauCeti.Complex

-- De Rham's theorem is available for model spaces in `Type`.
variable {E G : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {R : ι → ℝ} {u : ι → ℝ × ℝ → M} {y : ι → M}

/-- **Solutions of the comparison family of bounded area represent finitely many classes.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, compatible with `J₀` and taming the period-one
`C²` end structures `J_q(t)`, and let `H_q` be period-one `C³` Hamiltonians with isolated
one-periodic orbits. Let `u_i` be smooth solutions of the Floer equation `(du - X_{K_R})^{0,1} = 0`
of the comparison family for parameters `R = R_i ≥ 0`, on the plane chart of the three-pole sphere,
which are `C¹` at the pole `∞` with value `y_i`, with integrable symplectic area density and area `∫
u_i^* ω ≤ A`. Then only finitely many elements of the spherical period group are classes of some
`u_i` relative to the trivial caps at its poles.

The parameters `R_i` may be unbounded. The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the
period group are arbitrary; in particular the periods of `a` may be dense, and `ω` need not be
closed. -/
theorem finite_range_threePoleSphereClass_of_cappedComparison (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i))
    (hy : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1
      (update (fun w ↦ u i (realChart (·⁻¹) w)) 0 (y i)) 0)
    (hfloer : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R i)
        (Complex.equivRealProdCLM.symm z)).almostComplexStructureAt (u i z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R i) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R i) (Complex.equivRealProdCLM.symm z) x
          Complex.I) (u i) z).toLinearMap)
    (hint : ∀ i, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u i z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineImag) : ℝ))
    {A : ℝ} (hA : ∀ i, ∫ z, (SmoothBundleForm.eval₂ ω (u i z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineImag) : ℝ) ≤ A) :
    (range fun i ↦ threePoleSphereClass a c (hu i).continuous
      (tendsto_cocompact_of_continuousAt_update_realChart_inv (hy i).continuousAt)).Finite := by
  -- Every closed two-form has bounded integrals over the solutions, uniformly in the neck length.
  choose C hC using fun φ : closedForms I M 2 ↦
    h₀.exists_forall_integrable_and_norm_integral_le_cappedComparison hJ hJp hJs hH hHs
      (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) hiso A
  have h (φ : closedForms I M 2) (i : ι) :=
    hC φ (hR i) ((hu i).of_le (by simp)) (hfloer i) (hint i) (hA i)
  exact finite_range_threePoleSphereClass_of_forall_norm_integral_le hu hy (fun φ i ↦ (h φ i).1) C
    fun φ i ↦ (h φ i).2

/-- **Finitely many classes of the comparison family below every area level.** Let `ω` be a closed
nondegenerate two-form on a closed manifold `M`, and `a` a homomorphism on `H₂(M; ℤ)` which is the
integral of `ω` on spherical classes. Let `u_i` be solutions of the comparison family for parameters
`R_i ≥ 0` as in `finite_range_threePoleSphereClass_of_cappedComparison`, with integrable symplectic
area densities. Then for every `L` only finitely many classes of area less than `L` in the spherical
period group are represented by some `u_i`.

No bound on the areas, the energies or the parameters `R_i` is assumed, and the areas of the
spherical classes may be dense in `ℝ`. For coefficients `n(κ)` that count the solutions over all
`R ≥ 0` in the class `κ` this says that only finitely many `κ` of area less than `L` have
`n(κ) ≠ 0`. -/
theorem finite_setOf_threePoleSphereClass_area_lt_of_cappedComparison
    {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0} (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hiso : ∀ q, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        x' 0 = p → x' = x)
    (hR : ∀ i, 0 ≤ R i) (hu : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) (u i))
    (hy : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1
      (update (fun w ↦ u i (realChart (·⁻¹) w)) 0 (y i)) 0)
    (hfloer : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R i)
        (Complex.equivRealProdCLM.symm z)).almostComplexStructureAt (u i z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R i) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R i) (Complex.equivRealProdCLM.symm z) x
          Complex.I) (u i) z).toLinearMap)
    (hint : ∀ i, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u i z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u i) z stdComplexLineImag) : ℝ))
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b) (L : ℝ) :
    {κ : SphericalPeriodGroup a c | (∃ i, threePoleSphereClass a c (hu i).continuous
        (tendsto_cocompact_of_continuousAt_update_realChart_inv (hy i).continuousAt) = κ) ∧
      PeriodGroup.area _ _ κ < L}.Finite := by
  -- The area of the class of `u_i` is its symplectic area.
  have harea (i : ι) := area_threePoleSphereClass_eq_integral_eval₂ (c := c) (hu i) (hy i) (hint i)
    (ha _) (ha _) (ha _) (exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff (hu i) _)
    (exists_isSmoothBasedCap_pairOfPantsInputLoop_of_contMDiff (hu i) _)
  refine (h₀.finite_range_threePoleSphereClass_of_cappedComparison
    (ι := {i // PeriodGroup.area _ _ (threePoleSphereClass a c (hu i).continuous
      (tendsto_cocompact_of_continuousAt_update_realChart_inv (hy i).continuousAt)) < L})
    hJ hJp hJs hH hHs hiso (fun i ↦ hR i) (fun i ↦ hu i) (fun i ↦ hy i) (fun i ↦ hfloer i)
    (fun i ↦ hint i) (A := L) fun i ↦ (harea i).ge.trans i.property.le).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨⟨i, hi⟩, rfl⟩

end TauCeti.SmoothTwoForm.Compatible
