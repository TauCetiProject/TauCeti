/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.ODE.PeriodicOrbitLimit
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.SemiFredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The coefficients of the linearized operator of a Floer pair of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a smooth
perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)` which far out on every end depend only on `t` and `x` and are tamed by `ω` on a
compact set `B`. Suppose that all one-periodic orbits in `B` of the end Hamiltonians are
nondegenerate, and that the suspended Hamiltonian vector fields of the end Hamiltonians are globally
Lipschitz, so that their evolutions are defined.

A Floer pair of pants `v` in `B` (`TauCeti.SymplecticForm.floerPairsOfPants`) converges
exponentially fast in `C¹` to orbits at its ends. This file deduces that the coefficients of its
linearized operator `D_v` are bounded on conformal jets for the cylindrical weight, so that
`TauCeti.SymplecticForm.floerConformalSobolevOperator` is the operator `D_v` on `W^{1,2}_0(S)`. This
is `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn` for
solutions of the Floer equation.

The complex structures `J(z, v z)` along `v` are bounded, and so is their gradient in the
cylindrical metric, since on the ends `J` depends only on `t` and `x` and the derivatives of `v` are
bounded (`TauCeti.Floer.exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq`).
So the coefficients form a Cauchy–Riemann field on `S`
(`TauCeti.ConformalSobolev.IsCauchyRiemannField`), the class of first-order operators whose Fredholm
index on `W^{1,p}_0(S)` does not depend on `p`.

## Main results

* `TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`: the coefficients
  of `D_v` are bounded.
* `TauCeti.SymplecticForm.isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants`: the
  coefficients of `D_v` form a Cauchy–Riemann field.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the linearized operators of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on exponential convergence at nondegenerate orbits.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The linearized operator of a Floer pair of pants has bounded coefficients.** Let `K` be equal
to `H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Then the coefficients of the linearized operator `D_v` of a Floer pair of pants `v` in `B`, with
actions tending to some `a_r` along every end `r`, are essentially bounded on conformal jets for the
cylindrical weight. So `floerConformalSobolevOperator` is the operator `D_v` on `W^{1,2}_0(S)`. -/
theorem memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hnhds {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  choose y _ hy _ hyv _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  obtain ⟨κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants hKH
      hH hB hJet hJeq hL hnd hKs hKt hJ hv hyv
  have hHs (q : Puncture) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  -- Exponential convergence makes the loops converge, with slice defects tending to zero.
  have hend (r : Puncture) :=
    tendstoUniformlyOn_and_sliceDefect_of_norm_sub_le
      (ω.contDiff_hamiltonianVectorField_uncurry (n := 1)
        (contDiff_uncurry_positiveEndHamiltonian (hHs r))).continuous
      (hy r) (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ)
      (hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs r t))
      (hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs r t))
  exact ω.memLp_floerConformalJetCoeff_pairOfPants_of_tendstoUniformlyOn hH hHs
    (fun r ↦ (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt).continuousOn)
    (R₁ := max T₀ 2)
    (fun r ↦ contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
      (hJ.of_le (hle (n := 1))) (hJeq r))
    (fun r ζ hζ ↦ hJeq r ζ ((le_max_left _ _).trans hζ))
    (fun r z _ hz ↦ by
      rw [eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH r) hz]
      exact ⟨rfl, rfl⟩)
    (fun z hz ↦ (hJ.of_le (hle (n := 1))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (hKs.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (hKt.of_le (hle (n := 2))).contDiffAt (hnhds hz _))
    (fun z hz ↦ (contDiffOn_one_of_mem_floerPairsOfPants hv).contDiffAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hz))
    (fun _ z hz _ ↦ isComplexLinearMap_of_mem_floerPairsOfPants hv hz)
    (fun r ↦ (hend r).1) fun r ↦ (hend r).2

/-- **The linearized operator of a Floer pair of pants is a Cauchy–Riemann operator.** Under the
hypotheses of `memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`, the coefficients of the
linearized operator `D_v` of a Floer pair of pants `v` in `B` on conformal jets form a
Cauchy–Riemann field for the cylindrical metric and the complex structures `J(z, v z)`: these are
bounded, with bounded gradient in the metric. -/
theorem isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) :
    IsCauchyRiemannField thricePuncturedSphereReal cylindricalWeight
      (fun z ↦ (J z (v z)).toLinearMap.toContinuousLinearMap)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) := by
  have hv₁ := contDiffOn_one_of_mem_floerPairsOfPants hv
  let Jc : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  have hJ₁ : ContDiffOn ℝ 1 (uncurry Jc) (thricePuncturedSphereReal ×ˢ univ) :=
    hJ.of_le (mod_cast le_top)
  have hbound := exists_forall_norm_le_and_norm_fderiv_le_of_forall_positiveEndChart_eq hJ₁
    (T₀ := T₀) (Ge := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
    (fun r ζ hζ ↦ by simp only [Jc, hJeq r ζ hζ]) hB hv₁ (mapsTo_of_mem_floerPairsOfPants hv)
    fun r ↦ (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r)
      (hH r) hB (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).2
  have hM := MemLp.mono_ac_top (E := V × V × V →L[ℝ] V)
    (memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv)
    (areaMeasure_absolutelyContinuous (ρ := cylindricalWeight))
  exact
    { contDiffOn := hJ₁.comp (contDiffOn_id.prodMk hv₁) fun _ hz ↦ ⟨hz, mem_univ _⟩
      mul_self := fun z _ ↦ (J z (v z)).toContinuousLinearMap_mul_self
      exists_norm_le := hbound
      memLp := hM
      apply_eq := .of_forall fun z b d ↦ by simp [floerConformalJetCoeff_apply] }

end TauCeti.SymplecticForm
