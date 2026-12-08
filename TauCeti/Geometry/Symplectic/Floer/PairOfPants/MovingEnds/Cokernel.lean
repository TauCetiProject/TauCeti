/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel

/-!
# The adjoint injectivity estimate kills the cokernel on spheres with moving input ends

The associativity of the pair-of-pants product is proved through a family of spheres with finitely
many moving input ends, with centers `c i` and nonzero scales `a i`, and an output end at `∞`. The
sphere minus its input punctures is the plane minus the centers, `U = ℂ ∖ {c i}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Let `u` be a map from `U` to a finite-dimensional real inner product space
`V` with a symplectic form `ω`, and let `D_u : W^{1,2}_0(U, V) → L²(U, V)` be the realization of the
linearized Floer operator for the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`). The formal adjoint `D_u^*`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint`) satisfies the *injectivity estimate* with
constant `C` if

`E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`

for every `C²` covector field `η` with compact support in `U`, where `E_u(η)` is the energy
`TauCeti.SymplecticForm.adjointEnergy` of `η` read beyond a height `T` in the end charts
`TauCeti.Floer.movingEndChart c a`, plus its `W^{1,2}` energy on the truncation `Σ_T`
(`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`). This is the form of the estimate that
the patching argument along a pre-glued member of the associativity family produces.

This file proves that the estimate forces the cokernel of `D_u` to vanish: the orthogonal complement
of the range of `D_u` is zero
(`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot`). It
is the counterpart for spheres with moving input ends of
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_pairOfPants_eq_bot` on the
pair of pants. When the range of `D_u` is closed, as it is when the ends of `u` converge to
nondegenerate orbits
(`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_of_movingEnds`), the operator
is then onto.

Only the `L²` norm on the truncation enters
(`orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot_of_setIntegral_norm_sq_le`,
in the namespace `TauCeti.SymplecticForm`), through the general criterion
`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le` of the same
namespace: an injectivity estimate on a nonempty open subset of a connected open set kills the
cokernel, by unique continuation for the formal adjoint. Its inputs on `U` are:

* **connectedness**: the plane minus finitely many points is connected;
* **cutoffs**: the cutoffs `TauCeti.exists_cutoff_puncturedPlaneHeight` of the plane minus the
  distinct centers, for the height `|w| + ∑ i 2 / |w - c i|`
  (`TauCeti.puncturedPlaneHeight`);
* **an open set in the truncation**: for `T ≥ 1` the truncation `Σ_T` has nonempty interior
  (`TauCeti.ThricePuncturedSphere.nonempty_interior_puncturedSphereTruncation`), when the discs
  `‖w - c i‖ < ‖a i‖ / 2` are pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, as along
  the associativity family
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot_of_setIntegral_norm_sq_le`:
  a bound of the `L²` norm on the truncation `Σ_T` by `C ∫ ρ⁻¹ ‖D_u^* η‖²` kills the cokernel.
* `orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot`: the injectivity estimate
  of the formal adjoint kills the cokernel.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint and
  the surjectivity of real Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- **An injectivity estimate on a truncation kills the cokernel on spheres with moving input
ends.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie in the
disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales. Let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the
points `(z, u z)` along a map `u` that is `C³` on the plane minus the centers, and let the
coefficient field of the linearized Floer operator `D_u` on the conformal jets of the cylindrical
weight `ρ = TauCeti.Floer.movingEndsWeight c` be essentially bounded there. Suppose that for some
`T ≥ 1` the formal adjoint bounds the `L²` norm on the truncation `Σ_T`,
`∫_{Σ_T} ‖η‖² ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²`, for every `C²` covector field `η` with compact support in the
plane minus the centers. Then the orthogonal complement of the range of the realization
`D_u : W^{1,2}_0(ℂ ∖ {c i}, V) → L²(ℂ ∖ {c i}, V)` is zero. -/
theorem
  orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot_of_setIntegral_norm_sq_le
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {T C : ℝ} (hT : 1 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T, ‖η z‖ ^ 2 ≤
        C * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).rangeᗮ = ⊥ := by
  -- The plane minus the centers is connected.
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} =
      (range fun i ↦ Complex.equivRealProdCLM (c i))ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, mem_range, not_exists]
    exact forall_congr' fun i ↦ not_congr (by rw [ContinuousLinearEquiv.symm_apply_eq, eq_comm])
  have hconn : IsConnected {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
    rw [hS]
    refine (finite_range _).countable.isConnected_compl_of_one_lt_rank ?_
    rw [rank_prod', Module.rank_self, one_add_one_eq_two]
    exact Cardinal.one_lt_two
  -- The cutoffs of the plane minus the distinct centers.
  obtain ⟨M, hcut⟩ := TauCeti.exists_cutoff_puncturedPlaneHeight
    (fun i j h ↦ by_contra fun hij ↦ by
      have : ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖ := hsep hij
      rw [h, sub_self, norm_zero] at this
      linarith [half_pos (norm_pos_iff.2 (ha i)), half_pos (norm_pos_iff.2 (ha j))])
    (inv_sqrt_movingEndsWeight_le c) fun z i hz ↦ inv_sqrt_movingEndsWeight_le_norm_sub i hz
  -- The interior of the truncation `Σ_T`, a nonempty open set, in real coordinates.
  set W := Complex.equivRealProdCLM.symm ⁻¹' interior (puncturedSphereTruncation c a T)
  have hW : IsOpen W := isOpen_interior.preimage Complex.equivRealProdCLM.symm.continuous
  have hWne : W.Nonempty := by
    obtain ⟨w, hw⟩ := nonempty_interior_puncturedSphereTruncation ha hsep hout hT
    refine ⟨Complex.equivRealProdCLM w, ?_⟩
    rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  have hWT : W ⊆ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T :=
    preimage_mono interior_subset
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le
    hconn.isPreconnected (isWeight_movingEndsWeight c) hJ hKs hKt hu hM
    (TauCeti.measurable_puncturedPlaneHeight c)
    (hcut.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩) hW hWne
    (hWT.trans (preimage_puncturedSphereTruncation_subset ha T)) (le_max_right C 0)
    fun η hη hηc hηS ↦ ?_
  -- The estimate on `Σ_T` restricts to `W`, and its constant may be taken nonnegative.
  refine (setIntegral_mono_set
    ((hη.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_preimage_puncturedSphereTruncation c a T))
    (ae_of_all _ fun z ↦ sq_nonneg ‖η z‖) (ae_of_all _ fun z hz ↦ hWT hz)).trans
    ((hest hη hηc hηS).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ?_))
  exact integral_nonneg fun z ↦ mul_nonneg (inv_nonneg.2 (movingEndsWeight_pos c z).le)
    (sq_nonneg _)

/-- **The injectivity estimate of the formal adjoint kills the cokernel on spheres with moving
input ends.** Let the discs `‖w - c i‖ < ‖a i‖ / 2` of the input ends be pairwise disjoint and lie
in the disc `‖w‖ ≤ 2 exp (2π)`, with nonzero scales. Let `J` be `C³` and `K_s`, `K_t` be `C⁴` at
the points `(z, u z)` along a map `u` that is `C³` on the plane minus the centers, and let the
coefficient field of the linearized Floer operator `D_u` on the conformal jets of the cylindrical
weight `ρ = TauCeti.Floer.movingEndsWeight c` be essentially bounded there. Suppose that for some
`T ≥ 1` the formal adjoint satisfies the injectivity estimate `E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for
every `C²` covector field `η` with compact support in the plane minus the centers, where `E_u(η)` is
the energy `TauCeti.SymplecticForm.adjointEnergy` of `η` read beyond the height `T` in the end
charts `TauCeti.Floer.movingEndChart c a`, plus its `W^{1,2}` energy on the truncation `Σ_T`. Then
the orthogonal complement of the range of the realization
`D_u : W^{1,2}_0(ℂ ∖ {c i}, V) → L²(ℂ ∖ {c i}, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot (ω : SymplecticForm V)
    (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {T C : ℝ} (hT : 1 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      adjointEnergy (movingEndChart c a)
          (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
        C * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).rangeᗮ = ⊥ :=
  ω.orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot_of_setIntegral_norm_sq_le
    ha hsep hout hJ hKs hKt hu hM hT fun _ hη hηc hηS ↦
      (setIntegral_norm_sq_le_adjointEnergy (movingEndChart c a) _ u T
        ((continuous_sobolevDensity (hη.of_le one_le_two)).continuousOn.integrableOn_compact
          (isCompact_preimage_puncturedSphereTruncation c a T))).trans (hest hη hηc hηS)

end TauCeti.SymplecticForm
