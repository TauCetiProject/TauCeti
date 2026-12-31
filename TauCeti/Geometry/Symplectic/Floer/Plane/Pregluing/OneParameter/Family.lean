/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Symplectic.Floer.Linearization.Truncation
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter
import TauCeti.Geometry.Symplectic.Floer.Plane.Truncation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.InfinitesimalTranslation

/-!
# The continuous family of planes glued from a broken PSS plane

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `u` be a Floer plane for the
perturbation of the positive PSS plane given by a Hamiltonian `H`, asymptotic to a one-periodic
orbit `x`, and let `v` be a connecting trajectory from `x` to an orbit `x₁`. The solutions of
the Floer equation near the pre-glued planes `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`,
normalized by the end constraint `TauCeti.Floer.PSSPlane.endConstraint`, exist, are unique for each
large `R` and depend continuously on `R`, under uniform bounds on the data and hypotheses on the
decay of `u` and `v`
(`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.OneParameter`). This file derives these
hypotheses from geometric ones, in which the uniform bounds on the data required by the gluing
theorem are replaced by conditions near a compact set.

* **Decay.** The loops of `u` and of `v` converge to their asymptotic orbits exponentially in `C¹`,
  at a common rate, if `u` and `v` lie in a compact set `B` on which `ω` tames `J` and all
  one-periodic orbits in `B` are nondegenerate
  (`TauCeti.SymplecticForm.IsFloerPlane.`
  `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp`).
* **The glued family.** If `u` and `v` lie in a compact set `B` on which `ω` tames `J`, all
  one-periodic orbits in `B` are nondegenerate, `D_u` is bijective and `D_v` is onto with a kernel
  of dimension one, then the glued family exists for the data `(H, J)` themselves
  (`TauCeti.SymplecticForm.exists_continuousOn_endConstraint_eq_zero_ae_floerConformal`).
  No uniform bounds on `J`, `H` and their derivatives are assumed away from `B`. The data are still
  assumed smooth, `H` of period one and `J` equal to `J_e` on the end everywhere, and the suspended
  Hamiltonian vector field of `H` globally Lipschitz, which defines its flow and hence the
  nondegeneracy of the orbits.

Both statements read the data on the end in the form that the results on Floer planes ask for, and
use that the ends of `v` are orbits
(`TauCeti.SymplecticForm.IsConnectingTrajectory.endData_and_hasDerivAt_ends`).

For the second statement the data are truncated outside a neighbourhood of `B`, through almost
complex structures
(`TauCeti.SymplecticForm.exists_almostComplexStructure_eventually_nhdsSet_eq_and_bounds`). The
corrected planes `w_R + ξ` with `ξ` small in `W^{1,p}` stay in that neighbourhood
(`TauCeti.Floer.PSSPlane.exists_pos_eventually_preglueEnd_add_continuousValue_mem`), so they solve
the Floer equation of the truncated data exactly when they solve the original one. This is the
counterpart for PSS planes of `TauCeti.Geometry.Symplectic.Floer.Gluing.Family` for broken
trajectories.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ConformalSobolev
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {T₀ : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {B : Set V} {L : ℝ≥0} {x x₁ : ℝ → V} {u v : ℝ × ℝ → V}

/-- **The end data of a broken PSS plane.** Let `H` be a smooth Hamiltonian of period one, and `J`
a smooth family of almost complex structures on the plane, tamed by `ω` on `B`, which beyond the
height `T₀` of the end is `J_e(t, y)`. Then beyond the height `max T₀ 2` of the end the perturbation
of the positive PSS plane given by `H` is `H(t) dt` and `J` is `J_e`, as the results on Floer planes
of `TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic` ask of their data. The structures
`J_e` are `C²`, of period one and tamed by `ω` on `B`, and the ends of a connecting trajectory `v`
in `B` for `(H, J_e)` are orbits of `H`. -/
theorem IsConnectingTrajectory.endData_and_hasDerivAt_ends
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) :
    (∀ w y, w ≠ 0 → max T₀ 2 ≤ (positive.endCoord w).re →
      positive.perturbation H w y = H (positive.endCoord w).im y • positive.endAngularForm w) ∧
    (∀ ζ : ℝ × ℝ, max T₀ 2 ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2) ∧
    (∀ t, ∀ y ∈ B, ω.Tames (Je t y)) ∧
    ContDiff ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
    Periodic Je 1 ∧ (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧
    ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t := by
  have hJe : ContDiff ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) :=
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) (hJ.of_le (by simp))
  have hJet (t : ℝ) (y : V) (hy : y ∈ B) := ω.tames_endStructure_of_eq (fun z ↦ hJt z y hy) hJeq t
  have hJeper := periodic_endStructure_of_eq hJeq
  exact ⟨fun w y _ hw ↦ perturbation_eq_smul_endAngularForm
      (by simpa using (le_max_right _ _).trans hw) y,
    fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ), hJet, hJe, hJeper,
    hv.hasDerivAt_ends (hHs.of_le (by simp)) hH hJe.continuous hJeper hB hJet⟩

/-- **The exponential decay of a broken PSS plane.** Let `H` be a smooth Hamiltonian of period one
with globally Lipschitz suspension, and `J(z, y)` a smooth family of almost complex structures on
the plane, tamed by `ω` for `y` in the compact set `B`, which beyond the height `T₀` of the end is
`J_e(t, y)`, and suppose that all one-periodic orbits of `H` in `B` are nondegenerate. Let `u` be a
Floer plane in `B`, for the perturbation of the positive PSS plane given by `H`, asymptotic to `x`,
and `v` a connecting trajectory in `B` from `x` to `x₁`. Then `u`, read in the end lift, and `v`
converge to their ends exponentially in `C¹`, at a common rate `κ` and with a common constant. -/
theorem IsFloerPlane.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0)) :
    ∃ κ > 0, ∃ C,
      (∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
          ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * Real.exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (κ * s)) ∧
      ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x₁ t‖ + ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x₁ t))‖ ≤
          C * Real.exp (-(κ * s)) := by
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  obtain ⟨hKH, hJeq', hJet, hJe, hJeper, hx, hx₁⟩ :=
    hv.endData_and_hasDerivAt_ends hH hHs hJ hJeq hB hJt
  have hHs' : ContDiff ℝ 3 (uncurry H) := hHs.of_le (by simp)
  -- The decay of the plane, to an orbit that has to be `x`.
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes hKH hH hB hJt hJeq'
    ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) (hJ.of_le (by simp))
  obtain ⟨y, -, -, -, -, κ₁, hκ₁, C₁, h₁⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane hKH hH hB hJet hJeq'
      hL hnd (hK 1) (hK Complex.I) hJ hu.contDiff hu.mem hu.isComplexLinearMap
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mem_floerPlanes.1 (hE x u hu)).2.2.2.1)
  obtain rfl : x = y := funext fun t ↦ tendsto_nhds_unique (hu.tendstoUniformly.tendsto_at t)
    (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (h₁.mono fun s hs ↦ (dist_eq_norm _ _).trans_le
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)))
      (Real.tendsto_const_mul_exp_neg_mul_atTop C₁ hκ₁)))
  obtain ⟨κ₂, hκ₂, C₂, R₂, h₂⟩ := hv.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp hHs' hH hJe
    hJeper hB hJet hL hx (hnd x hu.periodic hx (hu.asymptotic_mem hB.isClosed)) hx₁
    (hnd x₁ hv.right_periodic hx₁ (hv.right_mem hB.isClosed))
  -- Weaken the estimates to the smaller rate and the larger constant.
  have hC0 : 0 ≤ max |C₁| |C₂| := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨hv₀, hv₁⟩ := eventually_le_mul_exp_of_le_mul_exp_neg_mul_abs h₂
    ((le_abs_self _).trans (le_max_right _ _)) hC0 (min_le_right _ _)
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, max |C₁| |C₂|, ?_, hv₀, hv₁⟩
  filter_upwards [h₁, eventually_ge_atTop 0] with s hs hs0 t _
  exact (hs t).trans (mul_exp_neg_mul_le_mul_exp_neg_mul ((le_abs_self _).trans
    (le_max_left _ _)) hC0 (min_le_left _ _) hs0)

/-- **A priori bounds along a broken PSS plane.** The derivative of the plane, in the orthonormal
frame of the cylindrical metric, the derivative of the trajectory, and the coefficients of the
linearized operator along the trajectory are bounded. -/
private theorem IsFloerPlane.exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0)) :
    ∃ C, (∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ C) ∧ (∀ z, ‖fderiv ℝ v z‖ ≤ C) ∧
      ∀ z, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v z‖ ≤ C := by
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  obtain ⟨hKH, hJeq', hJet, hJe, hJeper, -⟩ := hv.endData_and_hasDerivAt_ends hH hHs hJ hJeq hB hJt
  have hHs2 : ContDiff ℝ 2 (uncurry H) := hHs.of_le (by simp)
  obtain ⟨E, hE⟩ := IsFloerPlane.exists_forall_mem_floerPlanes hKH hH hB hJt hJeq'
    ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) (hJ.of_le (by simp))
  obtain ⟨Cu, hCu⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes hKH hH hB hJet
      hJeq' hL hnd (hK 1) (hK Complex.I) hJ (hE x u hu)
  obtain ⟨Cv, hCv⟩ := hv.exists_forall_norm_fderiv_le hHs2 hH hJe hB hJet
  obtain ⟨Cc, hCc⟩ := hv.exists_forall_norm_floerJetCoeff_le hHs2 hH hJe hJeper hB hJet
  exact ⟨max Cu (max Cv Cc), fun z ↦ (hCu z).trans (le_max_left _ _),
    fun z ↦ (hCv z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun z ↦ (hCc z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-! ### Comparison with truncated data -/

section Truncation

variable {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Je' : ℝ → V → AlmostComplexStructure V}
  {H' : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
/-- Where the end data agree near a point for all times, so do the perturbations of the plane. -/
private theorem eventually_nhdsSet_forall_perturbation_eventuallyEq
    (h : ∀ᶠ y in 𝓝ˢ B, (∀ z, J' z y = J z y) ∧ ∀ t, Je' t y = Je t y ∧ H' t y = H t y) :
    ∀ᶠ y in 𝓝ˢ B, ∀ z, J' z y = J z y ∧ ∀ w τ : ℂ,
      (fun y ↦ positive.perturbation H' w y τ) =ᶠ[𝓝 y] fun y ↦ positive.perturbation H w y τ :=
  h.eventually_nhdsSet.mono fun _ hy z ↦ ⟨hy.self_of_nhds.1 z, fun w τ ↦
    perturbation_eventuallyEq_comp (φ := id) positive
      (fun t ↦ hy.mono fun _ hy' ↦ (hy'.2 t).2) w τ⟩

/-- Data that agree near `B` have the same Floer operator, and the same linearized operator, along
maps into `B`. -/
private theorem floerOperator_and_floerConformalW1pOperator_congr (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : ∀ᶠ y in 𝓝ˢ B, (∀ z, J' z y = J z y) ∧ ∀ t, Je' t y = Je t y ∧ H' t y = H t y)
    (hu : ∀ z, u z ∈ B) :
    (∀ z, ω.floerOperator (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I) u z =
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u z) ∧
    ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I) u =
      ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u := by
  have hK := eventually_nhdsSet_forall_perturbation_eventuallyEq h
  refine ⟨fun z ↦ ?_, ω.floerConformalW1pOperator_congr_data_of_eventuallyEq .univ _ p
    fun z _ ↦ ?_⟩
  · obtain ⟨hJz, hKz⟩ := hK.self_of_nhdsSet _ (hu z) z
    exact ω.floerOperator_congr_data_of_eventuallyEq u (by rw [hJz]) (hKz _ 1) (hKz _ Complex.I)
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hK _ (hu z)] with y hy
    exact ⟨by rw [(hy z).1], ((hy z).2 _ 1).eq_of_nhds, ((hy z).2 _ Complex.I).eq_of_nhds⟩

/-- Near the pre-glued planes, data that agree with `J`, `J_e` and `H` near `B` give the same
Floer equation: for small `η` and large `R`, the map `w_R + η` solves the Floer equation of one
almost everywhere exactly when it solves that of the other. -/
private theorem exists_pos_eventually_ae_floerConformal_iff (hB : IsCompact B)
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v)
    (h : ∀ᶠ y in 𝓝ˢ B, (∀ z, J' z y = J z y) ∧ ∀ t, Je' t y = Je t y ∧ H' t y = H t y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ r > 0, ∀ᶠ R in atTop, ∀ η : W1p V univ cylindricalWeight p, ‖η‖ ≤ r →
      ((∀ᵐ z ∂areaMeasure univ cylindricalWeight,
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
              ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
            (J' z (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I) z
              (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) ↔
        (∀ᵐ z ∂areaMeasure univ cylindricalWeight,
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
              ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
            (J z (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
              (preglueEnd x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0)) := by
  obtain ⟨r, hr, hU⟩ := exists_pos_eventually_preglueEnd_add_continuousValue_mem hB hu.mem hv.mem
    hu.tendstoUniformly hv.tendstoUniformly_atBot
      (eventually_nhdsSet_forall_perturbation_eventuallyEq h) p
  refine ⟨r, hr, hU.mono fun R hR η hη ↦ eventually_congr (.of_forall fun z ↦ ?_)⟩
  obtain ⟨hJz, hKz⟩ := hR η hη z z
  simp only [hJz, floerConformalZerothOrder_def, floerZerothOrder_def,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hKz _ _)]

/-- The family glued from a broken PSS plane, given data that agree with `J`, `J_e` and `H` near `B`
and satisfy the bounds of the Newton iteration, the decay of the broken plane, and right inverses
of the linearized operators along `u` and `v`. -/
private theorem exists_continuousOn_endConstraint_eq_zero_of_truncation {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞) (hB : IsCompact B)
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v) (hu2 : ContDiff ℝ 2 u)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
            C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ + ‖fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {M : ℝ} (huM : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ M)
    (hvM : ∀ z, ‖fderiv ℝ v z‖ ≤ M)
    (hvc : ∀ z, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z‖ ≤ M)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) p StripSobolev.stripMeasure)
    (hDu : Injective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u))
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).HasRightInverse)
    (hQv : (ω.floerSobolevOperator p (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) v).HasRightInverse)
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ v z₀ (1, 0)) ≠ 0) (hT₀ : 2 ≤ T₀)
    (hJ's : ContDiff ℝ 2 (uncurry fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap))
    (hH's : ContDiff ℝ 3 (uncurry H')) (hH' : Periodic H' 1)
    (hJ'eq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J' (realChart positive.cylindricalEndLift ζ) = Je' ζ.2)
    (h : ∀ᶠ y in 𝓝ˢ B, (∀ z, J' z y = J z y) ∧ ∀ t, Je' t y = Je t y ∧ H' t y = H t y) {A : ℝ≥0}
    (hJ'A : ∀ z y, ‖(J' z y).toLinearMap.toContinuousLinearMap‖ ≤ A)
    (hdJ' : ∀ z y, ‖fderiv ℝ (fun y ↦ (J' z y).toLinearMap.toContinuousLinearMap) y‖ ≤ A)
    (hdJ'L : ∀ z, LipschitzWith A
      (fderiv ℝ fun y ↦ (J' z y).toLinearMap.toContinuousLinearMap))
    (hdG' : ∀ z y, ‖fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I) z) y‖ ≤ A)
    (hdG'L : ∀ z, LipschitzWith A (fderiv ℝ (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H' (Complex.equivRealProdCLM.symm z) y Complex.I) z))) :
    ∃ r > 0, ∃ (R₀ : ℝ) (ξ : ℝ → W1p V univ cylindricalWeight p), Tendsto ξ atTop (𝓝 0) ∧
      ContinuousOn ξ (Ioi R₀) ∧ ∀ R > R₀, endConstraint p z₀ l R (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : W1p V univ cylindricalWeight p, endConstraint p z₀ l R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure univ cylindricalWeight,
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) ↔ η = ξ R) := by
  have hBc : ∀ᶠ y in 𝓝ˢ B, ∀ t, (Je' t y).toLinearMap.toContinuousLinearMap =
      (Je t y).toLinearMap.toContinuousLinearMap ∧ H' t y = H t y :=
    h.mono fun y hy t ↦ ⟨by rw [(hy.2 t).1], (hy.2 t).2⟩
  have hxX (t : ℝ) := ((ω.eventually_nhdsSet_forall_hamiltonianVectorField_eq hBc).self_of_nhdsSet _
    (hu.asymptotic_mem hB.isClosed t) t).2
  -- The operators along `u` and `v` are those of the original data.
  obtain ⟨hcF, hcu⟩ := floerOperator_and_floerConformalW1pOperator_congr (ω := ω) p h hu.mem
  have hcv := ω.floerSobolevOperator_congr_data_of_eventually_nhdsSet p hBc hv.mem
  have hG := ω.contDiff_uncurry_floerConformalZerothOrder contDiff_cylindricalWeight
    (fun z ↦ isWeight_cylindricalWeight.pos z (mem_univ z)) hJ's
    (contDiff_uncurry_perturbation (p := positive) hH' hH's 1)
    (contDiff_uncurry_perturbation (p := positive) hH' hH's Complex.I)
  have hkeru := LinearMap.ker_eq_bot.2 hDu
  rcases hQu, hQv with ⟨⟨Qu, hQu⟩, Qv, hQv⟩
  simp only [← hxX] at hux hvx
  obtain ⟨C', r₁, ξ, hr₁, ⟨R₁, hξc⟩, hξ⟩ :=
    exists_eventually_exists_endConstraint_eq_zero_ae_floerConformal_preglueEnd_add ω (ℓ := 2)
      one_le_two hH' (by norm_num; exact hH's) hT₀ hJ'eq (fun t ↦ hxX t ▸ hx t) hu.periodic hu2
      (fun z ↦ (hcF z).trans ((ω.floerOperator_eq_zero_iff J _ _ u z).2 (hu.isComplexLinearMap z)))
      (hv.contDiff_nat 3) hv.periodic
      (fun z ↦ (ω.floerOperator_congr_data_of_eventually_nhdsSet hBc (hv.mem z)).trans
        (hv.floerOperator_eq_zero z)) hκ
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      huM hvM (fun z ↦ (congrArg norm
        (ω.floerJetCoeff_congr_data_of_eventually_nhdsSet hBc hv.mem z)).trans_le (hvc z)) hp hpt
      hJ's hJ'A
      (fun z y ↦ ((hJ's.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
        y).hasFDerivAt) hdJ' hdJ'L
      (fun z y ↦ ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
        y).hasFDerivAt) hdG' hdG'L
      (hcu ▸ ContinuousLinearMap.ext (f := _ ∘L Qu) (g := .id ℝ _) hQu) (hcu ▸ hkeru)
      (hcv ▸ ContinuousLinearMap.ext (f := _ ∘L Qv) (g := .id ℝ _) hQv) (hcv ▸ hkv) hj hl
  -- Near the pre-glued planes the truncated data and the original ones give the same equation.
  have hξ0 : Tendsto ξ atTop (𝓝 0) := squeeze_zero_norm' (hξ.mono fun _ hR ↦ hR.2.1)
    (Real.tendsto_const_mul_exp_neg_mul_atTop C' hκ)
  obtain ⟨r₂, hr₂, hU⟩ := exists_pos_eventually_ae_floerConformal_iff hB hu hv h p
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((hξ.and hU).and
    (hξ0.norm.eventually_le_const (u := min r₁ r₂) (by simpa using ⟨hr₁, hr₂⟩)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max R₁ R₂, ξ, hξ0,
    hξc.mono (Ioi_subset_Ioi (le_max_left _ _)), fun R hR ↦ ?_⟩
  obtain ⟨⟨⟨h0, -, -, huniq, -⟩, hRU⟩, hRr⟩ := hR₂ R ((le_max_right _ _).trans hR.le)
  exact ⟨h0, hRr, fun η hη hηr ↦ (hRU η (hηr.trans (min_le_right _ _))).symm.trans
    (huniq η hη (hηr.trans (min_le_left _ _)))⟩

end Truncation

/-- **The family glued from a broken PSS plane.** Let the Hamiltonian `H`, the structures `J` and
`J_e`, the compact set `B`, the Floer plane `u` in `B`, asymptotic to `x`, and the connecting
trajectory `v` in `B` from `x` to `x₁` be as in
`TauCeti.SymplecticForm.IsFloerPlane.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp`. Let
`2 < p < ∞`, suppose that the linearized operator `D_u` on `W^{1,p}(ℂ)` is bijective and that `D_v`
on `W^{1,p}(ℝ × S¹)` is onto with a kernel of dimension one, and let `l` be a functional with
`l (∂_s v z₀) ≠ 0`. Then there are `r > 0` and `ξ_R ∈ W^{1,p}(ℂ)` that tend to zero as `R → ∞` and
depend continuously on `R`, for large `R`, such that `ξ_R` is the only element of norm at most `r`
that satisfies the end constraint of `l` at `z₀` and for which `w_R + ξ_R` solves the Floer
equation almost everywhere, where `w_R = preglueEnd x u v R` is the pre-glued plane. -/
theorem exists_continuousOn_endConstraint_eq_zero_ae_floerConformal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpt : p ≠ ∞) (hH : Periodic H 1) (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hB : IsCompact B) (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hu : ω.IsFloerPlane (positive.perturbation H) J B x u)
    (hv : ω.IsConnectingTrajectory H Je B x x₁ v)
    (hDu : Bijective (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u))
    (hDv : Surjective (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hkv : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker = 1)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (fderiv ℝ v z₀ (1, 0)) ≠ 0) :
    ∃ r > 0, ∃ (R₀ : ℝ) (ξ : ℝ → W1p V univ cylindricalWeight p), Tendsto ξ atTop (𝓝 0) ∧
      ContinuousOn ξ (Ioi R₀) ∧ ∀ R > R₀, endConstraint p z₀ l R (ξ R) = 0 ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : W1p V univ cylindricalWeight p, endConstraint p z₀ l R η = 0 → ‖η‖ ≤ r →
          ((∀ᵐ z ∂areaMeasure univ cylindricalWeight,
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) ↔ η = ξ R) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hK (τ : ℂ) := contDiff_uncurry_perturbation (p := positive) hH hHs τ
  have hHs3 : ContDiff ℝ 3 (uncurry H) := hHs.of_le (hle (n := 3))
  obtain ⟨-, hJeq', hJet, hJe, hJeper, hx, hx₁⟩ :=
    hv.endData_and_hasDerivAt_ends hH hHs hJ hJeq hB hJt
  -- The decay and the bounds along the broken plane.
  obtain ⟨κ, hκ, C, hux, hvx, -⟩ :=
    hu.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp hv hH hHs hJ hJeq hB hJt hL hnd
  obtain ⟨M, huM, hvM, hvc⟩ :=
    hu.exists_forall_norm_fderiv_le_and_norm_floerJetCoeff_le hv hH hHs hJ hJeq hB hJt hL hnd
  have : FiniteDimensional ℝ (ω.floerSobolevOperator p
      (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v).ker := .of_finrank_eq_succ hkv
  have : FiniteDimensional ℝ (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker := by
    rw [LinearMap.ker_eq_bot.2 hDu.injective]; infer_instance
  have hj := hv.memLp_jet_fderiv_apply_one_zero hp hpt hHs3 hH hJe hJeper hB hJet hL hx
    (hnd x hu.periodic hx (hu.asymptotic_mem hB.isClosed)) hx₁
    (hnd x₁ hv.right_periodic hx₁ (hv.right_mem hB.isClosed))
    (by rw [LinearMap.range_eq_top.2 hDv]; exact isClosed_univ)
  -- Truncate the data outside a neighbourhood of `B`.
  obtain ⟨J', Je', H', hJ's, hH's, hH', hJ'eq, h, A, hJ'A, hdJ', hdJ'L, hdG', hdG'L⟩ :=
    ω.exists_almostComplexStructure_eventually_nhdsSet_eq_and_bounds (T₀ := max T₀ 2) hH hHs3
      hJeq' (hJ.of_le (hle (n := 2))) hB
  exact exists_continuousOn_endConstraint_eq_zero_of_truncation hp hpt hB hu hv
    ((hu.contDiff_of_contDiff ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) hJ).of_le
      (hle (n := 2))) hx hκ hux hvx huM hvM hvc hj hDu.injective
    (.of_surjective_of_finiteDimensional_ker hDu.surjective)
    (.of_surjective_of_finiteDimensional_ker hDv) hkv hl (le_max_right _ _) hJ's hH's hH' hJ'eq h
    hJ'A hdJ' hdJ'L hdG' hdG'L

end SymplecticForm

end TauCeti
