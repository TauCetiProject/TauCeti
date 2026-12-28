/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential decay of continuation cylinders

Let `(V, ω)` be a symplectic vector space, let `H_{(s, t)}` be a homotopy from the Hamiltonian `H₋`
to `H₊` and `J_{(s, t)}` a family of almost complex structures, cylindrical near the ends, and let
`u` be a continuation cylinder, with values in a compact set on which `ω` tames `J`, from an orbit
`x₋` of `H₋` to an orbit `x₊` of `H₊`. If both orbits are nondegenerate, then `u` and its first
derivatives converge exponentially at both ends
(`TauCeti.SymplecticForm.exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem`): beyond the radius
where the data are cylindrical, `u` solves the Floer equation of `(H₋, J₋)` or `(H₊, J₊)`, and the
estimate for half-cylinders of small energy applies.

Consequently the difference of two continuation cylinders between the same orbits lies in
`W^{1,p}(ℝ × S¹, V)` for `1 ≤ p < ∞` (`TauCeti.SymplecticForm.exists_ae_eq_jet_sub_of_mem`), so all
of them are perturbations of one cylinder by elements of a Banach space.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Proposition 1.21 on exponential decay, and Lecture 3 on continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Sections 8.9 and 11.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Manifold

namespace TauCeti.SymplecticForm

open Floer
open StripSobolev (jet stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u v : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0}

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
  (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
include hcyl hH hHper hJ hJper hB hJt hxm hndm hxp hndp

/-- **Continuation cylinders converge exponentially at both ends.** Let `H` be a smooth homotopy and
`J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` tamed by `ω` on the compact set `B`, and let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz. Let `u` be a Floer cylinder in `B` from the nondegenerate orbit `x₋` of
`H₋` to the nondegenerate orbit `x₊` of `H₊`. There are `κ > 0`, `C` and `T` such that, for
`t ∈ [0, 1]`, the sum of the distances of `u(s, t)` and `du(s, t)` to the value and the derivative
of the stationary cylinder at `x₋` is at most `C e^{-κ |s|}` for `s ≤ -T`, and likewise at `x₊` for
`s ≥ T`. -/
theorem exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ∃ κ > 0, ∃ C T, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      (s ≤ -T → ‖u (s, t) - xm t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C * Real.exp (-(κ * |s|))) ∧
      (T ≤ s → ‖u (s, t) - xp t‖ + ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C * Real.exp (-(κ * |s|))) := by
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hJm, hHm⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp⟩ := hcyl.contDiff_endData_pos hJ hH
  have hu2 : ContDiff ℝ 2 u := contDiff_of_mem_floerCylinderSet hu
  have hu0 (s : ℝ) : u (s, 1) = u (s, 0) := by simpa using periodic_of_mem_floerCylinderSet hu s 0
  have hfl := isComplexLinearMap_of_mem_floerCylinderSet hu
  have hAm := tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
    (fun _ _ ↦ rfl) hHper hB hJt hHm hu hxm hum
  have hAp := tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
    (fun _ _ ↦ rfl) hHper hB hJt hHp hu hxp hup
  have hxm1 := (periodic_of_tendsto_of_mem_floerCylinderSet hu hum.tendsto_at).eq
  have hxp1 := (periodic_of_tendsto_of_mem_floerCylinderSet hu hup.tendsto_at).eq
  have hndm' (v : V) :=
    ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (v := v) hLm (hHm.of_le (by simp)) hxm hndm
  -- `u` is a constant family with gluing parameter `0`: the neck is empty, and the ends are thin.
  obtain ⟨C, κ, hκ, ρ, hρ, -, hm, hp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen (l := pure ())
      (w := fun _ ↦ u) (R := fun _ ↦ 0) (Um := fun _ ↦ Iio (-R)) (Up := fun _ ↦ Ioi R)
      (hHm.of_le (by simp)) (hcyl.periodic_hamiltonian_neg hHper) isOpen_univ
      (hJm.of_le (by simp)).contDiffOn (hcyl.periodic_almostComplex_neg hJper) (subset_univ _)
      (hcyl.tames_almostComplex_neg hJt)
      (hHp.of_le (by simp)) (hcyl.periodic_hamiltonian_pos hHper) isOpen_univ
      (hJp.of_le (by simp)).contDiffOn (hcyl.periodic_almostComplex_pos hJper) (subset_univ _)
      (hcyl.tames_almostComplex_pos hJt) hB hxm hxm1 hndm' hxm hxm1 hndm' hxp hxp1
      (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLp (hHp.of_le (by simp)) hxp hndp)
      (fun _ ↦ isOpen_Iio) (fun _ ↦ isOpen_Ioi) (fun _ ↦ contDiff_of_mem_floerCylinderSet hu)
      (fun _ ↦ periodic_of_mem_floerCylinderSet hu) (fun _ _ _ _ ↦ mem_of_mem_floerCylinderSet hu _)
      (fun _ _ _ _ ↦ mem_of_mem_floerCylinderSet hu _)
      (fun _ z hz ↦
        (hcyl.isComplexLinearMap_and_floerEnergyDensity_eq_of_le_neg (hfl z) (le_of_lt hz.1)).1)
      (fun _ z hz ↦
        (hcyl.isComplexLinearMap_and_floerEnergyDensity_eq_of_le (hfl z) (le_of_lt hz.1)).1)
      (fun δ hδ ↦ ⟨1, .of_forall fun _ ↦ by simp [hδ.le]⟩)
      (fun δ hδ ↦ by
        obtain ⟨S, hS, h⟩ := exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le
          hu2 hu0 (hHm.of_le (by simp)) hum hAm hδ
        obtain ⟨T, hT⟩ := mem_atBot_sets.1 (inter_mem (Iio_mem_atBot (-R)) hS)
        rw [← neg_neg T, ← zero_add (-T)] at hT
        exact ⟨-T, .of_forall fun _ a ↦ ⟨fun s hs ↦ (hT s hs.2).1, h _ _ fun s hs ↦ (hT s hs.2).2⟩⟩)
      (fun δ hδ ↦ by
        obtain ⟨S, hS, h⟩ := exists_mem_forall_norm_sub_le_and_integral_floerEnergyDensity_le
          hu2 hu0 (hHp.of_le (by simp)) hup hAp hδ
        obtain ⟨T, hT⟩ := mem_atTop_sets.1 (inter_mem (Ioi_mem_atTop R) hS)
        rw [← zero_add T] at hT
        exact ⟨T, .of_forall fun _ b ↦ ⟨fun s hs ↦ (hT s hs.1).1, h _ _ fun s hs ↦ (hT s hs.1).2⟩⟩)
  refine ⟨κ, hκ, C, ρ, fun s t ht ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · refine (eventually_pure.1 hm s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonpos (by linarith [hρ]), add_zero, mul_neg, neg_neg]
  · refine (eventually_pure.1 hp s (by simpa using hs) t ht).trans_eq ?_
    rw [abs_of_nonneg (by linarith [hρ]), sub_zero]

/-- **The difference of two continuation cylinders lies in `W^{1,p}`.** Let `H` be a smooth homotopy
and `J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the
ends, with `J` tamed by `ω` on the compact set `B`, and let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz. If `u` and `v` are Floer cylinders in `B` between the same nondegenerate
orbits `x₋` of `H₋` and `x₊` of `H₊`, and `1 ≤ p < ∞`, then `v - u` represents an element of
`W^{1,p}(ℝ × S¹, V)`, since its jet decays exponentially. -/
theorem exists_ae_eq_jet_sub_of_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp)
    (hv : v ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ∃ x : CylinderSobolev.W1p V p,
      ((x : Lp (V × V × V) p stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure] jet (v - u) := by
  obtain ⟨κ₁, hκ₁, C₁, R₁, hdu⟩ := exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem hcyl hH
    hHper hJ hJper hB hJt hLm hLp hxm hndm hxp hndp hu
  obtain ⟨κ₂, hκ₂, C₂, R₂, hdv⟩ := exists_pos_norm_sub_add_norm_fderiv_sub_le_exp_of_mem hcyl hH
    hHper hJ hJper hB hJt hLm hLp hxm hndm hxp hndp hv
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hv⟩, -, -⟩ := mem_connectingCylinderSet.1 hv
  obtain ⟨C, hC⟩ := StripSobolev.exists_forall_norm_jet_sub_le_exp
    (contDiff_of_mem_floerCylinderSet (n := 1) hu) (contDiff_of_mem_floerCylinderSet (n := 1) hv)
    hdu hdv
  obtain ⟨hj, hmem, -⟩ := CylinderSobolev.exists_mem_W1p_norm_le hpt
    ((contDiff_of_mem_floerCylinderSet (n := 2) hv).sub (contDiff_of_mem_floerCylinderSet hu))
    (fun s t ↦ congrArg₂ (· - ·) (periodic_of_mem_floerCylinderSet hv s t)
      (periodic_of_mem_floerCylinderSet hu s t))
    ((memLp_exp_neg_mul_abs (lt_min hκ₁ hκ₂) p
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').const_mul C) hC
  exact ⟨⟨_, hmem⟩, hj.coeFn_toLp⟩

end TauCeti.SymplecticForm
