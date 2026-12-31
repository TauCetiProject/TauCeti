/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Cohomology
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature

/-!
# The unit chain at a maximum

Let `H` be a one-periodic Hamiltonian on a symplectic vector space and let `B` be a set on which
every `H(t)` has its maximum at the same point `p`, a critical point of every `H(t)`. This file
shows that the unit chain `TauCeti.SymplecticForm.pssUnitChain` is `1` at the constant orbit `p`, if
this orbit has the degree of the unit chain. This is the statement that the unit of Floer homology
is represented by the maximum, at the level of chains.

A negative PSS plane `u` in `B` with end `x` has energy at most `∫₀¹ H(t, p) dt - A_H(x)`, which is
zero if `x` is the constant orbit `p`. Then `du = X_K(u)` for the perturbation `K`. In the end
coordinates `(s, t)` this perturbation has no `ds` component, so `u` does not depend on `s`. As
`s → ∞` the point tends to the pole of the plane, and as `s → -∞` the loop tends to `x`, so `u` and
`x` are constant. So the only plane to count is the constant one.

For the quadratic Hamiltonian `a ‖y‖²`, `-π < a < 0`, on a complex inner product space, the origin
is the only one-periodic orbit and its degree is the complex dimension. So its unit chain is `1` at
the only generator, and the Floer differential vanishes. If the almost complex structures `J` which
define the unit chain are of class `C²` and tamed by the symplectic form on `B`, and `B` contains
the origin, then the class of the unit chain in Floer cohomology is not zero.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eq_const_of_mem_negativePSSPlanes`: planes whose end has the largest possible action are
  constant.
* `negativePSSPlanes_const_eq_singleton`: the planes ending at a maximum.
* `pssUnitChain_eq_one_of_forall_le`: the unit chain at a maximum.
* `pssUnitChain_mul_norm_sq_eq_one`, `floerMatrix_mul_norm_sq_eq_zero`: the quadratic Hamiltonian.
* `floerMatrix_mulVec_pssUnitChain_mul_norm_sq_eq_zero`, `pssUnitClass_mul_norm_sq_ne_zero`: its
  unit chain is a cycle, whose class is not zero.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS maps for small Hamiltonians.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 12, on the PSS isomorphism and the unit.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

section Planes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {B : Set V}
  {x : ℝ → V} {u : ℝ × ℝ → V} {p : V}

/-- **A negative PSS plane of maximal output action is constant.** If `H(t) ≤ h(t)` on `B`, the end
`x` of a negative PSS plane `u` in `B` has action at most `∫₀¹ h(t) dt`. If the action is at least
this, the energy of `u` is zero, and `u` and `x` are constant, with the same value. -/
theorem exists_eq_const_of_mem_negativePSSPlanes (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ h t)
    (hA : ∫ t in (0 : ℝ)..1, h t ≤ ω.hamiltonianAction H x) (hu : u ∈ ω.negativePSSPlanes J H B x) :
    ∃ p ∈ B, u = (fun _ ↦ p) ∧ x = fun _ ↦ p := by
  obtain ⟨hu₁, huB, hfl, -, -, hux⟩ := (mem_negativePSSPlanes hH).1 hu
  have hHs₁ : ContDiff ℝ 1 (uncurry H) := hHs.of_le (by norm_num)
  have hE := lintegral_floerEnergyDensity_le_of_mem_negativePSSPlanes hH hHs hJ hJt hh hle hu
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hA), nonpos_iff_eq_zero] at hE
  -- The energy vanishes, so `u` does not depend on the coordinate `s` of the end.
  have hs := apply_realChart_cylindricalEndLift_eq_of_perturbedFDeriv_eq_zero hH hHs₁ hu₁
    fun z ↦ ω.perturbedFDeriv_eq_zero_of_setLIntegral_eq_zero isOpen_univ hu₁.contDiffOn
      (contDiff_uncurry_perturbation (n := 1) hH hHs₁ 1).contDiffOn
      (contDiff_uncurry_perturbation (n := 1) hH hHs₁ Complex.I).contDiffOn
      (fun z _ ↦ hJt z _ (huB z)) (fun z _ ↦ hfl z) (by rwa [Measure.restrict_univ]) (mem_univ z)
  -- As `s → ∞` the points of the end tend to the pole, and as `s → -∞` the loops tend to `x`.
  have hpole (t : ℝ) : Tendsto (fun s ↦ realChart negative.cylindricalEndLift (s, t)) atTop
      (𝓝 0) := by
    have h : Tendsto (fun s ↦ Complex.equivRealProdCLM.symm
        (realChart negative.cylindricalEndLift (s, t))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_symm_realChart_cylindricalEndLift, endSign_negative]
      simp_rw [neg_one_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot Real.two_pi_pos)
    simpa only [comp_def, ContinuousLinearEquiv.apply_symm_apply, map_zero] using
      (Complex.equivRealProdCLM.continuous.tendsto 0).comp h
  have hu₀ (ζ : ℝ × ℝ) : u (realChart negative.cylindricalEndLift ζ) = u 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun s ↦ hs ζ.1 s ζ.2)
      ((hu₁.continuous.tendsto 0).comp (hpole ζ.2))
  refine ⟨u 0, huB 0, funext fun z ↦ sub_eq_zero.1 <| congrFun
    (negative.eq_zero_of_forall_apply_realChart_cylindricalEndLift_eq_zero
      (f := fun z ↦ u z - u 0) (hu₁.continuous.sub continuous_const)
      fun ζ ↦ sub_eq_zero.2 (hu₀ ζ)) z, funext fun t ↦ ?_⟩
  exact tendsto_nhds_unique (hux.tendsto_at t) (tendsto_const_nhds.congr fun s ↦ (hu₀ (s, t)).symm)

/-- The constant map at a point `p` which is critical for every `H(t)` is a negative PSS plane, for
any almost complex structures, and ends at the constant orbit `p`. -/
theorem const_mem_negativePSSPlanes (hH : Periodic H 1) (hp : p ∈ B)
    (hcrit : ∀ t, ω.hamiltonianVectorField (H t) p = 0) :
    (fun _ ↦ p) ∈ ω.negativePSSPlanes J H B fun _ ↦ p := by
  have hX (w v : ℂ) :
      ω.hamiltonianVectorField (fun y ↦ negative.perturbation H w y v) p = 0 := by
    have h : (fun y ↦ negative.perturbation H w y v) = fun y ↦
        Real.smoothTransition (negative.endSign * (negative.endCoord w).re - 1) *
          negative.endAngularForm w v * H (negative.endCoord w).im y := by
      funext y
      simp only [perturbation_def, smul_apply, smul_eq_mul]
      ring
    rw [h, hamiltonianVectorField_const_mul, hcrit, smul_zero]
  have h0 (z : ℝ × ℝ) : ω.perturbedFDeriv
      (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) y Complex.I)
      (fun _ ↦ p) z = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hX]
  refine (mem_negativePSSPlanes hH).2 ⟨contDiff_const, fun _ ↦ hp, fun z ↦ ?_, ?_,
    tendsto_const_nhds, fun U hU ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hU⟩
  · rw [h0]
    exact isComplexLinearMap_zero _ _
  · simp [floerEnergyDensity_def, h0]

/-- **The negative PSS planes at a maximum.** If `p ∈ B` is a critical point of every `H(t)` and
`H(t)` has its maximum on `B` at `p`, the constant map is the only negative PSS plane in `B` ending
at the constant orbit `p`. -/
theorem negativePSSPlanes_const_eq_singleton (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) (hp : p ∈ B)
    (hcrit : ∀ t, ω.hamiltonianVectorField (H t) p = 0)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ H t p) :
    ω.negativePSSPlanes J H B (fun _ ↦ p) = {fun _ ↦ p} := by
  refine Subset.antisymm (fun u hu ↦ ?_)
    (singleton_subset_iff.2 (const_mem_negativePSSPlanes hH hp hcrit))
  have hc : Continuous fun t ↦ H t p :=
    hHs.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨q, -, rfl, hq⟩ := exists_eq_const_of_mem_negativePSSPlanes hH hHs hJ hJt
    (hc.intervalIntegrable 0 1) hmax (ω.hamiltonianAction_const H p).ge hu
  rw [mem_singleton_iff, congrFun hq 0]

/-- **The unit chain at a maximum is one.** Let the constant loop at `p` be an orbit of degree `n`,
half the dimension of `V`, and let every `H(t)` have its maximum on `B` at `p`. Then the unit chain
is `1` at this orbit. No regularity is assumed: the constant plane is the only one to count. -/
theorem pssUnitChain_eq_one_of_forall_le {hH₂ : ContDiff ℝ 2 (uncurry H)} (hH : Periodic H 1)
    (hHs : ContDiff ℝ 3 (uncurry H))
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, ω.Tames (J z y)) {x : ω.periodicOrbitsIn H B}
    (hx : (x : ℝ → V) = fun _ ↦ p) (hmax : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ B, H t y ≤ H t p)
    (hdeg : floerDegree hH₂ x = (Module.finrank ℝ V / 2 : ℕ)) :
    ω.pssUnitChain J B hH₂ x = 1 := by
  have hcrit (t : ℝ) : ω.hamiltonianVectorField (H t) p = 0 := by
    have h := periodicOrbitsIn.hasDerivAt x t
    rw [hx] at h
    exact h.unique (hasDerivAt_const t p)
  rw [pssUnitChain_apply_of_floerDegree_eq hdeg, hx, negativePSSPlanes_const_eq_singleton hH hHs hJ
    hJt (by simpa [hx] using periodicOrbitsIn.apply_mem x 0) hcrit hmax, ncard_singleton,
    Nat.cast_one]

end Planes

section Quadratic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {B : Set F} {a : ℝ}

attribute [local instance] InnerProductSpace.complexToReal

/-- A slope `a` with `-π < a < 0` is not a multiple of `π`. -/
private theorem ne_intCast_mul_pi_of_mem_Ioo (ha : a ∈ Ioo (-Real.pi) 0) (k : ℤ) :
    a ≠ k * Real.pi :=
  mul_comm Real.pi (k : ℝ) ▸ ne_mul_intCast_of_mem_Ioo Real.pi_pos (m := -1) (by simpa using ha) k

/-- **The unit chain of a quadratic maximum.** For the Hamiltonian `a ‖y‖²` with `-π < a < 0`, on a
complex inner product space with the symplectic form `Im ⟪·, ·⟫`, and any set `B`, the unit chain is
`1` at every one-periodic orbit in `B`. The only such orbit is the origin, if it lies in `B`. -/
theorem pssUnitChain_mul_norm_sq_eq_one (ha : a ∈ Ioo (-Real.pi) 0)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, (imInnerSymplecticForm F).Tames (J z y))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).pssUnitChain J B hH = 1 := by
  funext x
  have hx : (x : ℝ → F) = fun _ ↦ 0 := mem_singleton_iff.1
    (periodicOrbitsIn_mul_norm_sq_subset_singleton (ne_intCast_mul_pi_of_mem_Ioo ha) x.property)
  refine pssUnitChain_eq_one_of_forall_le (fun _ ↦ rfl)
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ)) hJ hJt hx
    (fun _ _ y _ ↦ by simpa using mul_nonpos_of_nonpos_of_nonneg ha.2.le (sq_nonneg ‖y‖)) ?_
  have hindex := orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (G := F) (a := a) (k := -1)
    (by simpa using ha) hH
  rw [floerDegree_def]
  simp only [hx, hindex, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]
  norm_num

/-- If `a` is not a multiple of `π`, the Floer differential of the Hamiltonian `a ‖y‖²` vanishes, as
there is at most one orbit in `B`. In particular for `-π < a < 0` and `0 ∈ B` its unit chain is a
cycle, and a generator. -/
theorem floerMatrix_mul_norm_sq_eq_zero {Je : ℝ → F → AlmostComplexStructure F}
    (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).floerMatrix Je B hH = 0 := by
  ext x y
  have h (w : (imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B) :
      (w : ℝ → F) = 0 :=
    mem_singleton_iff.1 (periodicOrbitsIn_mul_norm_sq_subset_singleton ha w.property)
  rw [Subtype.ext ((h x).trans (h y).symm), floerMatrix_apply_self, Matrix.zero_apply]

/-- If `a` is not a multiple of `π`, the unit chain of the Hamiltonian `a ‖y‖²` is a cycle, as the
Floer differential vanishes. -/
theorem floerMatrix_mulVec_pssUnitChain_mul_norm_sq_eq_zero {Je : ℝ → F → AlmostComplexStructure F}
    [Fintype ((imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B)]
    (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ a * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).floerMatrix Je B hH *ᵥ
      (imInnerSymplecticForm F).pssUnitChain J B hH = 0 := by
  rw [floerMatrix_mul_norm_sq_eq_zero ha hH, zero_mulVec]

/-- **The unit class of a quadratic maximum is not zero.** Let the structures `J` on the plane which
define the unit chain be of class `C²` and tamed by `ω` on `B`, and let `B` contain the origin. Then
for the Hamiltonian `a ‖y‖²` with `-π < a < 0`, the class of the unit chain in the Floer cohomology
of degree zero is not zero. -/
theorem pssUnitClass_mul_norm_sq_ne_zero {Je : ℝ → F → AlmostComplexStructure F}
    [Fintype ((imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B)]
    (ha : a ∈ Ioo (-Real.pi) 0)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ y ∈ B, (imInnerSymplecticForm F).Tames (J z y))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ a * ‖y‖ ^ 2)) (h0 : (0 : F) ∈ B) :
    pssUnitClass (floerMatrix_mulVec_pssUnitChain_mul_norm_sq_eq_zero (Je := Je) (J := J) (B := B)
      (by exact ne_intCast_mul_pi_of_mem_Ioo ha) hH) ≠ 0 := by
  have hk := ne_intCast_mul_pi_of_mem_Ioo ha
  rw [pssUnitClass_def, Ne, LinearMap.cohomology_mk_eq_zero_iff_of_eq_zero
    (by rw [floerMatrix_mul_norm_sq_eq_zero hk hH, mulVecLin_zero]), Submodule.mk_eq_zero,
    pssUnitChain_mul_norm_sq_eq_one ha hJ hJt hH]
  have hx : (0 : ℝ → F) ∈ (imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ a * ‖y‖ ^ 2) B := by
    rw [periodicOrbitsIn_mul_norm_sq hk h0]
    exact mem_singleton _
  exact fun h ↦ one_ne_zero (congrFun h ⟨0, hx⟩)

end Quadratic

end TauCeti.SymplecticForm
