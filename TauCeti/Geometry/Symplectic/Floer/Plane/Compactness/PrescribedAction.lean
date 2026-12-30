/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence
import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Limits of Floer planes with prescribed action at the end

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a perturbation which is
`H(t) dt` far out on the end, in the end coordinates of the positive PSS plane, and let `J(z, x)`
be almost complex structures on a symplectic vector space `V`. Read in the end lift
`φ(s, t) = exp (2π (s + i t))`, the solutions of the Floer equation `(du - X_K)^{0,1} = 0` are Floer
half-cylinders for `H`, with `s → ∞` at the end of the plane. This covers the PSS planes of both
signs: the perturbation of the negative plane given by `H` is that of the positive plane given by
`-H(-t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`). It also covers planes with a
continuation neck.

* **Asymptotics.** If the `1`-periodic orbits of `H` in a compact set `B` are nondegenerate, a
  finite-energy solution in `B` converges along the end to such an orbit, exponentially in `C¹`
  and in action.
* **The planes.** `TauCeti.SymplecticForm.floerPlanes` is the set of the solutions in `B` with
  energy at most `E` whose loops along the end have actions tending to `a`. The action of every
  loop of such a plane far out on the end lies in `[a - E, a]`.
* **Compactness.** Every sequence of these planes has a subsequence that converges in `C¹`, locally
  uniformly on `ℂ`, to a solution whose action at the end is some `b ∈ [a - E, a]`.

## Main definitions

* `TauCeti.SymplecticForm.floerPlanes`: Floer planes with prescribed action at the end.

## Main results

* `TauCeti.SymplecticForm.mem_floerPlanes_perturbation_negative`: the planes of the negative PSS
  plane, in terms of the action of its own Hamiltonian.
* `TauCeti.SymplecticForm.contDiff_of_mem_floerPlanes`: Floer planes are as regular as the data.
* In the same namespace,
  `eq_perturbation_and_isComplexLinearMap_and_setLIntegral_ne_top_of_mem_floerPlanes`: far out on
  the end a Floer plane solves the Floer equation of the positive PSS plane, with finite energy.
* In the same namespace, `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane`:
  a finite-energy solution in `B` converges to an orbit exponentially fast in `C¹`, and in action.
* In the same namespace, `isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes`: read in the end
  lift, a Floer plane is a Floer half-cylinder.
* In the same namespace, `hamiltonianAction_comp_realChart_mem_Icc_of_mem_floerPlanes`: the action
  window.
* In the same namespace, `exists_mem_floerPlanes_of_tendstoLocallyUniformly`: if Floer planes for
  data with the same end converge in `C¹`, locally uniformly on the plane, to a solution in `B` for
  one of the data, of energy at most `E`, then the actions of the limit along the end tend to some
  `b ∈ [a - E, a]`.
* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes`: compactness up
  to breaking at the end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 4, on compactness, and Appendix B.4, on elliptic
  bootstrapping.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 1, on finite-energy solutions, and Lecture 3, on
  compactness up to breaking.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {E a : ℝ} {u : ℝ × ℝ → V}

/-! ### The planes -/

/-- **Floer planes with prescribed action at the end.** For a perturbation `K` and almost complex
structures `J(z, x)` on the plane, in the real coordinates `ℝ × ℝ ≃ ℂ`, a Hamiltonian `H` on the
end, a set `B ⊆ V` and real numbers `E` and `a`, this is the set of `C¹` maps `u` of the plane with
values in `B` that solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, with energy at
most `E`, and whose loops `t ↦ u(φ(s, t))` have actions tending to `a` as `s → ∞`, for the end lift
`φ(s, t) = exp (2π (s + i t))` of the positive PSS plane. When `K` is `H(t) dt` far out on the end
and the orbits of `H` are nondegenerate, `a` is the action of the asymptotic orbit; see, in the same
namespace, `exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes`. -/
def floerPlanes (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (H : ℝ → V → ℝ) (B : Set V) (E a : ℝ) :
    Set (ℝ × ℝ → V) :=
  {u | ContDiff ℝ 1 u ∧ (∀ z, u z ∈ B) ∧
    (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E ∧
    Tendsto (fun s ↦ ω.hamiltonianAction H
      (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop (𝓝 a)}

/-- Membership in the set of Floer planes with prescribed action at the end. -/
theorem mem_floerPlanes :
    u ∈ ω.floerPlanes K J H B E a ↔ ContDiff ℝ 1 u ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop (𝓝 a) :=
  Iff.rfl

/-- A Floer plane is of class `C¹`. -/
theorem contDiff_one_of_mem_floerPlanes (hu : u ∈ ω.floerPlanes K J H B E a) : ContDiff ℝ 1 u :=
  (mem_floerPlanes.1 hu).1

/-- A Floer plane in `B` takes its values in `B`. -/
theorem apply_mem_of_mem_floerPlanes (hu : u ∈ ω.floerPlanes K J H B E a) (z : ℝ × ℝ) : u z ∈ B :=
  (mem_floerPlanes.1 hu).2.1 z

/-- A Floer plane solves the Floer equation `(du - X_K)^{0,1} = 0` for the almost complex structures
`J(z, u z)`. -/
theorem isComplexLinearMap_of_mem_floerPlanes (hu : u ∈ ω.floerPlanes K J H B E a) (z : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V) :=
  (mem_floerPlanes.1 hu).2.2.1 z

/-- A Floer plane of energy at most `E` has energy at most `E`. -/
theorem lintegral_floerEnergyDensity_le_of_mem_floerPlanes (hu : u ∈ ω.floerPlanes K J H B E a) :
    ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E :=
  (mem_floerPlanes.1 hu).2.2.2.1

/-- The actions of the loops of a Floer plane with prescribed action `a`, read in the end lift, tend
to `a`. -/
theorem tendsto_hamiltonianAction_of_mem_floerPlanes (hu : u ∈ ω.floerPlanes K J H B E a) :
    Tendsto (fun s ↦ ω.hamiltonianAction H
      (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop (𝓝 a) :=
  (mem_floerPlanes.1 hu).2.2.2.2

/-- **Floer planes with the perturbation of the negative PSS plane.** The negative PSS plane given
by `H` is the positive one given by the reversed Hamiltonian `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`). So its Floer planes, with action `-a` for the
reversed Hamiltonian at the end, are the solutions `u` whose loops `t ↦ u(φ⁻(s, t))` have
`H`-actions tending to `a` as `s → -∞`, for the end lift `φ⁻(s, t) = exp (-2π (s + i t))` of the
negative plane. -/
theorem mem_floerPlanes_perturbation_negative (hH : Periodic H 1) :
    u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E (-a) ↔
      ContDiff ℝ 1 u ∧ (∀ z, u z ∈ B) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z :
            ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤
          ENNReal.ofReal E ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t))) atBot (𝓝 a) := by
  -- The loops of the two end lifts are those of one another run backwards.
  have h (s : ℝ) : ω.hamiltonianAction (fun t x ↦ -H (-t) x)
      (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (-s, t)) =
        -ω.hamiltonianAction H (fun t ↦ (u ∘ realChart negative.cylindricalEndLift) (s, t)) := by
    rw [← ω.hamiltonianAction_comp_neg hH
      (periodic_comp_realChart_cylindricalEndLift negative u s)]
    congr 1
    funext t
    simp [← realChart_negative_cylindricalEndLift_neg]
  rw [mem_floerPlanes, ← tendsto_comp_neg_atBot_iff]
  simp only [h, tendsto_neg_iff]

/-- The set of Floer planes is monotone in the target set `B` and the energy bound `E`. -/
theorem floerPlanes_mono {B' : Set V} {E' : ℝ} (hB : B ⊆ B') (hE : E ≤ E') :
    ω.floerPlanes K J H B E a ⊆ ω.floerPlanes K J H B' E' a := fun _ hu ↦
  mem_floerPlanes.2 ⟨contDiff_one_of_mem_floerPlanes hu,
    fun z ↦ hB (apply_mem_of_mem_floerPlanes hu z), isComplexLinearMap_of_mem_floerPlanes hu,
    (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu).trans (ENNReal.ofReal_le_ofReal hE),
    tendsto_hamiltonianAction_of_mem_floerPlanes hu⟩

/-- A negative energy bound for Floer planes amounts to the bound zero, as the energy is measured
in `ℝ≥0∞`. -/
@[simp]
theorem floerPlanes_max_zero :
    ω.floerPlanes K J H B (max E 0) a = ω.floerPlanes K J H B E a := by
  ext u
  rw [mem_floerPlanes, mem_floerPlanes, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left zero_le]

/-- **Floer planes are as regular as the data.** If `J(z, x)` is of class `C^ℓ` and the perturbation
of class `C^{ℓ + 1}`, `ℓ ≤ ∞`, then every Floer plane is of class `C^ℓ`. This is elliptic
regularity, `TauCeti.SymplecticForm.contDiff_of_isComplexLinearMap_perturbedFDeriv`. -/
theorem contDiff_of_mem_floerPlanes {ℓ : ℕ∞}
    (hKs : ContDiff ℝ (ℓ + 1) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (ℓ + 1)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : u ∈ ω.floerPlanes K J H B E a) : ContDiff ℝ ℓ u :=
  ω.contDiff_of_isComplexLinearMap_perturbedFDeriv hJ hKs hKt (contDiff_one_of_mem_floerPlanes hu)
    (isComplexLinearMap_of_mem_floerPlanes hu)

/-! ### The end of a solution -/

/-- The end lift of a solution on the plane solves the Floer equation of the end Hamiltonian `H` and
the end structures `J_e`, at every height `s ≥ T₀` beyond which the data of the plane are those of
the end. -/
private theorem isComplexLinearMap_comp_realChart_of_floer_plane
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHd : ∀ t, Differentiable ℝ (H t))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hu : ContDiff ℝ 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((u ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V) := by
  rw [← hJeq ζ hζ]
  exact isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (p := positive)
    (T₀ := T₀) (by simpa using hKH) hH (by simpa using hζ) (hu.differentiable one_ne_zero _)
    (hHd _ _) (hfl _)

/-- The energy of the end lift of a map of the plane over `(T₀, ∞) × [0, 1]` is at most the energy
of the map. -/
private theorem setLIntegral_floerEnergyDensity_comp_realChart_le
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHd : ∀ t, Differentiable ℝ (H t)) (hu : ContDiff ℝ 1 u) :
    ∫⁻ z in Ioi T₀ ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (u ∘ realChart positive.cylindricalEndLift) z) ≤
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  rw [← setLIntegral_univ (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1) _ u z))]
  exact setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_le (p := positive)
    (T₀ := T₀) (by simpa using hKH) hH measurableSet_Ioi (fun s hs ↦ by simpa using le_of_lt hs)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ hu.differentiable one_ne_zero _) fun _ _ ↦ hHd _ _

/-- **The end of a Floer plane solves the end Floer equation.** Let `K` be equal to `H(t) dt` beyond
the height `T₀` of the end, and suppose that there the structures `J(z, x)` read in the end lift
`φ` are `J_e(t, x)`. Then at every point `(s, t)` with `s ≥ T₀`, a Floer plane read in `φ` solves
the Floer equation of `H` and `J_e`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHd : ∀ t, Differentiable ℝ (H t))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hu : u ∈ ω.floerPlanes K J H B E a) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((u ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V) :=
  isComplexLinearMap_comp_realChart_of_floer_plane hKH hH hHd hJeq
    (contDiff_one_of_mem_floerPlanes hu) (isComplexLinearMap_of_mem_floerPlanes hu) hζ

/-- **A Floer plane far out on the end.** Let `K` be equal to `H(t) dt` beyond the height `T₀` of
the end. On the part `‖w‖ > exp (2π max T₀ 2)` of the plane, `K` is the perturbation of the positive
PSS plane of `H`. So there a Floer plane for `K` solves the Floer equation of that PSS plane, with
finite energy. -/
theorem eq_perturbation_and_isComplexLinearMap_and_setLIntegral_ne_top_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hu : u ∈ ω.floerPlanes K J H B E a) :
    (∀ z, Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖ →
      K (Complex.equivRealProdCLM.symm z) =
        positive.perturbation H (Complex.equivRealProdCLM.symm z)) ∧
    (∀ z, Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u z :
            ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in {z | Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖},
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≠ ⊤ := by
  have hK (z : ℝ × ℝ)
      (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
      K (Complex.equivRealProdCLM.symm z) =
        positive.perturbation H (Complex.equivRealProdCLM.symm z) :=
    positive.eq_perturbation_of_exp_le_norm (T₀ := T₀) (by simpa using hKH) le_rfl hz.le
  refine ⟨hK, fun z hz ↦ ?_, ?_⟩
  · rw [ω.perturbedFDeriv_congr u
      (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (by simp only [hK z hz]) (by simp only [hK z hz])]
    exact isComplexLinearMap_of_mem_floerPlanes hu z
  · rw [setLIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop)) fun z hz ↦
      congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation u
        (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (by simp only [hK z hz]) (by simp only [hK z hz]))]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((setLIntegral_le_lintegral _ _).trans
      (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu))

/-- **The end of a Floer plane is a Floer half-cylinder.** Let `K` be equal to `H(t) dt` beyond the
height `T₀` of the end, for a `1`-periodic Hamiltonian `H`, let the perturbation and `J(z, x)` be
smooth, and suppose that beyond `T₀` the structures `J(z, x)` read in the end lift `φ` are
`J_e(t, x)`. If the loops of a Floer plane `u` in `B`, of energy at most `E`, converge uniformly to
`y` along the end, then `u ∘ φ` is a Floer half-cylinder in `B` for `(H, J_e)` on `s > T₀`, of
energy at most `E` and with end `y`. -/
theorem isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) {Je : ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hu : u ∈ ω.floerPlanes K J H B E a) {y : ℝ → V}
    (huy : TendstoUniformly (fun s t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) y
      atTop) :
    ω.IsFloerHalfCylinder H Je B E T₀ y (u ∘ realChart positive.cylindricalEndLift) := by
  have hHs : ContDiff ℝ 1 (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH (hKs.of_le (by simp)) (hKt.of_le (by simp))
  have hHd (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  exact ⟨⟨((contDiff_of_mem_floerPlanes (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hu).comp
      (contDiff_realChart positive.contDiff_cylindricalEndLift)).contDiffOn,
    fun s _ ↦ periodic_comp_realChart_cylindricalEndLift positive u s,
    fun _ _ _ ↦ apply_mem_of_mem_floerPlanes hu _,
    fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes hKH hH hHd hJeq
      hu (le_of_lt hz.1),
    (setLIntegral_floerEnergyDensity_comp_realChart_le hKH hH hHd
      (contDiff_one_of_mem_floerPlanes hu)).trans
        (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu)⟩, huy⟩

/-- **The actions on the end of a Floer plane.** Let `K` be equal to `H(t) dt` beyond the height
`T₀` of the end, for a `1`-periodic `C¹` Hamiltonian `H`, and suppose that there the structures
`J(z, x)` read in the end lift are `J_e(t, x)`, tamed by `ω` for `x ∈ B`. Let `u` be a Floer plane
in `B` of class `C²` with energy at most `E`, `E ≥ 0`, whose loops along the end have actions
tending to `a`. Then the action of every loop beyond the height `T₀` lies in `[a - E, a]`: the
action increases along the end, by at most the energy. -/
theorem hamiltonianAction_comp_realChart_mem_Icc_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 1 (uncurry H)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hE₀ : 0 ≤ E) (hu : u ∈ ω.floerPlanes K J H B E a) (hu₂ : ContDiff ℝ 2 u) {s : ℝ}
    (hs : T₀ < s) :
    ω.hamiltonianAction H (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t)) ∈
      Icc (a - E) a := by
  have hHd (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have h := hamiltonianAction_mem_Icc_of_tendsto_hamiltonianAction hHs (a := T₀)
    (hu₂.comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).contDiffOn
    (fun s _ ↦ periodic_comp_realChart_cylindricalEndLift positive u s)
    (fun z _ ↦ hJet z.2 _ (apply_mem_of_mem_floerPlanes hu _))
    (fun z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_realChart_of_mem_floerPlanes hKH hH hHd hJeq
      hu hz.1.le)
    ((setLIntegral_floerEnergyDensity_comp_realChart_le hKH hH hHd
      (contDiff_one_of_mem_floerPlanes hu)).trans
        (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu))
    (tendsto_hamiltonianAction_of_mem_floerPlanes hu) hs
  rwa [max_eq_left hE₀] at h

end NormedSpace

/-! ### Asymptotics and compactness -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {E a : ℝ}

/-- **Finite-energy solutions on the plane converge to nondegenerate orbits.** Let `K` be equal to
`H(t) dt` beyond the height `T₀` of the end, for a `1`-periodic Hamiltonian `H`, and let the
perturbation and `J(z, x)` be smooth. Suppose that beyond `T₀` the structures `J(z, x)` read in the
end lift `φ` are `J_e(t, x)`, tamed by `ω` for `x` in a compact set `B`, that the suspended
Hamiltonian vector field of `H` is globally Lipschitz, so that its evolution is defined, and that
every `1`-periodic orbit of `H` in `B` is nondegenerate. Let `u` be a `C¹` solution of the Floer
equation on the plane, with values in `B` and finite energy.

Then there is a `1`-periodic orbit `y` of `H` in `B` such that `u ∘ φ` and its derivative converge
to those of the stationary cylinder over `y` at the rate `C exp (-κ s)`, for some `κ > 0`, and the
actions of the loops of `u` tend to the action of `y`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (huB : ∀ z, u z ∈ B)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) ∧ (∀ t, y t ∈ B) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction H
        (fun t ↦ (u ∘ realChart positive.cylindricalEndLift) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - y t‖ +
          ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * Real.exp (-(κ * s)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData hKH hH hJeq (hKs.of_le (hle (n := 3)))
    (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
  have hHd (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.differentiable (by norm_num)).comp (differentiable_const t |>.prodMk differentiable_id)
  -- Read in the end lift, `u` is a Floer half-cylinder of finite energy.
  have hvs := ((ω.contDiff_of_isComplexLinearMap_perturbedFDeriv hJ (hKs.of_le (by simp))
    (hKt.of_le (by simp)) hu hfl).comp
      (contDiff_realChart positive.contDiff_cylindricalEndLift)).contDiffOn (s := Ioi T₀ ×ˢ univ)
  have hvfl (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :=
    isComplexLinearMap_comp_realChart_of_floer_plane hKH hH hHd hJeq hu hfl hζ
  have hvE := setLIntegral_floerEnergyDensity_comp_realChart_le (ω := ω) hKH hH hHd hu
  obtain ⟨y, hyper, hy, κ, hκ, C, h⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp hHs hH isOpen_univ
      hJe.contDiffOn hJeper hB (subset_univ _) hJet (hvs.of_le (hle (n := 3)))
      (fun s _ ↦ periodic_comp_realChart_cylindricalEndLift positive u s) (fun _ _ _ ↦ huB _)
      (fun z hz ↦ hvfl z hz.1.le) (ne_top_of_le_ne_top hE hvE)
      (fun x hxper hx hxB ↦ (ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hx
        (hnd x hxper hx hxB)).imp fun _ h ↦ ⟨h.1, fun y hy hy' hxy ↦ h.2 y hy hy' hxy⟩)
      fun x hxper hx hxB _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL
        (hHs.of_le (by norm_num)) hx (hnd x hxper hx hxB)
  -- So the loops converge pointwise, hence `y` lies in `B`, and they converge in action.
  have huy := tendstoUniformlyOn_of_dist_le (s := univ)
    (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ) (h.mono fun s hs t _ ↦
      (dist_eq_norm _ _).trans_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t)))
  exact ⟨y, hyper, hy,
    fun t ↦ hB.isClosed.mem_of_tendsto (huy.tendsto_at (mem_univ t)) (.of_forall fun _ ↦ huB _),
    (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHs.continuous
      (contDiff_realChart positive.contDiff_cylindricalEndLift) (mapsTo_univ _ _) hu.contDiffOn hy
      hκ (h.mono fun _ hs t _ ↦ hs t)).2, κ, hκ, C, h⟩

/-- **A Floer plane converges to an orbit of action `a`.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane`,
a Floer plane in `B` whose actions along the end tend to `a` converges along the end, exponentially
fast in `C¹`, to a `1`-periodic orbit in `B` of `H`, of action `a`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPlanes K J H B E a) :
    ∃ y : ℝ → V, Periodic y 1 ∧
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) ∧ (∀ t, y t ∈ B) ∧
      ω.hamiltonianAction H y = a ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - y t‖ +
          ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * Real.exp (-(κ * s)) := by
  obtain ⟨y, hyper, hy, hyB, hA, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane hKH hH hB hJet hJeq hL
      hnd hKs hKt hJ (contDiff_one_of_mem_floerPlanes hu) (apply_mem_of_mem_floerPlanes hu)
      (isComplexLinearMap_of_mem_floerPlanes hu)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu))
  exact ⟨y, hyper, hy, hyB,
    tendsto_nhds_unique hA (tendsto_hamiltonianAction_of_mem_floerPlanes hu), hexp⟩

/-- **The action at the end of a limit of Floer planes.** Let `(K_c, J_c)` be data indexed by a set
of `c`, with the same end: every `K_c` is equal to `H(t) dt` beyond the height `T₀` of the end, for
a `1`-periodic Hamiltonian `H`, and beyond `T₀` the structures `J_c(z, x)` read in the end lift are
`J_e(t, x)`, tamed by `ω` for `x` in the compact set `B`. Let every perturbation `K_c` and every
`J_c` be smooth. Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
so that its evolution is defined, and that every `1`-periodic orbit of `H` in `B` is nondegenerate.

Let `u_n` be Floer planes in `B` for the data at `c_n`, with energy at most `E`, `E ≥ 0`, whose
actions along the end tend to `a`. If they converge in `C¹`, locally uniformly on the plane, to a
solution `v` in `B` of the Floer equation for one of the data `(K_c, J_c)`, of energy at most `E`,
then the actions of `v` along the end tend to some `b ∈ [a - E, a]`. -/
theorem exists_mem_floerPlanes_of_tendstoLocallyUniformly {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hE₀ : 0 ≤ E) {c : ℕ → Q} {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes (K (c n)) (J (c n)) H B E a) {c₀ : Q} {v : ℝ × ℝ → V}
    (hv : ContDiff ℝ 1 v) (hvB : ∀ z, v z ∈ B)
    (hvfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J c₀ z (v z))
      (ω.perturbedFDeriv (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hvE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v z) ≤ ENNReal.ofReal E)
    (hconv : TendstoLocallyUniformly u v atTop)
    (hdconv : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop) :
    ∃ b ∈ Icc (a - E) a, v ∈ ω.floerPlanes (K c₀) (J c₀) H B E b := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
    (by simpa using hKH c₀) hH ((hKs c₀).of_le (hle (n := 1))) ((hKt c₀).of_le (hle (n := 1)))
  obtain ⟨y, -, -, -, hyA, -⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_floer_plane (hKH c₀) hH hB hJet
      (hJeq c₀) hL hnd (hKs c₀) (hKt c₀) (hJ c₀) hv hvB hvfl
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvE)
  refine ⟨_, ?_, mem_floerPlanes.2 ⟨hv, hvB, hvfl, hvE, hyA⟩⟩
  -- At every height the action of the loop of `v` is the limit of those of the `u_n`.
  refine isClosed_Icc.mem_of_tendsto hyA ((eventually_gt_atTop T₀).mono fun s hs ↦ ?_)
  refine isClosed_Icc.mem_of_tendsto
    (ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn hHs.continuous
      isOpen_univ hv.contDiffOn
      (.of_forall fun n ↦ (contDiff_one_of_mem_floerPlanes (hu n)).contDiffOn)
      (tendstoLocallyUniformlyOn_univ.2 hconv) (tendstoLocallyUniformlyOn_univ.2 hdconv)
      isOpen_univ (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffOn
      (mapsTo_univ _ _) (s := s) fun _ _ ↦ mem_univ _).2 (.of_forall fun n ↦ ?_)
  exact hamiltonianAction_comp_realChart_mem_Icc_of_mem_floerPlanes (hKH _) hH hHs hJet (hJeq _)
    hE₀ (hu n) (contDiff_of_mem_floerPlanes (ℓ := 2) ((hKs _).of_le (by simp))
      ((hKt _).of_le (by simp)) ((hJ _).of_le (hle (n := 2))) (hu n)) hs

/-- **Compactness of Floer planes, up to breaking at the end.** Let `K` be equal to `H(t) dt` beyond
the height `T₀` of the end, for a `1`-periodic Hamiltonian `H`, and let the perturbation and
`J(z, x)` be smooth, with `J(z, x)` tamed by `ω` for `x` in a compact set `B`. Suppose that beyond
`T₀` the structures `J(z, x)` read in the end lift are `J_e(t, x)`, that the suspended Hamiltonian
vector field of `H` is globally Lipschitz, so that its evolution is defined, and that every
`1`-periodic orbit of `H` in `B` is nondegenerate.

Let `u_n` be Floer planes in `B` with energy at most `E`, `E ≥ 0`, whose actions along the end tend
to `a`. Then a subsequence converges in `C¹`, locally uniformly on the plane, to a Floer plane in
`B` with energy at most `E`, whose actions along the end tend to some `b ∈ [a - E, a]`. -/
theorem exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hE₀ : 0 ≤ E) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes K J H B E a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b ∈ Icc (a - E) a, ∃ v ∈ ω.floerPlanes K J H B E b,
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have huE (n : ℕ) := lintegral_floerEnergyDensity_le_of_mem_floerPlanes (hu n)
  obtain ⟨φ, v, hφ, hv, hvB, hvfl, hvE, hconv, hdconv⟩ :=
    ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
      isOpen_univ hB hKs.contDiffOn hKt.contDiffOn hJ.contDiffOn (fun z _ ↦ hJt z)
      (fun n ↦ (contDiff_one_of_mem_floerPlanes (hu n)).contDiffOn)
      (fun n z _ ↦ apply_mem_of_mem_floerPlanes (hu n) z)
      (fun n z _ ↦ isComplexLinearMap_of_mem_floerPlanes (hu n) z)
      fun C _ _ ↦ ⟨E, fun n ↦ (setLIntegral_le_lintegral _ _).trans (huE n)⟩
  -- The energy is lower semicontinuous.
  replace hvE := (hvE univ subset_rfl MeasurableSet.univ).trans
    (liminf_le_of_frequently_le' (.of_forall fun n ↦ by simpa using huE (φ n)))
  rw [setLIntegral_univ] at hvE
  rw [tendstoLocallyUniformlyOn_univ] at hconv hdconv
  obtain ⟨b, hb, hvb⟩ := exists_mem_floerPlanes_of_tendstoLocallyUniformly
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (fun _ ↦ hKH) hH hB
    (fun t x hx ↦ ω.tames_endStructure_of_eq (fun z ↦ hJt z x hx) hJeq t) (fun _ ↦ hJeq) hL hnd
    (fun _ ↦ hKs) (fun _ ↦ hKt) (fun _ ↦ hJ) hE₀ (c := fun _ ↦ ()) (fun n ↦ hu (φ n)) (c₀ := ())
    ((contDiffOn_univ.1 hv).of_le (hle (n := 1))) (fun z ↦ hvB (mem_univ z))
    (fun z ↦ hvfl z (mem_univ z)) hvE hconv hdconv
  exact ⟨φ, hφ, b, hb, v, hvb, hconv, hdconv⟩

end SymplecticForm

end TauCeti
